#!/usr/bin/env python3
"""
Ingest verified community proofs (`Conjectures/Goldbach/Gas*.lean`) from
`CGandGameEngineLearner/goldbach-proofs` into local `condensed-analytic-lean`,
audit live status across all Wave 1 / 2 / 3A / 3B / 3C tasks, and generate an
import manifest for zero-friction Core Spine discharging.
"""

from __future__ import annotations

import base64
import json
import pathlib
import subprocess
import sys
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
TASKS_DIR = ROOT / "tasks"
OUT_DIR = ROOT / "Conjectures" / "Goldbach"
MANIFEST_PATH = ROOT / "Conjectures" / "manifest.json"
TOKEN_FILE = pathlib.Path.home() / ".config" / "goldbach" / "publish-token.json"
REPO = "CGandGameEngineLearner/goldbach-proofs"


def gh_json(endpoint: str):
    out = subprocess.check_output(["gh", "api", endpoint], text=True)
    return json.loads(out)


def fetch_raw_file(path: str) -> str:
    data = gh_json(f"repos/{REPO}/contents/{path}")
    return base64.b64decode(data["content"]).decode("utf-8")


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    # 1. List all Gas*.lean currently merged on GitHub
    entries = gh_json(f"repos/{REPO}/contents/lean/Conjectures/Goldbach")
    gas_entries = sorted(
        [e for e in entries if e["name"].startswith("Gas") and e["name"].endswith(".lean")],
        key=lambda e: e["name"],
    )
    print(f"[INGEST] Found {len(gas_entries)} verified Gas*.lean module(s) in {REPO}.")

    pulled = []
    for e in gas_entries:
        name = e["name"]
        mod = f"Conjectures.Goldbach.{name[:-5]}"
        dest = OUT_DIR / name
        content = fetch_raw_file(e["path"])
        dest.write_text(content, encoding="utf-8")
        pulled.append({"module": mod, "file": str(dest.relative_to(ROOT)), "git_sha": e["sha"]})
        print(f"  [OK] {mod} ({len(content)} bytes)")

    # 2. Cross-reference with local wave*.json tasks
    token = json.loads(TOKEN_FILE.read_text())["token"] if TOKEN_FILE.exists() else ""
    wave_files = sorted(TASKS_DIR.glob("wave*.json"))
    status_report = []
    for wf in wave_files:
        for t in json.loads(wf.read_text())["tasks"]:
            tid = t["id"]
            req = urllib.request.Request(
                f"https://www.goldbach.tech/api/v1/tasks/{tid}",
                headers={"Authorization": f"Bearer {token}"} if token else {},
            )
            try:
                with urllib.request.urlopen(req, timeout=15) as r:
                    info = json.loads(r.read().decode())
                mod = info.get("resolved_module") or info.get("module") or ""
                st = info.get("status", "unknown")
            except Exception:
                mod, st = "", "unreachable"
            local_ready = bool(mod) and (OUT_DIR / f"{mod.split('.')[-1]}.lean").exists()
            status_report.append({
                "wave": wf.name,
                "id": tid,
                "status": st,
                "module": mod,
                "ingested_locally": local_ready,
            })

    MANIFEST_PATH.write_text(
        json.dumps({"pulled": pulled, "tasks": status_report}, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    proved_n = sum(1 for x in status_report if x["status"] == "proved")
    local_n = sum(1 for x in status_report if x["ingested_locally"])
    print(f"\n[SUMMARY] Total tasks: {len(status_report)} | proved on server: {proved_n} | ingested locally: {local_n}")
    print(f"[MANIFEST] Wrote {MANIFEST_PATH}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
