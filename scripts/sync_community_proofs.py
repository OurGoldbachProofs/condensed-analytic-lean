#!/usr/bin/env python3
"""Sync and audit community progress on CondensedAnalytic tasks from www.goldbach.tech.

Reads all tasks/wave*.json files, queries GET /api/v1/tasks/{id} (never hits rate-limited /api/task),
prints a concise status dashboard, and emits adapter import stubs for any newly verified task.
"""

from __future__ import annotations

import json
import os
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOKEN_FILE = Path.home() / ".config" / "goldbach" / "publish-token.json"
API_BASE = "https://www.goldbach.tech"


def load_token() -> str:
    env = os.environ.get("GOLDBACH_TOKEN", "").strip()
    if env:
        return env
    if TOKEN_FILE.is_file():
        return str(json.loads(TOKEN_FILE.read_text(encoding="utf-8")).get("token", "")).strip()
    return ""


def fetch_task(tid: str, token: str) -> tuple[int, dict]:
    headers = {"Accept": "application/json", "User-Agent": "condensed-analytic-sync/1.0"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    url = f"{API_BASE}/api/v1/tasks/{urllib.parse.quote(tid, safe='')}"
    req = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return resp.status, json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        try:
            body = json.loads(exc.read().decode("utf-8"))
        except Exception:
            body = {}
        return exc.code, body


def main() -> None:
    token = load_token()
    task_files = sorted((ROOT / "tasks").glob("wave*.json"))
    if not task_files:
        print("No tasks/wave*.json files found.")
        sys.exit(0)

    counts: dict[str, int] = {}
    verified_modules: list[tuple[str, str]] = []

    for tf in task_files:
        data = json.loads(tf.read_text(encoding="utf-8"))
        tasks = data.get("tasks", [])
        print(f"=== {tf.name} ({len(tasks)} tasks) ===")
        for t in tasks:
            tid = t["id"]
            code, obj = fetch_task(tid, token)
            if code == 200:
                st = str(obj.get("status", "unknown"))
                rd = str(obj.get("readiness", ""))
                mod = str(obj.get("module", ""))
                counts[st] = counts.get(st, 0) + 1
                print(f"  [{st:8s} | {rd:8s}] {tid} -> {mod}")
                if st in ("verified", "proved", "done", "closed"):
                    verified_modules.append((tid, mod))
            else:
                label = f"not_published({code})"
                counts[label] = counts.get(label, 0) + 1
                print(f"  [{label:19s}] {tid}")

    print("\n=== Summary ===")
    for k, v in sorted(counts.items()):
        print(f"  {k}: {v}")

    if verified_modules:
        print("\n=== Ready-to-Wire Verified Community Modules ===")
        for tid, mod in verified_modules:
            print(f"  import {mod}  -- discharges {tid}")


if __name__ == "__main__":
    main()
