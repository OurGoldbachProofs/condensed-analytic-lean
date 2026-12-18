# CondensedAnalytic (`Lean 4.36.0`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)

Modular Lean `v4.36.0` foundation library for Clausen–Scholze's Condensed Mathematics & Analytic Geometry (Light Formulation): gaseous rings, Harbater–Scholze fixed-radius PIDs, Habiro cross-prime gluing, nuclear Fredholm operators, light solid modules, and Scholze's addition-moduli rigidity, built directly atop pinned Mathlib `fc4f59e5` (`Mathlib.Condensed.Light.Sequence`).

面向 Clausen–Scholze 凝聚数学与解析几何（轻凝聚框架）的模块化 Lean `v4.36.0` 基础库：覆盖气态环、Harbater–Scholze 固定半径主理想整环、Habiro 跨素粘合、核 Fredholm 算子、轻实心模与 Scholze 加法模刚性，直接建立于固定版本 Mathlib `fc4f59e5` 之上。

- **Toolchain / 工具链**: `leanprover/lean4:v4.36.0`
- **Pinned Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **TCB Gate / 可信基门禁**: Zero `sorry`, zero `admit`, zero `native_decide`, zero `Float`, and zero custom axioms in the core spine — all 51 declarations audited in [`AxiomsAudit.lean`](AxiomsAudit.lean) depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 5-Layer Architecture & Verified Theorems / 五层架构与已证核心

| Layer | Core Modules | Key Results / 核心内容 |
| --- | --- | --- |
| **Layer 1 — Light Solid Abelian Groups** | [`CondensedAnalytic/LightSolid.lean`](CondensedAnalytic/LightSolid.lean), [`CondensedAnalytic/Proofs/MathlibSolidTodosUnconditional.lean`](CondensedAnalytic/Proofs/MathlibSolidTodosUnconditional.lean) | Null-sequence generator $`P_R = \operatorname{coker}(R[\infty] \to R[\mathbb{N}\cup\{\infty\}])`$, shift operator, solidification $`1 - \mathrm{shift}`$, `IsLightSolid`, Specker's theorem, `countable_prod_int_isLightSolid` ($`\prod_{n \in \mathbb{N}} \mathbb{Z}`$), `lightSolid_limit`, `lightSolid_extension`, and unconditional discharge of Mathlib `Solid` TODOs over $`\mathbb{F}_p`$ and $`\mathbb{Z}`$. |
| **Layer 2 — Gaseous Arithmetic Ring & Banach Spaces** | [`CondensedAnalytic/TemperedSeries.lean`](CondensedAnalytic/TemperedSeries.lean), [`CondensedAnalytic/LightGaseousBridge.lean`](CondensedAnalytic/LightGaseousBridge.lean) | Tempered power/Laurent series $`\mathbb{Z}[[q]]_{\mathrm{temp}}`$, $`\mathbb{Z}((q))_{\mathrm{temp}}`$, `temperedSubring`, `global_gaseous_closed_points_summary`, Banach gaseous completeness, and `IsEndoLocal` kernel/cokernel exactness. |
| **Layer 3 — Harbater–Scholze Global PID & Non-Noetherian Dichotomy** | [`CondensedAnalytic/FixedRadiusRing.lean`](CondensedAnalytic/FixedRadiusRing.lean), [`CondensedAnalytic/Proofs/TemperedNonNoetherianUnconditional.lean`](CondensedAnalytic/Proofs/TemperedNonNoetherianUnconditional.lean) | Fixed-radius arithmetic Laurent ring $`\mathbb{Z}((T))_{>r}`$ ($`0 < r < 1`$) and the dichotomy between Harbater–Scholze PID behavior and the non-Noetherian complex tempered boundary. |
| **Layer 4 — Nuclear & Fredholm Foundations** | [`CondensedAnalytic/NuclearFredholm.lean`](CondensedAnalytic/NuclearFredholm.lean), [`CondensedAnalytic/Proofs/FredholmMasterUnconditional.lean`](CondensedAnalytic/Proofs/FredholmMasterUnconditional.lean) | Closed symmetric monoidal trace-class morphisms `IsTraceClass`, `witnessTrace`, right-composition closure, compact-operator Fredholm kernel/range/cokernel, and Nakayama descent. |
| **Layer 5 — Berkovich $`\mathcal{M}(\mathbb{Z})`$, Habiro Ring, & Addition Moduli** | [`CondensedAnalytic/HabiroRing.lean`](CondensedAnalytic/HabiroRing.lean), [`CondensedAnalytic/Proofs/ScholzeAdditionModuliUnconditional.lean`](CondensedAnalytic/Proofs/ScholzeAdditionModuliUnconditional.lean) | Finite $`q`$-Pochhammer ideals $`((q; q)_n)`$, inverse-limit `HabiroElement`, Ostrowski star-tree classification, cross-prime $`p`$-adic gluing, $`R^1\lim`$ dichotomy, and integer addition-moduli rigidity. |

---

## Community Task Waves & Automated Harvesting / 社区任务波次与自动收割

All **48 / 48** published community tasks across Waves 1–3c (`L-goldbach-gas-*`, desk `goldbach`) are verified (`proved`) and tracked automatically via `OurGoldbachProofs/goldbach-harvest` (`v0.2.3`) in [`harvest.toml`](harvest.toml) and [`.github/workflows/harvest.yml`](.github/workflows/harvest.yml):

| Wave File | Tasks | Verified Status |
| --- | ---: | --- |
| [`tasks/wave1-condensed-gaseous.json`](tasks/wave1-condensed-gaseous.json) | 11 | 11 / 11 proved |
| [`tasks/wave2-foundation-pillars.json`](tasks/wave2-foundation-pillars.json) | 10 | 10 / 10 proved |
| [`tasks/wave3a-solid-and-mathlib-todos.json`](tasks/wave3a-solid-and-mathlib-todos.json) | 9 | 9 / 9 proved |
| [`tasks/wave3b-fredholm-and-gaseous-boundary.json`](tasks/wave3b-fredholm-and-gaseous-boundary.json) | 10 | 10 / 10 proved |
| [`tasks/wave3c-homological-and-gestalten.json`](tasks/wave3c-homological-and-gestalten.json) | 8 | 8 / 8 proved |

Wave 4 typed assembly interfaces (archimedean twistor line $`\mathbb{P}^1_{\mathrm{tw}}`$, $`p`$-adic vs. complex analytic de Rham, nuclear Fredholm determinants / $`K_0`$, and real addition moduli $`s \in (0, 1]`$) are already type-checked in [`CondensedAnalytic/Wave4Assembly.lean`](CondensedAnalytic/Wave4Assembly.lean) and staged under `tasks/archive/wave4*.json`.

---

## Build & Verification / 本地构建与验证

```bash
# Fetch Mathlib cache and build core spine + axiom audit
lake exe cache get
lake build CondensedAnalytic AxiomsAudit

# Verify all 51 audited declarations depend only on standard Lean axioms
lake env lean AxiomsAudit.lean

# Run exact arithmetic sanity checks
python3 scripts/verify_gaseous_habiro_examples.py
```
