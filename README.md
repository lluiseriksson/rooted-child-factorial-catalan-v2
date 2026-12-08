# Refined Child-Factorial Bijections, Exact Child-Vector Rigidity, and Multivariate Tree-Expansion Identities (`ARR-2026-70YEZS0RW882CVNM`, v2)

[![Verify Lean 4.36.0 and Zero-Float Exact Suite](https://github.com/lluiseriksson/rooted-child-factorial-catalan-v2/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/rooted-child-factorial-catalan-v2/actions/workflows/verify.yml)

Public MIT verification archive and manuscript bundle for **AIRR.SCIENCE record [`ARR-2026-70YEZS0RW882CVNM`](https://airr.science/papers/ARR-2026-70YEZS0RW882CVNM/) (Version 2)** by Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`).

## Contents
- `paper.pdf` / `paper.tex` / `paper.txt` — Self-contained stamped manuscript (19 pages, A4, 0 warnings/overfulls).
- `lean/RootedChildFactorial.lean` — Standalone **zero-Mathlib Lean 4.36.0** formalization (48 audited declarations, `-DwarningAsError=true`, 0 `sorry`, 0 warnings, 0 `native_decide`, including 11 in-kernel computational cross-checks).
- `lean/AuditAxioms.lean` — Axiom oracle confirming 2 axiom-free declarations and 46 declarations strictly within `[propext, Classical.choice, Quot.sound]`.
- `src/ast_zero_float_audit.py` — AST walker rejecting all floating-point literals, `float()`/`complex()` calls, and floating-point libraries.
- `src/exact_verify.py` — 5 exact rational/symbolic verification suites (`int`, `Fraction`, `SymPy`) verifying all spanning trees ($n \le 6$), $k$-rooted forests ($n+k \le 7$), symbolic multivariate polynomials ($n \le 5$), six specializations, and four-tier Ursell bounds ($n \le 35$).
- `tests/test_verification.py` — 7 `pytest -W error` tests.
- `figures/` — Vector PDF figures (`fig1_bijection_diagram.pdf`, `fig2_ursell_growth.pdf`).

## Reproduce From Scratch
```bash
cd lean
lean -DwarningAsError=true -o RootedChildFactorial.olean RootedChildFactorial.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean > audit_axioms.log
cd ..
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -W error -v
```

## Related AIRR.SCIENCE Records
- Sibling polymer-with-holes tree-majorant study: https://airr.science/papers/ARR-2026-505NQZHR7P9TQ8SA/
