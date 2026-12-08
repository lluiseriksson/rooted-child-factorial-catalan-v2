# Verification Summary (`ARR-2026-70YEZS0RW882CVNM`, v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Verification
- Toolchain: `leanprover/lean4:v4.36.0` (zero Mathlib, zero external packages).
- Flags: `lean -DwarningAsError=true`.
- Exported audited declarations in `lean/AuditAxioms.lean`: **48** total (2 axiom-free; 46 strictly within `[propext, Classical.choice, Quot.sound]`).
- Forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`): **0**.

## 2. AST-Audited Zero-Float Exact Python/SymPy Verification
- `python3 src/ast_zero_float_audit.py`: **0 violations** across all 3 Python files in `src/` and `tests/`.
- `python3 src/exact_verify.py`: **5/5 suites PASSED** (exhaustively checking 18,249 spanning trees across 638 child-count vectors for $n=0..6$, 22 $k$-forest cases for $n+k \le 7$, exact symbolic multivariate polynomials for $n=0..5$, all 6 specializations, and Ursell hierarchy for $n=0..35$).
- `pytest -W error -v`: **7/7 PASSED**.

## 3. PDF Presentation & Hygiene
- `check_pdf_presentation.py --pdf paper.pdf --arr-id ARR-2026-70YEZS0RW882CVNM`: **PASSED**.
- Zero overfull hboxes and zero LaTeX warnings.
- Canonical AIRR.SCIENCE references verified.
