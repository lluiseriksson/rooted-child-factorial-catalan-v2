# Refined Child-Factorial Bijections, Exact Child-Vector Rigidity, and Multivariate Tree-Expansion Identities over Spanning Trees and Forests of the Complete Graph

- **Record ID:** `ARR-2026-70YEZS0RW882CVNM` (Version 2)
- **Canonical URL:** https://airr.science/papers/ARR-2026-70YEZS0RW882CVNM/
- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Date:** 2026-12-08
- **Companion Repository:** https://github.com/lluiseriksson/rooted-child-factorial-catalan-v2 (`v1.0.0`)
- **Related Sibling Record:** https://airr.science/papers/ARR-2026-505NQZHR7P9TQ8SA/

## Summary
Version 2 provides a completely self-contained proof, standalone zero-Mathlib Lean 4.36.0 formalization (48 audited declarations, `-DwarningAsError=true`, 0 `sorry`, 0 warnings, 0 `native_decide`), and AST-audited zero-float exact rational Python/SymPy verification suite (5 suites, 7/7 `pytest -W error`) for:
1. Degree-profile-preserving bijection $\Phi \leftrightarrow \Psi$ between ordered rooted spanning trees of $K_{n+1}$ and root-$0$ labeled plane trees (all $n \ge 0$), with Pigeonhole depth bound $\mathrm{level}_T(v) \le n$ and level-clash uniqueness.
2. Exact Child-Vector Rigidity Law $W(\mathbf{c}) = (n-1)!\, c_0$, yielding exact root-degree Ballot ($n!\,B(n,r)$), leaf-count Narayana ($n!\,N(n,k)$), and $k$-rooted spanning forest ($n!\,C_n^{(k)}$) identities.
3. Master Multivariate Child-Weight Theorem unifying Catalan, Narayana, Motzkin, Large Schröder, $m$-ary Fuss--Catalan, and unweighted Cayley counts ($w_d = 1/d!$), plus the exact four-tier second-Ursell growth hierarchy $U_n^{\mathrm{Cayley}} \le M_n \le C_n \le S_n$.
