"""Exact zero-float rational and symbolic verification suite for ARR-2026-70YEZS0RW882CVNM v2.

Verifies every combinatorial identity, brute-force spanning-tree and k-rooted
spanning-forest enumeration, exact child-vector rigidity law, Catalan/Ballot/
Narayana/Motzkin/Large-Schroder/Fuss-Catalan/Cayley specialization, and
multivariate polynomial identity using only exact integer, Fraction, and SymPy
Rational/Poly arithmetic.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
import pathlib
import sympy as sp


def fact(n: int) -> int:
    res = 1
    for i in range(2, n + 1):
        res *= i
    return res


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))


def catalan(n: int) -> int:
    return binom(2 * n, n) // (n + 1)


def ballot(n: int, r: int) -> int:
    if n == 0:
        return 1 if r == 0 else 0
    if r < 1 or r > n:
        return 0
    return (r * binom(2 * n - r - 1, n - 1)) // n


def forest_catalan(n: int, k: int) -> int:
    if k < 1:
        raise ValueError("k must be >= 1")
    if n == 0:
        return 1
    return (k * binom(2 * n + k - 1, n)) // (n + k)


def narayana(n: int, k: int) -> int:
    if n == 0:
        return 1 if k == 0 else 0
    if k < 1 or k > n:
        return 0
    return (binom(n, k) * binom(n, k - 1)) // n


def motzkin(n: int) -> int:
    vals = [1]
    for m in range(1, n + 1):
        total = vals[m - 1]
        for j in range(m - 1):
            total += vals[j] * vals[m - 2 - j]
        vals.append(total)
    return vals[n]


def large_schroder(n: int) -> int:
    # P(z) = z * (1 + 2 * P(z) / (1 - P(z))) = z + 2 z^2 + 6 z^3 + 22 z^4 + ...
    # Recurrence: S_0 = 1; S_n = S_{n-1} + sum_{k=0}^{n-1} S_k * S_{n-1-k} for n >= 1.
    vals = [1]
    for m in range(1, n + 1):
        total = vals[m - 1]
        for k in range(m):
            total += vals[k] * vals[m - 1 - k]
        vals.append(total)
    return vals[n]


def fuss_catalan(m: int, k: int) -> int:
    return binom(m * k, k) // ((m - 1) * k + 1)


def enumerate_spanning_trees_child_vectors(n: int) -> list[tuple[int, ...]]:
    """Enumerate exact child-count vectors (c_0, ..., c_n) of all spanning trees of K_{n+1} rooted at 0.

    Uses exact Prufer decoding for n >= 1 (n=0 has the unique 1-vertex tree with vector (0,)).
    """
    if n == 0:
        return [(0,)]
    if n == 1:
        return [(1, 0)]
    num_v = n + 1
    vectors: list[tuple[int, ...]] = []
    for code in product(range(num_v), repeat=n - 1):
        deg = [1] * num_v
        for x in code:
            deg[x] += 1
        adj: list[list[int]] = [[] for _ in range(num_v)]
        for x in code:
            leaf = 0
            while deg[leaf] != 1:
                leaf += 1
            adj[leaf].append(x)
            adj[x].append(leaf)
            deg[leaf] -= 1
            deg[x] -= 1
        rem = [v for v in range(num_v) if deg[v] == 1]
        adj[rem[0]].append(rem[1])
        adj[rem[1]].append(rem[0])
        # Root at 0 via BFS
        parent = [-1] * num_v
        parent[0] = 0
        queue = [0]
        idx = 0
        while idx < len(queue):
            u = queue[idx]
            idx += 1
            for w in adj[u]:
                if parent[w] == -1:
                    parent[w] = u
                    queue.append(w)
        children = [0] * num_v
        for v in range(1, num_v):
            children[parent[v]] += 1
        vectors.append(tuple(children))
    return vectors


def enumerate_k_forests_child_vectors(n: int, k: int) -> list[tuple[int, ...]]:
    """Enumerate exact child-count vectors (c_0, ..., c_{n+k-1}) of all k-rooted spanning forests of K_{n+k}.

    Roots are {0, ..., k-1}; non-root vertices are {k, ..., n+k-1}.
    A k-rooted forest is equivalently an acyclic parent map p : {k, ..., n+k-1} -> {0, ..., n+k-1}.
    """
    total_v = n + k
    if n == 0:
        return [tuple([0] * k)]
    vectors: list[tuple[int, ...]] = []
    for p_tuple in product(range(total_v), repeat=n):
        # Check acyclicity: every non-root must reach {0, ..., k-1} in <= n steps
        acyclic = True
        for i in range(n):
            cur = k + i
            steps = 0
            while cur >= k and steps <= n:
                cur = p_tuple[cur - k]
                steps += 1
            if cur >= k:
                acyclic = False
                break
        if acyclic:
            children = [0] * total_v
            for parent_v in p_tuple:
                children[parent_v] += 1
            vectors.append(tuple(children))
    return vectors


def plane_tree_weighted_sum(n: int, weights: dict[int, sp.Expr] | list[sp.Expr]) -> sp.Expr:
    """Exact polynomial/rational DP for P_n(w) = sum over unlabeled plane trees on n+1 nodes of prod_v w_{out(v)}."""
    # P_0 = w_0; P_n = sum_{d=1}^n w_d * sum_{a_1+...+a_d = n-d} P_{a_1}...P_{a_d}
    # Computed via ordered forest DP: F[d][s] = sum_{a_1+...+a_d = s} prod P_{a_i}.
    def get_w(d: int) -> sp.Expr:
        if isinstance(weights, dict):
            return sp.sympify(weights.get(d, 0))
        return sp.sympify(weights[d]) if d < len(weights) else sp.Integer(0)

    P: list[sp.Expr] = [sp.Integer(0)] * (n + 1)
    P[0] = get_w(0)
    # F[d][s] for 0 <= d <= n, 0 <= s <= n
    F: list[list[sp.Expr]] = [[sp.Integer(0)] * (n + 1) for _ in range(n + 1)]
    F[0][0] = sp.Integer(1)
    for m in range(1, n + 1):
        # Update F[d][s] for s = m - d using P[0..m-1]
        for d in range(1, m + 1):
            s = m - d
            acc = sp.Integer(0)
            for first in range(s + 1):
                acc += P[first] * F[d - 1][s - first]
            F[d][s] = sp.expand(acc)
        total = sp.Integer(0)
        for d in range(1, m + 1):
            total += get_w(d) * F[d][m - d]
        P[m] = sp.expand(total)
    return P[n]


def run_suite_1_catalan_and_rigidity(max_n: int = 6) -> dict:
    """Suite 1: Brute-force Catalan identity and Exact Child-Vector Rigidity Law (n = 0..6)."""
    rows = []
    for n in range(max_n + 1):
        vecs = enumerate_spanning_trees_child_vectors(n)
        expected_cayley = 1 if n == 0 else (n + 1) ** (n - 1)
        assert len(vecs) == expected_cayley, f"Cayley count mismatch at n={n}"

        by_vec = Counter(vecs)
        weighted_total = 0
        for vec, count in by_vec.items():
            prod_fact = 1
            for c in vec:
                prod_fact *= fact(c)
            weighted = count * prod_fact
            weighted_total += weighted
            if n >= 1:
                c0 = vec[0]
                multinom = fact(n)
                for c in vec:
                    multinom //= fact(c)
                expected_count = (c0 * multinom) // n
                assert count == expected_count, f"N_ST mismatch at n={n}, vec={vec}"
                expected_weighted = fact(n - 1) * c0
                assert weighted == expected_weighted, f"Rigidity mismatch at n={n}, vec={vec}"

        expected_total = fact(n) * catalan(n)
        assert weighted_total == expected_total, f"Catalan sum mismatch at n={n}"
        norm = Fraction((n + 1) * weighted_total, fact(n + 1))
        assert norm == Fraction(catalan(n), 1)
        rows.append({
            "n": n,
            "vertices": n + 1,
            "cayley_trees": expected_cayley,
            "distinct_child_vectors": len(by_vec),
            "weighted_sum": weighted_total,
            "n_fact": fact(n),
            "catalan": catalan(n),
            "normalized_ratio": str(norm),
        })
    return {"status": "PASS", "max_n": max_n, "rows": rows}


def run_suite_2_ballot_and_narayana(max_n: int = 6) -> dict:
    """Suite 2: Exact root-degree Ballot triangle and leaf-count Narayana refinements (n = 1..6)."""
    ballot_table: dict[int, list[int]] = {}
    narayana_table: dict[int, list[int]] = {}
    for n in range(1, max_n + 1):
        vecs = enumerate_spanning_trees_child_vectors(n)
        by_root: dict[int, int] = defaultdict(int)
        by_leaves: dict[int, int] = defaultdict(int)
        for vec in vecs:
            prod_fact = 1
            for c in vec:
                prod_fact *= fact(c)
            by_root[vec[0]] += prod_fact
            leaves = sum(1 for c in vec if c == 0)
            by_leaves[leaves] += prod_fact
        b_row = []
        for r in range(1, n + 1):
            assert by_root[r] == fact(n) * ballot(n, r), f"Ballot mismatch at n={n}, r={r}"
            b_row.append(ballot(n, r))
        n_row = []
        for k in range(1, n + 1):
            assert by_leaves[k] == fact(n) * narayana(n, k), f"Narayana mismatch at n={n}, k={k}"
            n_row.append(narayana(n, k))
        assert sum(b_row) == catalan(n)
        assert sum(n_row) == catalan(n)
        ballot_table[n] = b_row
        narayana_table[n] = n_row
    return {"status": "PASS", "ballot_table": ballot_table, "narayana_table": narayana_table}


def run_suite_3_k_forests() -> dict:
    """Suite 3: Exact k-rooted spanning forests of K_{n+k} and Forest Child-Vector Rigidity Law."""
    checked = []
    for k in range(1, 5):
        for n in range(0, 7 - k + 1):
            vecs = enumerate_k_forests_child_vectors(n, k)
            expected_forests = 1 if n == 0 else k * ((n + k) ** (n - 1))
            assert len(vecs) == expected_forests, f"Cayley forest count mismatch at n={n}, k={k}"
            by_vec = Counter(vecs)
            weighted_total = 0
            for vec, count in by_vec.items():
                prod_fact = 1
                for c in vec:
                    prod_fact *= fact(c)
                weighted = count * prod_fact
                weighted_total += weighted
                if n >= 1:
                    s_root = sum(vec[:k])
                    multinom = fact(n)
                    for c in vec:
                        multinom //= fact(c)
                    expected_count = (s_root * multinom) // n
                    assert count == expected_count, f"Forest N_F mismatch at n={n}, k={k}, vec={vec}"
                    assert weighted == fact(n - 1) * s_root, f"Forest rigidity mismatch at n={n}, k={k}"
            expected_total = fact(n) * forest_catalan(n, k)
            assert weighted_total == expected_total, f"Forest Catalan mismatch at n={n}, k={k}"
            checked.append({
                "n": n,
                "k": k,
                "forests": expected_forests,
                "weighted_sum": weighted_total,
                "forest_catalan": forest_catalan(n, k),
            })
    return {"status": "PASS", "cases_checked": len(checked), "rows": checked}


def run_suite_4_multivariate_and_specializations(max_n: int = 6) -> dict:
    """Suite 4: Exact Master Multivariate Child-Weight Law + 5 classical specializations."""
    # Symbolic multivariate verification for n = 0..5
    xs = sp.symbols("x0:7")
    poly_checks = []
    for n in range(6):
        vecs = enumerate_spanning_trees_child_vectors(n)
        lhs = sp.Integer(0)
        for vec in vecs:
            term = sp.Integer(1)
            for c in vec:
                term *= fact(c) * xs[c]
            lhs += term
        lhs = sp.expand(lhs)
        rhs = sp.expand(fact(n) * plane_tree_weighted_sum(n, list(xs)))
        assert lhs == rhs, f"Multivariate polynomial mismatch at n={n}"
        # Also verify exact Raney degree-profile formula:
        # sum_{m} ((n!)^2 / prod_d m_d!) prod_d x_d^{m_d}
        raney_rhs = sp.Integer(0)
        # Generate all degree profiles (m_0, ..., m_n) with sum m_d = n+1 and sum d m_d = n
        by_profile: dict[tuple[int, ...], int] = Counter()
        for vec in vecs:
            prof = [0] * (n + 1)
            for c in vec:
                prof[c] += 1
            by_profile[tuple(prof)] += 1
        for prof in by_profile:
            denom = 1
            monom = sp.Integer(1)
            for d, md in enumerate(prof):
                denom *= fact(md)
                if md > 0:
                    monom *= xs[d] ** md
            coeff = (fact(n) ** 2) // denom
            raney_rhs += coeff * monom
        assert lhs == sp.expand(raney_rhs), f"Raney profile formula mismatch at n={n}"
        poly_checks.append({"n": n, "distinct_profiles": len(by_profile), "poly": str(sp.factor(lhs) if n <= 2 else lhs)})

    # Specializations for n = 0..6
    spec_rows = []
    for n in range(max_n + 1):
        vecs = enumerate_spanning_trees_child_vectors(n)
        # 1. Motzkin: w_0=w_1=w_2=1, w_{d>=3}=0
        motz_sum = 0
        # 2. Large Schroder: w_0=1, w_{d>=1}=2
        schr_sum = 0
        # 3. Binary Fuss-Catalan (m=2): w_0=w_2=1, else 0
        bin_sum = 0
        # 4. Ternary Fuss-Catalan (m=3): w_0=w_3=1, else 0
        ter_sum = 0
        # 5. Cayley recovery: w_d = 1/d!
        cay_sum = Fraction(0, 1)

        for vec in vecs:
            pf = 1
            for c in vec:
                pf *= fact(c)
            if all(c <= 2 for c in vec):
                motz_sum += pf
            non_leaves = sum(1 for c in vec if c >= 1)
            schr_sum += pf * (2 ** non_leaves)
            if all(c in (0, 2) for c in vec):
                bin_sum += pf
            if all(c in (0, 3) for c in vec):
                ter_sum += pf
            cay_sum += Fraction(pf, pf)

        assert motz_sum == fact(n) * motzkin(n), f"Motzkin mismatch at n={n}"
        assert schr_sum == fact(n) * large_schroder(n), f"Schroder mismatch at n={n}"
        expected_bin = fact(n) * fuss_catalan(2, n // 2) if n % 2 == 0 else 0
        assert bin_sum == expected_bin, f"Binary Fuss-Catalan mismatch at n={n}"
        expected_ter = fact(n) * fuss_catalan(3, n // 3) if n % 3 == 0 else 0
        assert ter_sum == expected_ter, f"Ternary Fuss-Catalan mismatch at n={n}"
        expected_cay = 1 if n == 0 else (n + 1) ** (n - 1)
        assert cay_sum == Fraction(expected_cay, 1), f"Cayley recovery mismatch at n={n}"
        # Cross-check Cayley against plane_tree_weighted_sum with w_d = 1/d!
        inv_fact_w = [sp.Rational(1, fact(d)) for d in range(n + 1)]
        assert sp.Integer(fact(n)) * plane_tree_weighted_sum(n, inv_fact_w) == sp.Integer(expected_cay)

        spec_rows.append({
            "n": n,
            "cayley_norm": str(Fraction(expected_cay, fact(n))),
            "motzkin": motzkin(n),
            "catalan": catalan(n),
            "large_schroder": large_schroder(n),
            "binary_fuss": fuss_catalan(2, n // 2) if n % 2 == 0 else 0,
            "ternary_fuss": fuss_catalan(3, n // 3) if n % 3 == 0 else 0,
        })
    return {"status": "PASS", "poly_checks": poly_checks, "spec_rows": spec_rows}


def run_suite_5_ursell_growth_and_bounds(max_n: int = 12) -> dict:
    """Suite 5: Exact rational comparisons for normalized second-Ursell constants U_n(w) = P_n(w)."""
    rows = []
    for n in range(max_n + 1):
        cay_u = Fraction(1 if n == 0 else (n + 1) ** (n - 1), fact(n))
        m_u = Fraction(motzkin(n), 1)
        c_u = Fraction(catalan(n), 1)
        s_u = Fraction(large_schroder(n), 1)
        assert m_u <= c_u <= s_u
        if n >= 3:
            assert m_u < c_u
        if n >= 1:
            assert c_u < s_u
        assert cay_u <= m_u
        if n >= 2:
            assert cay_u < m_u
        # Check exact Catalan ratio C_{n+1}/C_n = (4n+2)/(n+2) < 4
        ratio_c = Fraction(catalan(n + 1), catalan(n))
        assert ratio_c == Fraction(4 * n + 2, n + 2)
        assert ratio_c < Fraction(4, 1)
        # Check exact Motzkin <= 3^n and Schroder <= 6^n
        assert m_u <= Fraction(3 ** n, 1)
        assert c_u <= Fraction(4 ** n, 1)
        assert s_u <= Fraction(6 ** n, 1)
        rows.append({
            "n": n,
            "U_cayley": str(cay_u),
            "U_motzkin": int(m_u),
            "U_catalan": int(c_u),
            "U_schroder": int(s_u),
            "catalan_ratio": str(ratio_c),
        })
    return {"status": "PASS", "max_n": max_n, "rows": rows}


def run_all() -> dict:
    report = {
        "suite_1_catalan_and_rigidity": run_suite_1_catalan_and_rigidity(6),
        "suite_2_ballot_and_narayana": run_suite_2_ballot_and_narayana(6),
        "suite_3_k_forests": run_suite_3_k_forests(),
        "suite_4_multivariate_and_specializations": run_suite_4_multivariate_and_specializations(6),
        "suite_5_ursell_growth_and_bounds": run_suite_5_ursell_growth_and_bounds(35),
    }
    return report


def main() -> int:
    report = run_all()
    out_dir = pathlib.Path(__file__).resolve().parent.parent / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "exact_verification_report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )
    print("ALL 5 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED.")
    for k, v in report.items():
        print(f"  {k}: {v['status']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
