"""Pytest suite for ARR-2026-70YEZS0RW882CVNM v2 exact zero-float verification."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_clean() -> None:
    errors = ast_zero_float_audit.audit_repository(ROOT)
    assert errors == [], f"AST zero-float violations: {errors}"


def test_suite_1_catalan_and_child_vector_rigidity() -> None:
    res = exact_verify.run_suite_1_catalan_and_rigidity(6)
    assert res["status"] == "PASS"
    assert [r["catalan"] for r in res["rows"]] == [1, 1, 2, 5, 14, 42, 132]


def test_suite_2_ballot_and_narayana_refinements() -> None:
    res = exact_verify.run_suite_2_ballot_and_narayana(6)
    assert res["status"] == "PASS"
    assert res["ballot_table"][4] == [5, 5, 3, 1]
    assert res["narayana_table"][4] == [1, 6, 6, 1]


def test_suite_3_k_rooted_spanning_forests() -> None:
    res = exact_verify.run_suite_3_k_forests()
    assert res["status"] == "PASS"
    assert res["cases_checked"] == 22


def test_suite_4_multivariate_and_specializations() -> None:
    res = exact_verify.run_suite_4_multivariate_and_specializations(6)
    assert res["status"] == "PASS"
    motz = [r["motzkin"] for r in res["spec_rows"]]
    schr = [r["large_schroder"] for r in res["spec_rows"]]
    assert motz == [1, 1, 2, 4, 9, 21, 51]
    assert schr == [1, 2, 6, 22, 90, 394, 1806]


def test_suite_5_ursell_growth_and_bounds() -> None:
    res = exact_verify.run_suite_5_ursell_growth_and_bounds(35)
    assert res["status"] == "PASS"
    assert res["rows"][6]["U_catalan"] == 132
    assert res["rows"][6]["catalan_ratio"] == "13/4"


def test_exact_degree_profile_witnesses() -> None:
    # Check explicit n=4 degree-profile decomposition of 4! * C_4 = 336
    vecs = exact_verify.enumerate_spanning_trees_child_vectors(4)
    profile_sums: dict[tuple[int, ...], int] = {}
    for vec in vecs:
        prof = [0] * 5
        pf = 1
        for c in vec:
            prof[c] += 1
            pf *= exact_verify.fact(c)
        key = tuple(prof)
        profile_sums[key] = profile_sums.get(key, 0) + pf
    # Five integer partitions / degree profiles for n=4:
    # (1,4,0,0,0): 24*1 = 24
    # (2,2,1,0,0): 24*6 = 144
    # (3,0,2,0,0): 24*2 = 48
    # (3,1,0,1,0): 24*4 = 96
    # (4,0,0,0,1): 24*1 = 24
    assert profile_sums == {
        (1, 4, 0, 0, 0): 24,
        (2, 2, 1, 0, 0): 144,
        (3, 0, 2, 0, 0): 48,
        (3, 1, 0, 1, 0): 96,
        (4, 0, 0, 0, 1): 24,
    }
    assert sum(profile_sums.values()) == exact_verify.fact(4) * exact_verify.catalan(4)
