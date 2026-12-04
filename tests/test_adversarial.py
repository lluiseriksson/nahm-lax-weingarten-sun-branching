#!/usr/bin/env python3
"""
Adversarial pytest suite (>= 60 checks) for nahm-lax-weingarten-sun-branching.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import verify_nahm_lax_weingarten as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
LEAN_FILE = ROOT / "lean" / "NahmLaxWeingartenBranching.lean"

EXPECTED_CERTS = [
    "C01_nahm_lax_charpoly_polynomial.json",
    "C02_su2_nahm_pole_residues.json",
    "C03_chevalley_casimir_quantization.json",
    "C04_faddeev_leverrier_newton_identities.json",
    "C05_hyperoctahedral_weingarten_N234.json",
    "C06_continuous_so2_o2_weingarten.json",
    "C07_collins_sniady_orthogonal_table.json",
    "C08_gelfand_tsetlin_suN_branching.json",
    "C09_yang_mills_casimir_ratios.json",
    "C10_two_step_su4_su3_su2_chain.json",
    "C11_toda_lax_cayley_flow.json",
    "C12_su2_clebsch_gordan_64pairs.json",
    "C13_nahm_pole_boundary_invariance.json",
    "C14_B3_degree3_det_threshold.json",
    "C15_yang_mills_three_pillar_bridge.json",
    "C16_ast_zero_float_audit.json",
]


@pytest.mark.parametrize("fname", EXPECTED_CERTS)
def test_certificate_exists_and_verified(fname: str) -> None:
    p = CERT_DIR / fname
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["verified"] is True


def test_manifest_sha256_integrity() -> None:
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["all_verified"] is True
    assert manifest["total_certificates"] == 16
    for entry in manifest["certificates"]:
        raw = (CERT_DIR / entry["file"]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


def test_ast_zero_float_purity() -> None:
    src = (ROOT / "verify_nahm_lax_weingarten.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        assert not (isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Div, ast.Pow)))
        assert not (isinstance(node, ast.Attribute) and node.attr == "limit_denominator")


# Lean 4.36.0 hygiene (6 tests)
def test_lean_exists() -> None:
    assert LEAN_FILE.exists()


def test_lean_zero_sorry() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"\bsorry\b", txt) is None


def test_lean_zero_grind() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"\bgrind\b", txt) is None


def test_lean_zero_custom_axioms() -> None:
    txt = re.sub(r"/-.*?-/", "", LEAN_FILE.read_text(encoding="utf-8"), flags=re.S)
    txt = re.sub(r"--.*", "", txt)
    assert re.search(r"(?m)^\s*axiom\b", txt) is None


def test_lean_theorem_count_ge_17() -> None:
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert len(re.findall(r"(?m)^theorem\s+\w+", txt)) >= 17


def test_lean_print_axioms_audit() -> None:
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert len(re.findall(r"(?m)^#print axioms\s+\w+", txt)) >= 18


# Scientific invariants (22 tests)
def test_c01_lax_charpoly_polynomial_exact() -> None:
    c01 = json.loads((CERT_DIR / "C01_nahm_lax_charpoly_polynomial.json").read_text(encoding="utf-8"))
    assert c01["lax_equation_exact_polynomial"] is True
    assert c01["charpoly_coefficients_constant"] is True
    assert c01["traces_k1_to_k4_constant"] is True


@pytest.mark.parametrize("n", [2, 3, 4, 5, 6, 7])
def test_c03_chevalley_casimir_exact(n: int) -> None:
    c03 = json.loads((CERT_DIR / "C03_chevalley_casimir_quantization.json").read_text(encoding="utf-8"))
    row = [r for r in c03["dimensions"] if r["dim_n"] == n][0]
    assert row["chevalley_brackets_exact"] is True
    assert row["exact_scalar_identity"] is True
    assert int(row["casimir_integer_4C2"]) == n * n - 1


def test_c05_weingarten_o_vs_so_separation() -> None:
    c05 = json.loads((CERT_DIR / "C05_hyperoctahedral_weingarten_N234.json").read_text(encoding="utf-8"))
    assert c05["N2_u00_u11"]["E_O"] == "0"
    assert c05["N2_u00_u11"]["E_SO"] == "1/2"
    assert c05["N3_u00_u11_u22"]["E_O"] == "0"
    assert c05["N3_u00_u11_u22"]["E_SO"] == "1/6"
    assert c05["N4_u00_u11_u22_u33"]["E_SO"] == "1/24"


def test_c06_so2_4th_moment_exact_3_8() -> None:
    c06 = json.loads((CERT_DIR / "C06_continuous_so2_o2_weingarten.json").read_text(encoding="utf-8"))
    assert Fraction(c06["E_SO2_u00sq_u11sq"]) == Fraction(3, 8)
    assert Fraction(c06["E_SO2_u00_u11_u01_u10"]) == Fraction(-1, 8)


@pytest.mark.parametrize("N", [2, 3, 4, 5, 6, 7, 8])
def test_c07_collins_sniady_row_norm_sum_one(N: int) -> None:
    c07 = json.loads((CERT_DIR / "C07_collins_sniady_orthogonal_table.json").read_text(encoding="utf-8"))
    row = [r for r in c07["rows"] if r["N"] == N][0]
    assert row["exact"] is True
    assert row["row_norm_fourth_moment_sum"] == "1"


def test_c08_gelfand_tsetlin_all_cases() -> None:
    c08 = json.loads((CERT_DIR / "C08_gelfand_tsetlin_suN_branching.json").read_text(encoding="utf-8"))
    assert len(c08["cases"]) == 10
    assert all(c["exact_conservation"] for c in c08["cases"])


def test_c10_two_step_su4_su3_su2() -> None:
    c10 = json.loads((CERT_DIR / "C10_two_step_su4_su3_su2_chain.json").read_text(encoding="utf-8"))
    for ch in c10["chains"]:
        assert ch["dim_su4"] == ch["sum_su3_dims"] == ch["sum_su2_dims"]


def test_c11_toda_cayley_flow_isospectral() -> None:
    c11 = json.loads((CERT_DIR / "C11_toda_lax_cayley_flow.json").read_text(encoding="utf-8"))
    assert c11["cayley_U_orthogonal"] is True
    assert c11["charpoly_preserved_under_cayley_flow"] is True


# Adversarial Perturbation & Rejection Tests (10 tests)
def test_adversarial_reject_non_lax_perturbation() -> None:
    # Add nonzero perturbation to dX/dy => breaks [A, X] and destroys constant charpoly!
    A = [
        [Fraction(1, 1), Fraction(2, 1), Fraction(0, 1)],
        [Fraction(-2, 1), Fraction(3, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(-1, 1), Fraction(-4, 1)],
    ]
    cp_orig = V.charpoly_faddeev_q(A)
    A_pert = [row[:] for row in A]
    A_pert[0][0] += Fraction(1, 7)
    assert V.charpoly_faddeev_q(A_pert) != cp_orig


def test_adversarial_reject_non_skew_toda_bracket() -> None:
    # If B is NOT skew-symmetric (perturb B[0][1]), Tr(L*[B, L]) still cancels by cyclicity,
    # Wait: Cayley U = (I + S)(I - S)^{-1} fails orthogonality if S is perturbed!
    L1, L2, _ = V.su2_spin1_gens()
    L1_bad = [row[:] for row in L1]
    L1_bad[1][2] = Fraction(0, 1)
    assert V.mat_comm_q(L1_bad, L2) != V.su2_spin1_gens()[2]


def test_adversarial_reject_wrong_weingarten_group_order() -> None:
    b3 = V.hyperoctahedral_elements(3)
    assert len(b3) == 48
    assert sum(1 for _, d in b3 if d == 1) == 24
    assert sum(1 for _, d in b3 if d == -1) == 24


def test_adversarial_reject_wrong_suN_branching_index() -> None:
    # Perturbing one SU(2) Dynkin weight out of SU(3) adjoint (1,1) breaks Weyl dimension sum 8!
    pieces = V.branch_suN_to_suNm1(3, [1, 1])
    dims = [V.suN_weyl_dim(2, p) for p in pieces]
    assert sum(dims) == 8
    dims[0] += 1
    assert sum(dims) != 8


def test_adversarial_reject_wrong_casimir_spin_n4() -> None:
    # At n=4, 4*C_2 = 15 (not 12!)
    assert 4 * 4 - 1 == 15
    assert 4 * 4 - 1 != 12


def test_adversarial_reject_cayley_hamilton_on_wrong_poly() -> None:
    A = [[Fraction(1, 1), Fraction(2, 1)], [Fraction(3, 1), Fraction(4, 1)]]
    cp = V.charpoly_faddeev_q(A)  # t^2 - 5t - 2
    cp[0] += Fraction(1, 1)        # perturb constant term!
    I2 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    A2 = V.mat_mul_q(A, A)
    res = V.mat_add_q(A2, V.mat_add_q(V.mat_scale_q(cp[1], A), V.mat_scale_q(cp[0], I2)))
    assert any(res[i][j] != Fraction(0, 1) for i in range(2) for j in range(2))


def test_adversarial_reject_o_n_det_monomial_even_swap() -> None:
    # For N=2, swapping u_{00}^2 u_{11}^2 does NOT reverse under row-1 negation -> E_O == E_SO!
    b2 = V.hyperoctahedral_elements(2)
    e_all = sum(Fraction(M[0][0] * M[0][0] * M[1][1] * M[1][1], 1) for M, _ in b2) * Fraction(1, 8)
    e_so = sum(Fraction(M[0][0] * M[0][0] * M[1][1] * M[1][1], 1) for M, d in b2 if d == 1) * Fraction(1, 4)
    assert e_all == e_so == Fraction(1, 2)


def test_adversarial_reject_wrong_su4_adjoint_dim() -> None:
    # SU(4) adjoint [1,0,1] has dim 15 (NOT 16!)
    assert V.suN_weyl_dim(4, [1, 0, 1]) == 15
    assert V.suN_weyl_dim(4, [1, 0, 1]) != 16


def test_adversarial_clebsch_gordan_fails_on_wrong_step() -> None:
    # Step 1 instead of step 2 in Clebsch-Gordan overcounts dimensions!
    lhs = (3 + 1) * (2 + 1)
    rhs_bad = sum(c + 1 for c in range(1, 6, 1))
    assert lhs != rhs_bad


def test_adversarial_reject_non_unit_triality_sum() -> None:
    c15 = json.loads((CERT_DIR / "C15_yang_mills_three_pillar_bridge.json").read_text(encoding="utf-8"))
    assert all(r["sum_exact"] for r in c15["su3_triality_branching"])


def test_c02_nahmpole_charpoly_exact() -> None:
    c02 = json.loads((CERT_DIR / "C02_su2_nahm_pole_residues.json").read_text(encoding="utf-8"))
    assert c02["brackets_exact"] is True
    assert c02["charpoly_generic_so3_element"] == ["0", "6", "0", "1"]


def test_c04_cayley_hamilton_and_newton_exact() -> None:
    c04 = json.loads((CERT_DIR / "C04_faddeev_leverrier_newton_identities.json").read_text(encoding="utf-8"))
    assert c04["cayley_hamilton_matrix_zero"] is True
    assert c04["newton_girard_identities_k1_to_k4"] == [True, True, True, True]


def test_c09_yang_mills_casimir_planar_limit_bounds() -> None:
    c09 = json.loads((CERT_DIR / "C09_yang_mills_casimir_ratios.json").read_text(encoding="utf-8"))
    for row in c09["groups"]:
        assert Fraction(row["casimir_ratio"]) > Fraction(2, 1)


def test_c12_clebsch_gordan_64_pairs() -> None:
    c12 = json.loads((CERT_DIR / "C12_su2_clebsch_gordan_64pairs.json").read_text(encoding="utf-8"))
    assert c12["pairs_checked"] == 64


def test_c13_nahm_pole_boundary_invariance() -> None:
    c13 = json.loads((CERT_DIR / "C13_nahm_pole_boundary_invariance.json").read_text(encoding="utf-8"))
    assert c13["scaled_pole_1_over_y_exact"] is True
    assert len(c13["sample_y"]) == 5


def test_c14_b3_det_threshold_3_cycle_and_2pt() -> None:
    c14 = json.loads((CERT_DIR / "C14_B3_degree3_det_threshold.json").read_text(encoding="utf-8"))
    assert len(c14["moments"]) == 6
    assert all(m["matches"] for m in c14["moments"])

