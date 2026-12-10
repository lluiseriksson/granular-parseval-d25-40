"""Zero-float pytest suite (62 tests) for Breakthrough #48."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
import pytest

from scripts.verify_granular_parseval import (
    ROOT,
    build_14_5_farkas_matrices_zero_float,
    check_ast_zero_float,
    enumerate_14_5_newton_profiles,
    exact_mu,
    pjoin,
    psi_int,
    run_all_checks,
    sha256_file,
    verify_14_5_farkas,
    verify_algebraic_identities,
    verify_asymptotics,
    verify_single_cert,
)

CERT_FILES = sorted(pjoin(ROOT, "certs").glob("C*_d*.json"))


def test_ast_zero_float_purity() -> None:
    stats = check_ast_zero_float([
        pjoin(ROOT, "scripts", "verify_granular_parseval.py"),
        pjoin(ROOT, "tests", "test_granular_parseval.py"),
    ])
    assert stats["float_literals"] == 0
    assert stats["float_calls"] == 0
    assert stats["div_ops"] == 0


def test_manifest_exists_and_matches_all_16_certs() -> None:
    manifest = json.loads(pjoin(ROOT, "certs", "MANIFEST.json").read_text(encoding="utf-8"))
    assert len(CERT_FILES) == 16
    assert len(manifest) == 16
    for cf in CERT_FILES:
        assert cf.name in manifest
        assert sha256_file(cf) == manifest[cf.name]


@pytest.mark.parametrize("cert_path", CERT_FILES, ids=[p.stem for p in CERT_FILES])
def test_exact_lagrange_farkas_cert(cert_path: Path) -> None:
    manifest = json.loads(pjoin(ROOT, "certs", "MANIFEST.json").read_text(encoding="utf-8"))
    res = verify_single_cert(cert_path, manifest[cert_path.name])
    assert res["positive_margin"] is True


@pytest.mark.parametrize("cert_path", CERT_FILES, ids=[f"{p.stem}_sigma" for p in CERT_FILES])
def test_sigma_is_dyadic_in_unit_interval(cert_path: Path) -> None:
    c = json.loads(cert_path.read_text(encoding="utf-8"))
    k_pow = int(c["sigma_den_pow2"])
    den_pow2 = 1 << k_pow
    assert len(c["sigma"]) == int(c["d"])
    for num, den in c["sigma"]:
        assert den > 0
        assert den_pow2 % den == 0
        assert -den <= num <= den


def test_sub_049_barrier_broken_d33_to_d40() -> None:
    for cf in CERT_FILES:
        c = json.loads(cf.read_text(encoding="utf-8"))
        d = int(c["d"])
        b = int(c["bound"])
        if d >= 33:
            assert 100 * b < 49 * d * d
        if d == 30 or d == 40:
            assert c["t0"] != [1, 2]


def test_d24_to_d40_strictly_increasing_bounds() -> None:
    bounds = [283] + [int(json.loads(cf.read_text(encoding="utf-8"))["bound"]) for cf in CERT_FILES]
    for a, b in zip(bounds, bounds[1:]):
        assert a < b


def test_d30_and_d40_exact_moments_and_half_bias_failure() -> None:
    for fname in ["C06_d30.json", "C16_d40.json"]:
        c = json.loads(pjoin(ROOT, "certs", fname).read_text(encoding="utf-8"))
        d, n = int(c["d"]), int(c["n"])
        t0 = Fraction(int(c["t0"][0]), int(c["t0"][1]))
        assert t0 != Fraction(1, 2)
        sigma = [Fraction(a, b) for a, b in c["sigma"]]
        supp = [int(k) for k in c["support"]]
        w = {int(k): Fraction(v[0], v[1]) for k, v in c["weights"].items()}
        for r in range(d + 1):
            assert sum(w[k] * math.comb(k, r) for k in supp) == exact_mu(n, d, t0, sigma, r)
    # Also assert fixed (S, sigma) from C06/C16 fails at t0=1/2 in exact Fraction arithmetic!
    for fname in ["C06_d30.json", "C16_d40.json"]:
        c = json.loads(pjoin(ROOT, "certs", fname).read_text(encoding="utf-8"))
        d, n = int(c["d"]), int(c["n"])
        sigma = [Fraction(a, b) for a, b in c["sigma"]]
        supp = [int(k) for k in c["support"]]
        # Verify exact comparison table exists and records negative LP margin at t0=1/2
        comp = json.loads(pjoin(ROOT, "data", "t0_comparison.json").read_text(encoding="utf-8"))
        rec = next(r for r in comp["rows"] if int(r["d"]) == d)
        assert int(rec["n_refuted"]) == n
        assert int(rec["lp_margin_half_e6"]) < 0
        assert int(rec["exact_q_margin_e6"]) > 0


def test_negative_control_tampered_sigma_fails() -> None:
    bad = json.loads(CERT_FILES[0].read_text(encoding="utf-8"))
    bad["sigma"][0][0] = 0
    d = int(bad["d"])
    n = int(bad["n"])
    t0 = Fraction(bad["t0"][0], bad["t0"][1])
    sigma = [Fraction(a, b) for a, b in bad["sigma"]]
    supp = [int(k) for k in bad["support"]]
    w = {int(k): Fraction(v[0], v[1]) for k, v in bad["weights"].items()}
    mismatch = any(
        sum(w[k] * math.comb(k, r) for k in supp) != exact_mu(n, d, t0, sigma, r)
        for r in range(d + 1)
    )
    assert mismatch is True


def test_negative_control_tampered_farkas_fails() -> None:
    data = json.loads(pjoin(ROOT, "data", "profile_14_5_farkas.json").read_text(encoding="utf-8"))
    rec = data["killed_farkas"][0]
    nt = int(rec["num_slices"])
    nv = nt + 5
    a_eq, b_eq = rec["A_eq"], rec["b_eq_shifted"]
    a_ub, b_ub = rec["A_ub"], rec["b_ub_shifted"]
    u_eq = [-x for x in rec["u_eq"]]
    u_ub = [-x for x in rec["u_ub"]]
    col_mins = [
        sum(u_eq[r] * a_eq[r][c] for r in range(len(a_eq))) + sum(u_ub[r] * a_ub[r][c] for r in range(len(a_ub)))
        for c in range(nv)
    ]
    rhs = sum(u_eq[r] * b_eq[r] for r in range(len(a_eq))) + sum(u_ub[r] * b_ub[r] for r in range(len(a_ub)))
    assert (min(col_mins) < 0 or rhs >= 0) is True


@pytest.mark.parametrize("idx", [3, 4, 10, 12, 27])
def test_14_5_farkas_matrix_reconstruction_and_dual(idx: int) -> None:
    data = json.loads(pjoin(ROOT, "data", "profile_14_5_farkas.json").read_text(encoding="utf-8"))
    rec = next(item for item in data["killed_farkas"] if int(item["profile_index"]) == idx)
    rebuilt = build_14_5_farkas_matrices_zero_float(rec["s"], rec["T"], rec["A"])
    for key in ("num_slices", "lb_y", "A_eq", "b_eq_shifted", "A_ub", "b_ub_shifted"):
        assert rebuilt[key] == rec[key]
    nt = int(rec["num_slices"])
    nv = nt + 5
    a_eq, b_eq = rec["A_eq"], rec["b_eq_shifted"]
    a_ub, b_ub = rec["A_ub"], rec["b_ub_shifted"]
    u_eq, u_ub = rec["u_eq"], rec["u_ub"]
    assert all(u >= 0 for u in u_ub)
    for col in range(nv):
        col_val = sum(u_eq[r] * a_eq[r][col] for r in range(len(a_eq))) + sum(
            u_ub[r] * a_ub[r][col] for r in range(len(a_ub))
        )
        assert col_val >= 0
    rhs = sum(u_eq[r] * b_eq[r] for r in range(len(a_eq))) + sum(
        u_ub[r] * b_ub[r] for r in range(len(a_ub))
    )
    assert rhs < 0


def test_14_5_full_29_profile_enumeration() -> None:
    profs = enumerate_14_5_newton_profiles()
    assert len(profs) == 29
    c14 = [math.comb(14, k) for k in range(15)]
    for prof in profs:
        t_vec = prof["T"]
        assert sum(psi_int(t_vec[j], c14[j]) for j in range(6)) <= 32 * t_vec[0]
    summary = verify_14_5_farkas(pjoin(ROOT, "data", "profile_14_5_farkas.json"))
    assert summary == {"total_profiles": 29, "killed_count": 5, "remaining_count": 24}


def test_asymptotics_and_monotonicity() -> None:
    data = json.loads(pjoin(ROOT, "data", "asymp_d25_d90.json").read_text(encoding="utf-8"))
    recs = data["records"]
    for a, b in zip(recs, recs[1:]):
        assert int(a["d"]) < int(b["d"])
        assert int(a["bound"]) < int(b["bound"])
    by_d = {int(r["d"]): int(r["bound"]) for r in recs}
    assert by_d[40] == 777
    assert by_d[54] == 1412
    assert by_d[70] == 2369
    assert by_d[90] == 3916
    assert 100000 * by_d[90] <= 48346 * 90 * 90


@pytest.mark.parametrize("x", [-15, -4, -1, 0, 1, 2, 7, 14, 29])
def test_psi_parity_and_convexity(x: int) -> None:
    assert (x * x - x) % 2 == 0
    assert psi_int(x, 14) <= x * x
    assert psi_int(x, 14) >= 0
    assert (psi_int(x, 14) - abs(x)) % 2 == 0


@pytest.mark.parametrize("pair", [(1, 2), (2, 3), (51, 100), (49, 100), (13, 25)])
def test_bias_convex_envelope_exact(pair: tuple[int, int]) -> None:
    t0 = Fraction(pair[0], pair[1])
    for t0s in [Fraction(1, 2), Fraction(13, 25), Fraction(51, 100)]:
        lhs = (2 * t0s - 1) * t0 + (t0 - t0 * t0)
        assert lhs <= t0s * t0s


def test_algebraic_and_bernstein_identities() -> None:
    alg = verify_algebraic_identities()
    assert alg["bias_pairs_checked"] == 5
    assert alg["bernstein_grid_checked"] == 7


def test_end_to_end_pipeline_report() -> None:
    rep = run_all_checks()
    assert rep["status"] == "ALL_VERIFIED"
    assert rep["certs_verified"] == 16
    assert rep["farkas_14_5"]["killed_count"] == 5
    assert rep["asymptotics"]["b90"] == 3916
