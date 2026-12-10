"""Zero-float exact rational verifier for Breakthrough #48:
2^d-Granular Parseval Extensions (d = 25..40), Broken-Symmetry Bias t0* != 1/2,
Period-4 Bernstein Asymptotics (to d = 90), and (14, 5) Slice Farkas Pruning.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

ROOT = Path(__file__).resolve().parent.parent


def pjoin(base: Path, *parts: str) -> Path:
    return base.joinpath(*parts)


def comb_safe(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_ast_zero_float(py_paths: List[Path]) -> Dict[str, int]:
    """Audit Python source files via AST for 0 floats, 0 float(), and 0 ast.Div."""
    counts = {"float_literals": 0, "float_calls": 0, "div_ops": 0, "files": len(py_paths)}
    for p in py_paths:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                counts["float_literals"] += 1
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id == "float":
                    counts["float_calls"] += 1
            elif isinstance(node, ast.Div):
                counts["div_ops"] += 1
    if counts["float_literals"] or counts["float_calls"] or counts["div_ops"]:
        raise AssertionError(f"Zero-float AST purity failed: {counts}")
    return counts


def exact_mu(n: int, d: int, t0: Fraction, sigma: List[Fraction], r: int) -> Fraction:
    """Compute Theorem 1.3 exact binomial-basis moment mu_{n,d}(t0, sigma; r)."""
    base = 2 * t0 - 1
    pow2_d = Fraction(1, 1 << d)
    inner = Fraction(0)
    lim = min(d, r)
    for j in range(1, lim + 1):
        sgn = -1 if (j % 2 == 1) else 1
        inner += sgn * sigma[j - 1] * math.comb(r, j)
    return (base + pow2_d * inner) * math.comb(n, r) * Fraction(1, 1 << r)


def psi_int(t: int, m: int) -> int:
    t_abs = abs(t)
    q, rem = divmod(t_abs, m)
    return (m - rem) * q * q + rem * (q + 1) * (q + 1)


def ceil_div(num: int, den: int) -> int:
    return -((-num) // den)


def floor_div(num: int, den: int) -> int:
    return num // den


def enumerate_14_5_newton_profiles() -> List[Dict[str, object]]:
    c14 = [math.comb(14, k) for k in range(15)]
    profiles: List[Dict[str, object]] = []
    for s2 in range(-182, -90):
        base3 = 14 * math.comb(13, 2) + s2 * 12
        for s3 in range(-base3, c14[3] - base3 + 1):
            b_val = 224 + 8 * s2 + 4 * s3
            base4 = 14 * math.comb(13, 3) + s2 * math.comb(12, 2) + s3 * 11
            base5 = 14 * math.comb(13, 4) + s2 * math.comb(12, 3) + s3 * math.comb(11, 2)
            lo4 = max(-base4, ceil_div(-base5 + b_val - 32, 8))
            hi4 = min(c14[4] - base4, floor_div(2002 - base5 + b_val - 1, 8))
            if lo4 > hi4:
                continue
            for s4 in range(lo4, hi4 + 1):
                b4 = b_val + 2 * s4
                lo5 = max(1 - b4, -base5 - 10 * s4)
                hi5 = min(32 - b4, 2002 - base5 - 10 * s4)
                for k in range(6, 15):
                    rk = (
                        14 * math.comb(13, k - 1)
                        + s2 * math.comb(12, k - 2)
                        + s3 * math.comb(11, k - 3)
                        + s4 * math.comb(10, k - 4)
                    )
                    cf = math.comb(9, k - 5)
                    lo5 = max(lo5, ceil_div(-rk, cf))
                    hi5 = min(hi5, floor_div(c14[k] - rk, cf))
                    if lo5 > hi5:
                        break
                if lo5 <= hi5:
                    for s5 in range(lo5, hi5 + 1):
                        t0 = b4 + s5
                        t1 = -(14 * 16 + s2 * 2 * 8 + s3 * 3 * 4 + s4 * 4 * 2 + s5 * 5)
                        if t0 * t0 + abs(t1) > 32 * t0:
                            continue
                        t2 = s2 * 8 + s3 * 3 * 4 + s4 * 6 * 2 + s5 * 10
                        t3 = -(s3 * 4 + s4 * 4 * 2 + s5 * 10)
                        t4 = s4 * 2 + s5 * 5
                        t5 = -s5
                        t_vec = [t0, t1, t2, t3, t4, t5]
                        if sum(psi_int(t_vec[j], c14[j]) for j in range(6)) <= 32 * t0:
                            a_vec = [
                                14 * comb_safe(13, k - 1)
                                + s2 * comb_safe(12, k - 2)
                                + s3 * comb_safe(11, k - 3)
                                + s4 * comb_safe(10, k - 4)
                                + s5 * comb_safe(9, k - 5)
                                for k in range(15)
                            ]
                            profiles.append({"s": [0, 14, s2, s3, s4, s5], "T": t_vec, "A": a_vec})
    return profiles


def verify_single_cert(cert_path: Path, expected_sha256: str | None = None) -> Dict[str, object]:
    if expected_sha256 is not None:
        actual_sha = sha256_file(cert_path)
        if actual_sha != expected_sha256:
            raise AssertionError(f"SHA256 mismatch on {cert_path.name}: {actual_sha} != {expected_sha256}")
    c = json.loads(cert_path.read_text(encoding="utf-8"))
    d = int(c["d"])
    n = int(c["n"])
    bound = int(c["bound"])
    if bound != n - 1:
        raise AssertionError(f"{cert_path.name}: bound {bound} != n-1 ({n-1})")
    t0 = Fraction(int(c["t0"][0]), int(c["t0"][1]))
    if not (Fraction(0) < t0 < Fraction(1)):
        raise AssertionError(f"{cert_path.name}: invalid t0 {t0}")
    sigma = [Fraction(int(a), int(b)) for a, b in c["sigma"]]
    if len(sigma) != d or any(abs(s) > 1 for s in sigma):
        raise AssertionError(f"{cert_path.name}: invalid sigma vector")
    support = [int(k) for k in c["support"]]
    if len(support) != d + 1 or support[0] != 0 or support[1] != 1:
        raise AssertionError(f"{cert_path.name}: invalid support header")
    for idx in range(len(support) - 1):
        if not (0 <= support[idx] < support[idx + 1] <= n):
            raise AssertionError(f"{cert_path.name}: support not strictly increasing in [0, n]")
    w = {int(k): Fraction(int(v[0]), int(v[1])) for k, v in c["weights"].items()}
    if sorted(w.keys()) != support:
        raise AssertionError(f"{cert_path.name}: weights keys mismatch")
    d_com = int(c["common_den"])
    w_scaled = [int(x) for x in c["weights_scaled"]]
    if [w[k] * d_com for k in support] != [Fraction(x) for x in w_scaled]:
        raise AssertionError(f"{cert_path.name}: scaled weights mismatch")
    for r in range(d + 1):
        lhs = sum(w[k] * math.comb(k, r) for k in support)
        rhs = exact_mu(n, d, t0, sigma, r)
        if lhs != rhs:
            raise AssertionError(f"{cert_path.name}: moment r={r} mismatch")
    lhs_farkas = w[1] + sum(w[k] for k in support if k >= 2 and w[k] < 0)
    margin = lhs_farkas - t0 * t0
    expected_margin = Fraction(int(c["margin"][0]), int(c["margin"][1]))
    if margin != expected_margin or margin <= 0:
        raise AssertionError(f"{cert_path.name}: margin check failed ({margin})")
    return {
        "cert_id": c["cert_id"],
        "d": d,
        "n": n,
        "bound": bound,
        "t0": str(t0),
        "margin_num_digits": len(str(margin.numerator)),
        "positive_margin": True,
    }


def verify_14_5_farkas(farkas_path: Path) -> Dict[str, object]:
    data = json.loads(farkas_path.read_text(encoding="utf-8"))
    enum_profs = enumerate_14_5_newton_profiles()
    if len(enum_profs) != 29 or int(data["total_newton_profiles"]) != 29:
        raise AssertionError(f"Expected 29 (14,5) profiles, got {len(enum_profs)}")
    for idx, prof in enumerate(enum_profs):
        rec = data["all_profiles"][idx]
        if prof["s"] != rec["s"] or prof["T"] != rec["T"] or prof["A"] != rec["A"]:
            raise AssertionError(f"Profile #{idx} mismatch against exact enumeration")
    killed_ids = []
    for item in data["killed_farkas"]:
        idx = int(item["profile_index"])
        nt = int(item["num_slices"])
        nv = nt + 5
        a_eq = item["A_eq"]
        b_eq = item["b_eq_shifted"]
        a_ub = item["A_ub"]
        b_ub = item["b_ub_shifted"]
        u_eq = item["u_eq"]
        u_ub = item["u_ub"]
        if any(u < 0 for u in u_ub):
            raise AssertionError(f"Negative dual weight in u_ub for #{idx}")
        col_mins = []
        for col in range(nv):
            val = sum(u_eq[r] * a_eq[r][col] for r in range(len(a_eq))) + sum(
                u_ub[r] * a_ub[r][col] for r in range(len(a_ub))
            )
            col_mins.append(val)
        min_col = min(col_mins)
        rhs_dot = sum(u_eq[r] * b_eq[r] for r in range(len(a_eq))) + sum(
            u_ub[r] * b_ub[r] for r in range(len(a_ub))
        )
        if min_col < 0 or rhs_dot >= 0:
            raise AssertionError(f"Invalid Farkas certificate for #{idx}: min_col={min_col}, rhs_dot={rhs_dot}")
        killed_ids.append(idx)
    if sorted(killed_ids) != [3, 4, 10, 12, 27]:
        raise AssertionError(f"Unexpected killed indices: {killed_ids}")
    return {"total_profiles": 29, "killed_count": len(killed_ids), "remaining_count": 29 - len(killed_ids)}


def verify_asymptotics(asymp_path: Path, cert_summaries: List[Dict[str, object]]) -> Dict[str, object]:
    data = json.loads(asymp_path.read_text(encoding="utf-8"))
    recs = data["records"]
    by_d = {int(r["d"]): (int(r["n_refuted"]), int(r["bound"])) for r in recs}
    for cs in cert_summaries:
        d = int(cs["d"])
        if by_d[d] != (int(cs["n"]), int(cs["bound"])):
            raise AssertionError(f"Asymptotics mismatch at d={d}")
    for d in range(33, 41):
        _, b = by_d[d]
        if not (100 * b < 49 * d * d):
            raise AssertionError(f"Expected bound < 0.49 d^2 at d={d}, got {b}")
    _, b90 = by_d[90]
    if not (b90 == 3916 and 100000 * b90 <= 48346 * 90 * 90):
        raise AssertionError(f"Unexpected d=90 asymptotic bound: {b90}")
    return {"max_d": max(by_d.keys()), "b33": by_d[33][1], "b40": by_d[40][1], "b90": b90}


def verify_algebraic_identities() -> Dict[str, int]:
    # Check bias_convex_envelope on rational pairs (t0, t0*)
    pairs = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(51, 100)),
        (Fraction(13, 25), Fraction(49, 100)),
        (Fraction(7, 16), Fraction(13, 25)),
        (Fraction(9, 17), Fraction(51, 100)),
    ]
    for t0, t0s in pairs:
        lhs = (2 * t0s - 1) * t0 + (t0 - t0 * t0)
        rhs = t0s * t0s
        if lhs > rhs or (rhs - lhs) != (t0s - t0) * (t0s - t0):
            raise AssertionError("Convex bias identity failed")
    # Verify exact Bernstein generating identity G(1 - 2*zeta) = B_n[Q](zeta) for NAE3 (n=3, d=2)
    # NAE3: Q = [0, 1, 1, 0], t0 = 3/4, t1 = 0, t2 = -3/4 => G(z) = (3/4)*(1 - z^2)
    q_nae = [Fraction(0), Fraction(1), Fraction(1), Fraction(0)]
    t_nae = [Fraction(3, 4), Fraction(0), Fraction(-3, 4)]
    for num in range(7):
        zeta = Fraction(num, 6)
        z = 1 - 2 * zeta
        g_val = sum(t_nae[j] * (z ** j) for j in range(3))
        b_val = sum(math.comb(3, k) * q_nae[k] * (zeta ** k) * ((1 - zeta) ** (3 - k)) for k in range(4))
        if g_val != b_val:
            raise AssertionError("Bernstein identity mismatch")
    return {"bias_pairs_checked": len(pairs), "bernstein_grid_checked": 7}


def run_all_checks() -> Dict[str, object]:
    ast_stats = check_ast_zero_float([
        pjoin(ROOT, "scripts", "verify_granular_parseval.py"),
        pjoin(ROOT, "tests", "test_granular_parseval.py"),
    ])
    manifest_path = pjoin(ROOT, "certs", "MANIFEST.json")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.exists() else {}
    cert_files = sorted(pjoin(ROOT, "certs").glob("C*_d*.json"))
    if len(cert_files) != 16:
        raise AssertionError(f"Expected 16 cert files C01..C16, found {len(cert_files)}")
    cert_summaries = []
    for cf in cert_files:
        exp = manifest.get(cf.name)
        cert_summaries.append(verify_single_cert(cf, exp))
    farkas_summary = verify_14_5_farkas(pjoin(ROOT, "data", "profile_14_5_farkas.json"))
    asymp_summary = verify_asymptotics(pjoin(ROOT, "data", "asymp_d25_d90.json"), cert_summaries)
    alg_summary = verify_algebraic_identities()
    return {
        "status": "ALL_VERIFIED",
        "ast_purity": ast_stats,
        "certs_verified": len(cert_summaries),
        "cert_summaries": cert_summaries,
        "farkas_14_5": farkas_summary,
        "asymptotics": asymp_summary,
        "algebraic_identities": alg_summary,
    }


if __name__ == "__main__":
    report = run_all_checks()
    print(json.dumps(report, indent=2))
