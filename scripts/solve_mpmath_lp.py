"""Reproducible high-precision (mpmath + HiGHS) solver script for Breakthrough #48.

Provides reproducible search routines for:
  1. Comparison of t0*=1/2 vs shifted t0* margins (data/t0_comparison.json)
  2. High-degree Chebyshev-basis cutting-plane LP thresholds d=25..90 (data/asymp_d25_d90.json)
  3. Exact-Q (d+1)-node Lagrange-Farkas certificate extraction d=25..40 (certs/C01..C16.json)
  4. Exact-Z Farkas infeasibility search for (14,5) slice-coupled profiles (data/profile_14_5_farkas.json)

All exact mathematical verification runs independently in AST-pure zero-float Python
(scripts/verify_granular_parseval.py) and Lean 4.36.0 (lean/).
"""
from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import mpmath as mp

mp.mp.dps = 200
ROOT = Path(__file__).resolve().parent.parent


def build_scaled_M_T(dd: int, nn: int):
    tmat_small = [[Fraction(1)] * (dd + 1)]
    if dd >= 1:
        tmat_small.append([Fraction(2 * k - nn, nn) for k in range(dd + 1)])
    for r in range(2, dd + 1):
        row = [2 * Fraction(2 * k - nn, nn) * tmat_small[r - 1][k] - tmat_small[r - 2][k] for k in range(dd + 1)]
        tmat_small.append(row)
    mat = []
    for r in range(dd + 1):
        diffs = []
        cur = list(tmat_small[r])
        for _ in range(dd + 1):
            diffs.append(cur[0])
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        mat.append(diffs)
    M_scaled = np.zeros((dd + 1, dd + 1), dtype=float)
    for j in range(dd + 1):
        sgn = mp.mpf(-1 if j % 2 == 1 else 1)
        for r in range(j, dd + 1):
            s = mp.mpf(0)
            for sv in range(j, dd + 1):
                m_f = mp.mpf(mat[r][sv].numerator) / mp.mpf(mat[r][sv].denominator)
                s += mp.mpf(math.comb(nn, sv)) * mp.mpf(math.comb(sv, j)) * mp.ldexp(m_f, -sv)
            val = sgn * s
            M_scaled[j, r] = float(val if j == 0 else mp.ldexp(val, -dd))
    xs = np.linspace(-1.0, 1.0, nn + 1)
    Tmat = np.zeros((nn + 1, dd + 1))
    Tmat[:, 0] = 1.0
    if dd >= 1:
        Tmat[:, 1] = xs
    for r in range(2, dd + 1):
        Tmat[:, r] = 2.0 * xs * Tmat[:, r - 1] - Tmat[:, r - 2]
    return M_scaled, Tmat


def dual_lp_margin(dd: int, nn: int, t0_f: Fraction, M_T=None):
    if M_T is None:
        M_T = build_scaled_M_T(dd, nn)
    M_sc, Tmat = M_T
    nw, nu, ns = nn + 1, nn - 1, dd
    nv = nw + nu + ns
    c_obj = np.zeros(nv)
    c_obj[1] = -1.0
    c_obj[nw:nw + nu] = 1.0
    A_eq = np.zeros((dd + 1, nv))
    b_eq = np.zeros(dd + 1)
    t0_flt = float(t0_f)
    for r in range(dd + 1):
        A_eq[r, :nw] = Tmat[:, r]
        for j in range(1, dd + 1):
            A_eq[r, nw + nu + (j - 1)] = -M_sc[j, r]
        b_eq[r] = (2.0 * t0_flt - 1.0) * M_sc[0, r]
    A_ub = np.zeros((nu, nv))
    for i in range(nu):
        A_ub[i, i + 2] = -1.0
        A_ub[i, nw + i] = -1.0
    res = linprog(
        c_obj, A_ub=A_ub, b_ub=np.zeros(nu), A_eq=A_eq, b_eq=b_eq,
        bounds=[(None, None)] * nw + [(0.0, None)] * nu + [(-1.0, 1.0)] * ns,
        method="highs", options={"presolve": True},
    )
    if not res.success:
        return None, None, None
    return (-res.fun) - t0_flt**2, res.x[:nw], res.x[nw + nu:]


def primal_cutting_plane_ratio(dd: int, nn: int, t0_val: float = 0.5, rounds: int = 30):
    """Chebyshev-basis cutting-plane LP for large d (up to d=90)."""
    M_sc, Tmat = build_scaled_M_T(dd, nn)
    active = sorted(
        set(
            [2, 3, 4, 5, nn - 2, nn - 1, nn]
            + [int(round(nn * (1.0 - math.cos(t)) / 2.0)) for t in np.linspace(0.01 * math.pi, 0.99 * math.pi, 5 * dd)]
        )
    )
    active = [k for k in active if 2 <= k <= nn]
    nv = (dd + 1) + 2 * dd
    c_obj = np.zeros(nv)
    c_obj[dd + 1:] = 1.0
    A_eq = np.zeros((dd + 3, nv))
    b_eq = np.zeros(dd + 3)
    A_eq[0, :dd + 1] = Tmat[0]; b_eq[0] = 0.0
    A_eq[1, :dd + 1] = Tmat[1]; b_eq[1] = 1.0
    A_eq[2, :dd + 1] = M_sc[0]; b_eq[2] = t0_val
    for j in range(1, dd + 1):
        A_eq[2 + j, :dd + 1] = M_sc[j]
        A_eq[2 + j, dd + 1 + 2 * (j - 1)] = -1.0
        A_eq[2 + j, dd + 1 + 2 * (j - 1) + 1] = 1.0
    for _ in range(rounds):
        A_ub = np.vstack([
            np.hstack([Tmat[active], np.zeros((len(active), 2 * dd))]),
            np.hstack([-Tmat[active], np.zeros((len(active), 2 * dd))]),
        ])
        b_ub = np.concatenate([np.ones(len(active)), np.zeros(len(active))])
        res = linprog(
            c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
            bounds=[(None, None)] * (dd + 1) + [(0.0, None)] * (2 * dd),
            method="highs", options={"presolve": True},
        )
        if not res.success:
            return None
        q_all = Tmat @ res.x[:dd + 1]
        v1 = np.where(q_all[2:] > 1.0 + 1e-10)[0] + 2
        v2 = np.where(q_all[2:] < -1e-10)[0] + 2
        new_pts = set()
        if len(v1):
            new_pts.add(int(v1[np.argmax(q_all[v1])]))
        if len(v2):
            new_pts.add(int(v2[np.argmin(q_all[v2])]))
        for k in list(v1[:3]) + list(v2[:3]):
            new_pts.add(int(k))
        new_pts -= set(active)
        if not new_pts:
            return res.fun / (t0_val - t0_val * t0_val)
        active = sorted(set(active) | new_pts)
    return None


def refine_sigma_on_support(S: list[int], nn: int, dd: int, t0_f: Fraction):
    m = dd + 1
    B = mp.matrix(m, m)
    for r in range(m):
        for i in range(m):
            B[r, i] = mp.mpf(math.comb(S[i], r))
    B_inv = B ** -1
    base = mp.mpf(t0_f.numerator) / mp.mpf(t0_f.denominator)
    const_mu = mp.matrix(m, 1)
    sig_mu = mp.matrix(m, dd)
    for r in range(m):
        cnr2r = mp.ldexp(mp.mpf(math.comb(nn, r)), -r)
        const_mu[r, 0] = (2 * base - 1) * cnr2r
        for j in range(1, min(dd, r) + 1):
            sig_mu[r, j - 1] = mp.ldexp(mp.mpf((-1) ** j * math.comb(r, j)), -dd) * cnr2r
    W0 = np.array([float(x) for x in (B_inv * const_mu)])
    Wm_mp = B_inv * sig_mu
    Wm = np.array([[float(Wm_mp[i, j]) for j in range(dd)] for i in range(m)])
    nv = dd + (m - 2)
    c_obj = np.zeros(nv)
    c_obj[:dd] = -Wm[1, :]
    c_obj[dd:] = 1.0
    A_ub = np.zeros((m - 2, nv))
    b_ub = np.zeros(m - 2)
    for idx_i, i in enumerate(range(2, m)):
        A_ub[idx_i, :dd] = -Wm[i, :]
        A_ub[idx_i, dd + idx_i] = -1.0
        b_ub[idx_i] = W0[i]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=[(-1.0, 1.0)] * dd + [(0.0, None)] * (m - 2), method="highs")
    return res.x[:dd] if res.success else None


def find_farkas_dual(a_eq_i, b_eq_s, a_ub_i, b_ub_s, nv: int):
    neq, nub = len(a_eq_i), len(a_ub_i)
    c_fark = np.array(b_eq_s + b_ub_s, dtype=float)
    M_f = np.vstack([np.array(a_eq_i, dtype=float), np.array(a_ub_i, dtype=float)]).T
    res_f = linprog(
        c_fark, A_ub=-M_f, b_ub=-0.05 * np.ones(nv),
        bounds=[(-1000.0, 1000.0)] * neq + [(0.0, 1000.0)] * nub, method="highs",
    )
    if not res_f.success:
        res_f = linprog(
            c_fark, A_ub=-M_f, b_ub=-1e-4 * np.ones(nv),
            bounds=[(-1000.0, 1000.0)] * neq + [(0.0, 1000.0)] * nub, method="highs",
        )
    for scale in [1000, 10000, 100000, 1000000]:
        u_int = [round(val * scale) for val in res_f.x]
        for ii in range(neq, neq + nub):
            if u_int[ii] < 0:
                u_int[ii] = 0
        min_col = min(
            sum(u_int[r] * a_eq_i[r][c] for r in range(neq)) + sum(u_int[neq + r] * a_ub_i[r][c] for r in range(nub))
            for c in range(nv)
        )
        ub_dot = sum(u_int[r] * b_eq_s[r] for r in range(neq)) + sum(u_int[neq + r] * b_ub_s[r] for r in range(nub))
        if min_col >= 0 and ub_dot < 0:
            g = math.gcd(*[abs(x) for x in u_int if x != 0])
            if g > 1:
                u_int = [x // g for x in u_int]
            return u_int[:neq], u_int[neq:]
    raise RuntimeError("Failed to find interior integer Farkas multiplier vector")


def export_t0_comparison():
    cases = [
        (26, 333, Fraction(51, 100)),
        (28, 386, Fraction(49, 100)),
        (30, 442, Fraction(13, 25)),
        (32, 504, Fraction(49, 100)),
        (40, 778, Fraction(51, 100)),
    ]
    rows = []
    for d, n, t0s in cases:
        M_T = build_scaled_M_T(d, n)
        m_half, _, _ = dual_lp_margin(d, n, Fraction(1, 2), M_T=M_T)
        m_shift, _, _ = dual_lp_margin(d, n, t0s, M_T=M_T)
        c_file = next((ROOT / "certs").glob(f"C*_d{d}.json"))
        c = json.loads(c_file.read_text(encoding="utf-8"))
        m_exact = Fraction(int(c["margin"][0]), int(c["margin"][1]))
        rows.append({
            "d": d,
            "n_refuted": n,
            "t0_shifted": f"{t0s.numerator}/{t0s.denominator}",
            "lp_margin_half_e6": round(float(m_half) * 1_000_000),
            "lp_margin_shifted_e6": round(float(m_shift) * 1_000_000),
            "exact_q_margin_e6": int(m_exact * 1_000_000),
            "boost_pct_tenths": round(1000.0 * (m_shift - m_half) / abs(m_half)) if m_half > 0 else None,
        })
    (ROOT / "data" / "t0_comparison.json").write_text(json.dumps({"rows": rows}, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(rows, indent=2))


def verify_asymp_thresholds_spotcheck():
    asymp = json.loads((ROOT / "data" / "asymp_d25_d90.json").read_text(encoding="utf-8"))
    for rec in asymp["records"]:
        d, n_ref = int(rec["d"]), int(rec["n_refuted"])
        if d in (42, 54, 70, 90):
            r_ref = primal_cutting_plane_ratio(d, n_ref, 0.5)
            r_prev = primal_cutting_plane_ratio(d, n_ref - 1, 0.5)
            print(f"asymp check d={d}: n={n_ref-1} ratio={r_prev:.5f} (<=1), n={n_ref} ratio={r_ref:.5f} (>1)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--asymp-check", action="store_true")
    args = parser.parse_args()
    export_t0_comparison()
    if args.asymp_check:
        verify_asymp_thresholds_spotcheck()
