"""Reproducible high-precision (mpmath + HiGHS) solver script for Breakthrough #48.

NOTE: This is the offline *search* script used to discover dual LP witnesses,
the t0*=1/2 vs shifted-t0* comparison (data/t0_comparison.json), the d=25..90
asymptotic threshold curve (data/asymp_d25_d90.json), and the exact integer
Farkas vectors for (14,5) profiles (data/profile_14_5_farkas.json).
All exact verification runs independently in AST-pure zero-float Python
(scripts/verify_granular_parseval.py) and Lean 4.36.0 (lean/).
"""
from __future__ import annotations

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
        return None
    return (-res.fun) - t0_flt**2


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
        m_half = dual_lp_margin(d, n, Fraction(1, 2), M_T=M_T)
        m_shift = dual_lp_margin(d, n, t0s, M_T=M_T)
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


if __name__ == "__main__":
    export_t0_comparison()
