"""Generate 3 publication-grade 300-DPI figures for Breakthrough #48 on OVH."""
from __future__ import annotations

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1(certs, asymp):
    prev_bounds = [
        (4, 9), (5, 14), (6, 20), (7, 26), (8, 33), (9, 42), (10, 51), (11, 61),
        (12, 72), (13, 84), (14, 97), (15, 111), (16, 126), (17, 142), (18, 159),
        (19, 177), (20, 196), (21, 217), (22, 238), (23, 260), (24, 283),
    ]
    d_prev = np.array([x[0] for x in prev_bounds])
    r_prev = np.array([x[1] / (x[0] ** 2) for x in prev_bounds])

    d_new = np.array([int(c["d"]) for c in certs])
    r_new = np.array([int(c["bound"]) / (int(c["d"]) ** 2) for c in certs])

    d_asym = np.array([int(r["d"]) for r in asymp["records"] if int(r["d"]) > 40])
    r_asym = np.array([int(r["bound"]) / (int(r["d"]) ** 2) for r in asymp["records"] if int(r["d"]) > 40])

    fig, ax = plt.subplots(figsize=(9.2, 5.2), constrained_layout=True)
    ax.plot(d_prev, r_prev, "o-", color="#5B6770", lw=1.6, ms=4.5, label=r"Prior exact-$\mathbb{Q}$ ($d=4\text{–}24$)")
    ax.plot(d_new, r_new, "s-", color="#0B5394", lw=2.0, ms=5.2, label=r"New exact-$\mathbb{Q}$ ($d=25\text{–}40$, Lean verified)")
    ax.plot(d_asym, r_asym, "D--", color="#B45309", lw=1.6, ms=5.0, label=r"High-$d$ LP thresholds ($d=42\text{–}90$)")

    ax.axhline(0.50, color="#991B1B", ls=":", lw=1.3, label=r"$0.50\,d^2$ quadratic parity benchmark")
    ax.axhline(0.49, color="#047857", ls="-.", lw=1.3, label=r"$0.49\,d^2$ barrier (broken at $d=33$)")

    ax.annotate(r"$d=33$: $533/33^2 = 0.48944$", xy=(33, 533 / (33**2)), xytext=(35.5, 0.4965),
                arrowprops=dict(arrowstyle="->", color="#047857", lw=1.0), fontsize=8.5, color="#047857", fontweight="bold")
    ax.annotate(r"$d=40$: $777/40^2 = 0.48562$", xy=(40, 777 / (40**2)), xytext=(42, 0.4918),
                arrowprops=dict(arrowstyle="->", color="#0B5394", lw=1.0), fontsize=8.5, color="#0B5394", fontweight="bold")
    ax.annotate(r"$d=90$: $3916/90^2 = 0.48346$", xy=(90, 3916 / (90**2)), xytext=(66, 0.4810),
                arrowprops=dict(arrowstyle="->", color="#B45309", lw=1.0), fontsize=8.5, color="#B45309", fontweight="bold")

    ax.set_xlabel(r"Real polynomial degree $d$")
    ax.set_ylabel(r"Certified normalized bound $B_d^{\mathrm{GP}} / d^2$")
    ax.set_title(r"$2^d$-Granular Parseval Upper Bounds on Block Sensitivity Across $d = 4\text{–}90$")
    ax.set_xlim(2, 94)
    ax.set_ylim(0.478, 0.568)
    ax.grid(True, alpha=0.25)
    ax.legend(loc="upper right", frameon=True, ncol=2)

    out = FIG_DIR / "fig1_bounds_vs_degree.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    return out


def make_fig2(certs):
    c36 = next(c for c in certs if int(c["d"]) == 36)
    c40 = next(c for c in certs if int(c["d"]) == 40)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.5), constrained_layout=True)

    ds = [int(c["d"]) for c in certs]
    t0s = [int(c["t0"][0]) / int(c["t0"][1]) for c in certs]
    margins = [int(c["margin"][0]) / int(c["margin"][1]) * 1000.0 for c in certs]
    colors = ["#D97706" if c["t0"] != [1, 2] else "#1D4ED8" for c in certs]
    ax1.bar(ds, margins, color=colors, edgecolor="#1F2937", linewidth=0.7, alpha=0.88)
    for d_v, m_v, t_v in zip(ds, margins, t0s):
        if t_v != 0.5:
            lbl = f"{int(round(t_v*100))}/100" if d_v != 30 else "13/25"
            if d_v == 32:
                ax1.annotate(lbl, xy=(d_v, m_v), xytext=(d_v, m_v + 2.4),
                             arrowprops=dict(arrowstyle="->", color="#B45309", lw=0.8),
                             ha="center", va="bottom", fontsize=7.5, color="#B45309", fontweight="bold")
            elif d_v == 40:
                ax1.annotate(lbl, xy=(d_v, m_v), xytext=(d_v - 0.1, m_v + 3.4),
                             arrowprops=dict(arrowstyle="->", color="#B45309", lw=0.8),
                             ha="center", va="bottom", fontsize=7.5, color="#B45309", fontweight="bold")
            else:
                ax1.text(d_v, m_v + 0.55, lbl, ha="center", va="bottom", fontsize=7.5, color="#B45309", fontweight="bold")
    ax1.set_xlabel(r"Degree $d$")
    ax1.set_ylabel(r"Exact Lagrange–Farkas margin ($\times 10^{-3}$)")
    ax1.set_title(r"(a) Exact Rational Margins & Broken-Symmetry $t_0^* \neq \frac{1}{2}$")
    ax1.set_xticks(ds[::2])
    ax1.set_ylim(0, max(margins) * 1.24)
    ax1.grid(True, axis="y", alpha=0.25)
    ax1.legend(handles=[
        Patch(facecolor="#1D4ED8", label=r"Symmetric $t_0^* = 1/2$"),
        Patch(facecolor="#D97706", label=r"Broken-symmetry $t_0^* \neq 1/2$"),
    ], loc="upper right", frameon=True)

    s36 = [a / b for a, b in c36["sigma"]]
    s40 = [a / b for a, b in c40["sigma"]]
    js36 = np.arange(1, len(s36) + 1)
    js40 = np.arange(1, len(s40) + 1)
    ax2.step(js36, s36, where="mid", color="#0B5394", lw=1.6, label=r"$\sigma_j$ ($d=36, n=632$)")
    ax2.step(js40, np.array(s40) + 0.08, where="mid", color="#DC2626", lw=1.2, alpha=0.85, ls="--", label=r"$\sigma_j + 0.08$ ($d=40, n=778$)")
    ax2.set_xlabel(r"Walsh Fourier level $j$")
    ax2.set_ylabel(r"Dual multiplier $\sigma_j \in [-1, 1]$")
    ax2.set_title(r"(b) Period-4 Phase Alternation in Dual Vector $\sigma_j$")
    ax2.set_xlim(0.5, 40.5)
    ax2.set_ylim(-1.58, 1.32)
    ax2.axhline(0, color="#6B7280", lw=0.7)
    ax2.grid(True, alpha=0.25)
    ax2.legend(loc="lower center", ncol=2, frameon=True)

    out = FIG_DIR / "fig2_broken_symmetry_and_wave.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    return out


def make_fig3(farkas_data):
    profs = farkas_data["all_profiles"]
    killed = set(farkas_data["killed_indices"])
    c14 = [math.comb(14, j) for j in range(15)]

    def psi(t, m):
        t = abs(t)
        q, r = divmod(t, m)
        return (m - r) * q * q + r * (q + 1) * (q + 1)

    t0_vals = [p["T"][0] for p in profs]
    deficits = [32 * p["T"][0] - sum(psi(p["T"][j], c14[j]) for j in range(6)) for p in profs]
    idxs = [p["index"] for p in profs]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.5), constrained_layout=True)

    surv_x = [t0_vals[i] for i in idxs if i not in killed]
    surv_y = [deficits[i] for i in idxs if i not in killed]
    kill_x = [t0_vals[i] for i in idxs if i in killed]
    kill_y = [deficits[i] for i in idxs if i in killed]

    rng = np.random.default_rng(42)
    ax1.scatter(np.array(surv_x) + rng.uniform(-0.14, 0.14, len(surv_x)), surv_y,
                s=52, color="#2563EB", alpha=0.82, edgecolors="#1E3A8A", label="24 remaining profiles (x-jittered)")
    ax1.scatter(kill_x, kill_y, s=90, marker="X", color="#DC2626", edgecolors="#7F1D1D",
                zorder=5, label="5 Farkas-refuted profiles")
    for i in sorted(killed):
        dx = -0.75 if i == 27 else 0.35
        dy = 2.6 if i in (3, 10) else 2.0
        ax1.annotate(f"#{i}", xy=(t0_vals[i], deficits[i]), xytext=(t0_vals[i] + dx, deficits[i] + dy),
                     arrowprops=dict(arrowstyle="->", color="#B91C1C", lw=0.9),
                     fontsize=8.5, color="#B91C1C", fontweight="bold")
    ax1.set_xlim(10.4, 18.6)
    ax1.set_ylim(-1.2, 30.0)
    ax1.set_xlabel(r"Scaled bias level $T_0 = 2^5 \mathbb{E}[g]$")
    ax1.set_ylabel(r"Parseval energy slack $32\,T_0 - \sum_{j=0}^5 \psi(T_j, \binom{14}{j})$")
    ax1.set_title(r"(a) All 29 Surviving $(14, 5)$ Profiles & 5 Farkas Kills")
    ax1.grid(True, alpha=0.25)
    ax1.legend(loc="upper left", frameon=True)

    kf = sorted(farkas_data["killed_farkas"], key=lambda x: x["profile_index"])
    k_labels = [f"#{x['profile_index']}\n$T_0={x['T'][0]}$\n$m={x['num_slices']}$" for x in kf]
    u_dots = [math.log10(-x["u_dot_b"]) for x in kf]
    min_cols = [x["min_col"] for x in kf]
    bars = ax2.bar(k_labels, u_dots, color="#DC2626", alpha=0.85, edgecolor="#7F1D1D")
    for b, mc, raw in zip(bars, min_cols, kf):
        mag_m = (-raw["u_dot_b"]) / 1e6
        ax2.text(b.get_x() + b.get_width() / 2, b.get_height() + 0.14,
                 rf"col$\geq${mc}" + "\n" + rf"${mag_m:.2f}$M", ha="center", va="bottom", fontsize=7.8)
    ax2.set_ylabel(r"Farkas objective gap $\log_{10}(-u \cdot b_{\mathrm{shift}})$ ($u \cdot b_{\mathrm{shift}} < 0$)")
    ax2.set_title(r"(b) Exact-$\mathbb{Z}$ Farkas Certificates ($m$ = valid slice types)")
    ax2.set_ylim(0, max(u_dots) * 1.24)
    ax2.grid(True, axis="y", alpha=0.25)

    out = FIG_DIR / "fig3_14_5_slice_pruning.png"
    fig.savefig(out, dpi=300)
    plt.close(fig)
    return out


def main():
    certs = [json.loads(p.read_text(encoding="utf-8")) for p in sorted((ROOT / "certs").glob("C*_d*.json"))]
    asymp = json.loads((ROOT / "data" / "asymp_d25_d90.json").read_text(encoding="utf-8"))
    farkas = json.loads((ROOT / "data" / "profile_14_5_farkas.json").read_text(encoding="utf-8"))
    p1 = make_fig1(certs, asymp)
    p2 = make_fig2(certs)
    p3 = make_fig3(farkas)
    print("Generated figures:", p1.name, p2.name, p3.name)


if __name__ == "__main__":
    main()
