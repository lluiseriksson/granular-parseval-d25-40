# 2^d-Granular Parseval Extensions (d = 25–40), Broken-Symmetry Bias Relaxation, Period-4 Asymptotics, and Exact Per-Level (14, 5) Slice Pruning

Formalized and certified companion repository resolving Open Problems 8.1 and 8.2 of `ARR-2026-783NR17VBE9XSVWM` and Open Problem B of `ARR-2026-29QE0DRE749P89CT`.

## Key Contributions

1. **Exact-$\mathbb{Q}$ $(d+1)$-Node Lagrange–Farkas Certificates (`d = 25..40`, `certs/C01_d25.json`–`certs/C16_d40.json`):**
   - Extends unconditional $2^d$-Granular Parseval degree bounds on block sensitivity $B_d^{\mathrm{GP}} \ge \max_{\deg(f) \le d} \mathrm{bs}(f)$ across all 16 consecutive degrees $d = 25, \dots, 40$.
   - Breaks the $0.49\,d^2$ barrier starting at $d = 33$ ($B_{33}^{\mathrm{GP}} \le 533 \approx 0.48944\,d^2$) and reaches $B_{40}^{\mathrm{GP}} \le 777 \approx 0.48562\,d^2$.
   - High-degree Chebyshev-basis asymptotics pushed to $d = 90$ ($B_{90}^{\mathrm{GP}} \le 3916 \approx 0.48346\,d^2$) governed by Period-4 quadrature alternation on $\sigma_j$.
2. **Broken-Symmetry Bias Relaxation ($t_0^* \neq 1/2$):**
   - Proves the quadratic bias convexity envelope $(2t_0^* - 1)t_0 + (t_0 - t_0^2) \le (t_0^*)^2$ in `Init`-only Lean 4.36.0 (`GranularParseval48.bias_convex_envelope`).
   - Explains why $t_0^* = 1/2$ fails at $(d=30, n=442)$ and $(d=40, n=778)$, whereas rational shifts $t_0^* = 13/25$ and $t_0^* = 51/100$ yield strictly positive exact margins.
3. **Exact Integer Per-Level `(14, 5)` Slice Pruning:**
   - Couples exact integer level energies $E_1,\dots,E_5$ ($E_j \equiv T_j \pmod 2$), $2^4$-Granular Parseval bounds on $D_i = g_1^{(i)} - g_0^{(i)}$, and per-level Fourier parallelograms.
   - Eliminates 5 of the 29 surviving `(14, 5)` Newton profiles (`#3, #4, #10, #12, #27`) via pure integer Farkas infeasibility vectors (`data/profile_14_5_farkas.json`), leaving 24 candidates.

## Verification

- **Lean 4.36.0 (`lean/`):** `Init`-only (`-DwarningAsError=true`, `0 sorryAx`, `0 ofReduceBool`, `0 Mathlib`; standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) formally proving algebraic identities, finite-list soundness theorems (`lagrange_farkas_contradiction`, `farkas_dual_contradiction`), and kernel-checked (`by decide`) moment/margin certificates `cert_d25_ok`..`cert_d40_ok` and integer Farkas checks `farkas_p3_ok`..`farkas_p27_ok` (while the Boolean-to-moment reduction and coordinate-slice derivation are established in the paper and prior `ARR-2026-783NR17VBE9XSVWM`).
- **Zero-float Python (`scripts/verify_granular_parseval.py`, `tests/test_granular_parseval.py`):** AST-audited for zero float literals, zero `float()`, and zero `/` operators, verifying all `16/16` SHA-256 certificates, all 29 `(14, 5)` enumerations, full bit-for-bit `(14, 5)` slice matrix reconstruction + 5 Farkas duals, and high-degree monotonicity.
- **Offline Solver (`scripts/solve_mpmath_lp.py`):** Reproduces the 200-digit `mpmath` + HiGHS baseline `t0*=1/2` vs. shifted-`t0*` comparison (`data/t0_comparison.json`).
