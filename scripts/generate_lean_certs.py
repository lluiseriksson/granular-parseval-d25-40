import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_PKG = ROOT / 'lean' / 'GranularParseval48'
LEAN_PKG.mkdir(parents=True, exist_ok=True)

certs = []
for p in sorted((ROOT / 'certs').glob('C*_d*.json')):
    certs.append(json.loads(p.read_text()))

def emit_cert_file(sub_certs, mod_name: str, extra_rec: bool = False):
    lines = [
        "import Init",
        "import GranularParseval48.Defs",
        "",
        "namespace GranularParseval48",
        ""
    ]
    if extra_rec:
        lines.insert(3, "set_option maxRecDepth 4096")
    thms = []
    for c in sub_certs:
        d = c['d']
        n = c['n']
        t0n, t0d = c['t0']
        K = c['sigma_den_pow2']
        sig_nums = [s[0] * ((1 << K) // s[1]) for s in c['sigma']]
        supp = c['support']
        w_sc = c['weights_scaled']
        d_com = c['common_den']
        nm = f"cert_d{d}"
        thms.append(nm)
        lines.append(f"def {nm}_sig : List Int := [{', '.join(str(x) for x in sig_nums)}]")
        lines.append(f"def {nm}_supp : List Nat := [{', '.join(str(x) for x in supp)}]")
        lines.append(f"def {nm}_w : List Int := [{', '.join(w_sc)}]")
        lines.append(f"theorem {nm}_ok :")
        lines.append(f"    checkCertFromParams {n} {d} ({t0n}) {t0d} {K} {nm}_sig {nm}_supp {nm}_w ({d_com}) = true := by")
        lines.append("  decide")
        lines.append("")
    lines.append("end GranularParseval48")
    (LEAN_PKG / f"{mod_name}.lean").write_text("\n".join(lines) + "\n")
    return thms

thms1 = emit_cert_file(certs[:8], "CertsD25to32", extra_rec=False)
thms2 = emit_cert_file(certs[8:], "CertsD33to40", extra_rec=True)

farkas = json.loads((ROOT / 'data' / 'profile_14_5_farkas.json').read_text())
f_lines = [
    "import Init",
    "import GranularParseval48.Defs",
    "",
    "namespace GranularParseval48",
    ""
]
f_thms = []
for item in farkas['killed_farkas']:
    idx = item['profile_index']
    nv = item['num_slices'] + 5
    nm = f"farkas_p{idx}"
    f_thms.append(nm)
    def fmt_mat(m):
        return "[" + ", ".join("[" + ", ".join(str(x) for x in row) + "]" for row in m) + "]"
    def fmt_vec(v):
        return "[" + ", ".join(str(x) for x in v) + "]"
    f_lines.append(f"def {nm}_aeq : List (List Int) := {fmt_mat(item['A_eq'])}")
    f_lines.append(f"def {nm}_beq : List Int := {fmt_vec(item['b_eq_shifted'])}")
    f_lines.append(f"def {nm}_aub : List (List Int) := {fmt_mat(item['A_ub'])}")
    f_lines.append(f"def {nm}_bub : List Int := {fmt_vec(item['b_ub_shifted'])}")
    f_lines.append(f"def {nm}_ueq : List Int := {fmt_vec(item['u_eq'])}")
    f_lines.append(f"def {nm}_uub : List Int := {fmt_vec(item['u_ub'])}")
    f_lines.append(f"theorem {nm}_ok :")
    f_lines.append(f"    checkFarkasInt {nv} {nm}_aeq {nm}_beq {nm}_aub {nm}_bub {nm}_ueq {nm}_uub = true := by")
    f_lines.append("  decide")
    f_lines.append("")
f_lines.append("end GranularParseval48")
(LEAN_PKG / "SliceFarkas14_5.lean").write_text("\n".join(f_lines) + "\n")

root_lean = "\n".join([
    "import GranularParseval48.Defs",
    "import GranularParseval48.Theorems",
    "import GranularParseval48.CertsD25to32",
    "import GranularParseval48.CertsD33to40",
    "import GranularParseval48.SliceFarkas14_5",
    ""
])
(ROOT / 'lean' / 'GranularParseval48.lean').write_text(root_lean)

audit_lines = [
    "import GranularParseval48",
    "",
    "#print axioms GranularParseval48.bias_convex_envelope",
    "#print axioms GranularParseval48.parallelogram_identity",
    "#print axioms GranularParseval48.energy_parity_mod2",
    "#print axioms GranularParseval48.lagrange_farkas_sum_lower",
    "#print axioms GranularParseval48.dotInt_nonneg",
    "#print axioms GranularParseval48.dotInt_le_of_nonneg_left",
    "#print axioms GranularParseval48.dotInt_add_right",
    "#print axioms GranularParseval48.dotInt_comm",
    "#print axioms GranularParseval48.dotInt_matMulVec",
    "#print axioms GranularParseval48.checkFarkasInt_sound",
    "#print axioms GranularParseval48.lagrange_farkas_contradiction",
]
for nm in thms1 + thms2 + f_thms:
    audit_lines.append(f"#print axioms GranularParseval48.{nm}_ok")
(ROOT / 'lean' / 'AuditAxioms.lean').write_text("\n".join(audit_lines) + "\n")
print(f"Generated Lean sources: {len(thms1)+len(thms2)} cert theorems + {len(f_thms)} Farkas theorems + AuditAxioms.lean")
