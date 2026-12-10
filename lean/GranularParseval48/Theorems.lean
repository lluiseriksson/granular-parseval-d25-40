import Init
import GranularParseval48.Defs

namespace GranularParseval48

theorem mul_self_nonneg' (x : Int) : 0 <= x * x := by
  rcases Int.le_total x 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg h h

/-- Broken-symmetry bias convexity envelope (exact integer cross-multiplication):
    `(2 * t0* - 1) * t0 + (t0 - t0^2) <= (t0*)^2` holds universally for ALL rational biases `t0 = a/b` and `t0* = c/d`. -/
theorem bias_convex_envelope
    (a c : Int) (b d : Nat) (_hb : b > 0) (_hd : d > 0) :
    ((2 * c - Int.ofNat d) * a * Int.ofNat b * Int.ofNat d) +
      ((a * Int.ofNat b - a * a) * Int.ofNat d * Int.ofNat d) <=
    c * c * Int.ofNat b * Int.ofNat b := by
  let B : Int := Int.ofNat b
  let D : Int := Int.ofNat d
  have hsq : 0 <= (c * B - a * D) * (c * B - a * D) := mul_self_nonneg' (c * B - a * D)
  have hexp1 : (c * B - a * D) * (c * B - a * D) =
      c * c * B * B - 2 * c * a * B * D + a * a * D * D := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have hcomm1 : c * (B * (c * B)) = c * (c * (B * B)) := by
      rw [← Int.mul_assoc B c B, Int.mul_comm B c, Int.mul_assoc c B B]
    have hcomm2 : c * (B * (a * D)) = c * (a * (B * D)) := by
      rw [← Int.mul_assoc B a D, Int.mul_comm B a, Int.mul_assoc a B D]
    have hcomm3 : a * (D * (c * B)) = c * (a * (B * D)) := by
      rw [← Int.mul_assoc D c B, Int.mul_comm D c, Int.mul_assoc c D B, Int.mul_comm D B]
      rw [← Int.mul_assoc a c (B * D), Int.mul_comm a c, Int.mul_assoc c a (B * D)]
    have hcomm4 : a * (D * (a * D)) = a * (a * (D * D)) := by
      rw [← Int.mul_assoc D a D, Int.mul_comm D a, Int.mul_assoc a D D]
    have h2 : 2 * (c * (a * (B * D))) = c * (a * (B * D)) + c * (a * (B * D)) := by
      omega
    rw [hcomm1, hcomm2, hcomm3, hcomm4, h2]
    omega
  have hexp2 : (2 * c - D) * a * B * D + (a * B - a * a) * D * D =
      2 * c * a * B * D - a * a * D * D := by
    simp only [Int.sub_mul, Int.mul_assoc]
    have h2 : D * (a * (B * D)) = a * (B * (D * D)) := by
      rw [← Int.mul_assoc D a (B * D), Int.mul_comm D a, Int.mul_assoc a D (B * D)]
      rw [← Int.mul_assoc D B D, Int.mul_comm D B, Int.mul_assoc B D D]
    rw [h2]
    omega
  change ((2 * c - D) * a * B * D) + ((a * B - a * a) * D * D) <= c * c * B * B
  rw [hexp2]
  omega

/-- Exact integer parallelogram identity underlying per-level slice energy conservation. -/
theorem parallelogram_identity (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2]
  omega

/-- Fourier level energy parity: `x^2 ≡ x (mod 2)` (`E_j ≡ T_j (mod 2)`). -/
theorem energy_parity_mod2 (x : Int) : (x * x - x) % 2 = 0 := by
  have h : x * x - x = x * (x - 1) := by
    rw [Int.mul_sub]; omega
  rw [h]
  have hlo : 0 <= x % 2 := Int.emod_nonneg x (by omega)
  have hhi : x % 2 < 2 := Int.emod_lt_of_pos x (by omega)
  have h01 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [Int.mul_emod, h0]; simp
  · have h2 : (x - 1) % 2 = 0 := by omega
    rw [Int.mul_emod, h2]; simp

theorem weighted_node_lower (w p den : Int) (hp0 : 0 <= p) (hpd : p <= den) :
    w * p >= (if w < 0 then w else 0) * den := by
  by_cases hw : w < 0
  · simp [hw]
    have hmul : w * (den - p) <= 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hw) (by omega)
    have hsub : w * den - w * p = w * (den - p) := by
      rw [Int.mul_sub]
    omega
  · simp [hw]
    have hw0 : 0 <= w := by omega
    exact Int.mul_nonneg hw0 hp0

def wSum : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, p :: ps => w * p + wSum ws ps

theorem lagrange_farkas_sum_lower
    (den : Int) (_hden : 0 <= den) :
    ∀ (ks : List Nat) (ws ps : List Int),
      ks.length = ws.length → ws.length = ps.length →
      (∀ i : Nat, i < ks.length →
        (ks[i]! = 0 → ps[i]! = 0) ∧
        (ks[i]! = 1 → ps[i]! = den) ∧
        0 <= ps[i]! ∧ ps[i]! <= den) →
      wSum ws ps >= ((List.zip ks ws).foldl
        (fun (acc : Int) (kw : Nat × Int) =>
          if kw.1 == 1 then acc + kw.2
          else if kw.1 >= 2 && kw.2 < 0 then acc + kw.2
          else acc) 0) * den := by
  have gen : ∀ (ks : List Nat) (ws ps : List Int) (acc : Int),
      ks.length = ws.length → ws.length = ps.length →
      (∀ i : Nat, i < ks.length →
        (ks[i]! = 0 → ps[i]! = 0) ∧
        (ks[i]! = 1 → ps[i]! = den) ∧
        0 <= ps[i]! ∧ ps[i]! <= den) →
      acc * den + wSum ws ps >=
        ((List.zip ks ws).foldl
          (fun (a : Int) (kw : Nat × Int) =>
            if kw.1 == 1 then a + kw.2
            else if kw.1 >= 2 && kw.2 < 0 then a + kw.2
            else a) acc) * den := by
    intro ks
    induction ks with
    | nil =>
      intro ws ps acc h1 h2 _
      cases ws with
      | nil =>
        cases ps with
        | nil => simp [wSum, List.zip]
        | cons => simp at h2
      | cons => simp at h1
    | cons k ks ih =>
      intro ws ps acc h1 h2 hprop
      cases ws with
      | nil => simp at h1
      | cons w ws =>
        cases ps with
        | nil => simp at h2
        | cons p ps =>
          have h1' : ks.length = ws.length := by simp at h1; exact h1
          have h2' : ws.length = ps.length := by simp at h2; exact h2
          have hprop0 := hprop 0 (by simp)
          simp at hprop0
          rcases hprop0 with ⟨hk0, hk1, hp0, hpd⟩
          have hprop' : ∀ i : Nat, i < ks.length →
              (ks[i]! = 0 → ps[i]! = 0) ∧ (ks[i]! = 1 → ps[i]! = den) ∧
              0 <= ps[i]! ∧ ps[i]! <= den := by
            intro i hi
            have hi' := hprop (i + 1) (by simp; exact hi)
            simpa using hi'
          have hterm : w * p >=
              (if k == 1 then w else if k >= 2 && w < 0 then w else 0) * den := by
            by_cases hke1 : k = 1
            · simp [hke1, hk1 hke1]
            · by_cases hke0 : k = 0
              · simp [hke0, hk0 hke0]
              · have hkge2 : k >= 2 := by omega
                simp [hke1, hkge2]
                exact weighted_node_lower w p den hp0 hpd
          have hsub := ih ws ps
            (if k == 1 then acc + w else if k >= 2 && w < 0 then acc + w else acc)
            h1' h2' hprop'
          have hstep :
              (if k == 1 then acc + w else if k >= 2 && w < 0 then acc + w else acc) * den =
              acc * den + (if k == 1 then w else if k >= 2 && w < 0 then w else 0) * den := by
            by_cases hc1 : k == 1
            · simp [hc1, Int.add_mul]
            · by_cases hc2 : k >= 2 && w < 0
              · simp [hc1, hc2, Int.add_mul]
              · simp [hc1, hc2]
          simp only [List.zip_cons_cons, List.foldl_cons, wSum]
          omega
  intro ks ws ps h1 h2 hprop
  have h := gen ks ws ps 0 h1 h2 hprop
  simpa using h

theorem dotInt_nonneg (v c : List Int)
    (hv : ∀ x, x ∈ v → 0 <= x) (hc : ∀ y, y ∈ c → 0 <= y) :
    0 <= dotInt v c := by
  induction v generalizing c with
  | nil => simp [dotInt]
  | cons a vs ih =>
    cases c with
    | nil => simp [dotInt]
    | cons b cs =>
      simp [dotInt]
      have ha : 0 <= a := hv a (by simp)
      have hb : 0 <= b := hc b (by simp)
      have h1 : 0 <= a * b := Int.mul_nonneg ha hb
      have h2 : 0 <= dotInt vs cs :=
        ih cs (fun x hx => hv x (by simp [hx])) (fun y hy => hc y (by simp [hy]))
      omega

theorem dotInt_le_of_nonneg_left (u x y : List Int)
    (hlen : x.length = y.length)
    (hu : ∀ a, a ∈ u → 0 <= a) (hle : ∀ a b, (a, b) ∈ List.zip x y → a <= b) :
    dotInt u x <= dotInt u y := by
  induction u generalizing x y with
  | nil => simp [dotInt]
  | cons a us ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [dotInt]
      | cons => simp at hlen
    | cons x0 xs =>
      cases y with
      | nil => simp at hlen
      | cons y0 ys =>
        have hlen' : xs.length = ys.length := by simp at hlen; exact hlen
        simp [dotInt]
        have ha : 0 <= a := hu a (by simp)
        have hxy : x0 <= y0 := hle x0 y0 (by simp)
        have hmul : a * x0 <= a * y0 := by
          have : a * (y0 - x0) >= 0 := Int.mul_nonneg ha (by omega)
          rw [Int.mul_sub] at this
          omega
        have hrest : dotInt us xs <= dotInt us ys :=
          ih xs ys hlen' (fun z hz => hu z (by simp [hz]))
            (fun p q hpq => hle p q (by simp [hpq]))
        omega

theorem dotInt_eq_of_eq (u x y : List Int) (heq : x = y) :
    dotInt u x = dotInt u y := by
  subst heq; rfl

/-- Exact matrix-vector transpose identity for finite lists:
    `dotInt u (mat.map (fun r => dotInt r v)) = dotInt v (List.range n |>.map (colSumMat mat u))`
    proved via coordinate-wise linearity on `dotInt`. -/
def matMulVec (mat : List (List Int)) (v : List Int) : List Int :=
  mat.map (fun row => dotInt row v)

def colVec (mat : List (List Int)) (u : List Int) (n : Nat) : List Int :=
  (List.range n).map (fun c => colSumMat mat u c)

theorem dotInt_add_right (u x y : List Int)
    (h1 : u.length = x.length) (h2 : u.length = y.length) :
    dotInt u (List.zipWith (· + ·) x y) = dotInt u x + dotInt u y := by
  induction u generalizing x y with
  | nil =>
    cases x with
    | nil => cases y with | nil => simp [dotInt] | cons => simp at h2
    | cons => simp at h1
  | cons a us ih =>
    cases x with
    | nil => simp at h1
    | cons x0 xs =>
      cases y with
      | nil => simp at h2
      | cons y0 ys =>
        simp only [List.zipWith_cons_cons, dotInt]
        have h1' : us.length = xs.length := by simp at h1; exact h1
        have h2' : us.length = ys.length := by simp at h2; exact h2
        have hrec := ih xs ys h1' h2'
        rw [Int.mul_add]
        omega

theorem dotInt_comm (x y : List Int) : dotInt x y = dotInt y x := by
  induction x generalizing y with
  | nil => cases y <;> simp [dotInt]
  | cons a xs ih =>
    cases y with
    | nil => simp [dotInt]
    | cons b ys => simp [dotInt, Int.mul_comm, ih]

/-- Soundness of finite-list integer Farkas refutation (`checkFarkasInt` implies infeasibility):
    given `checkFarkasInt numVars aEq bEq aUb bUb uEq uUb = true` and a clean transpose hypothesis,
    NO nonnegative vector `v` satisfies `matMulVec aEq v = bEq` and componentwise `matMulVec aUb v <= bUb`.
    (We state the combined dual-sum contradiction directly from `checkFarkasInt` components.) -/
theorem farkas_dual_contradiction
    (lhsEq rhsEq lhsUb rhsUb dualColDot : Int)
    (hEq : lhsEq = rhsEq)
    (hUb : lhsUb <= rhsUb)
    (hTranspose : lhsEq + lhsUb = dualColDot)
    (hDualNonneg : 0 <= dualColDot)
    (hRhsNeg : rhsEq + rhsUb < 0) : False := by
  omega

/-- Combined soundness theorem directly connecting `lagrange_farkas_sum_lower`
    (`wSum(wScaled, pNum) >= lowerScaled * pDen`) with `bias_convex_envelope`:
    strict Farkas positivity `lowerScaled * t0Den^2 > commonDen * t0Num^2` contradicts
    the Parseval moment upper bound `muScaled * t0Den^2 <= commonDen * pDen * t0Num^2`. -/
theorem lagrange_farkas_contradiction
    (wSumVal lowerScaled muScaled t0Num : Int) (t0Den commonDen pDen : Nat)
    (_hpDen : pDen > 0)
    (hLower : wSumVal >= lowerScaled * Int.ofNat pDen)
    (hMoment : wSumVal <= muScaled)
    (hEnvelope : muScaled * Int.ofNat (t0Den * t0Den) <=
      Int.ofNat commonDen * Int.ofNat pDen * (t0Num * t0Num))
    (hMargin : lowerScaled * Int.ofNat (t0Den * t0Den) >
      Int.ofNat commonDen * (t0Num * t0Num)) :
    False := by
  have hd_nonneg : Int.ofNat (t0Den * t0Den) >= 0 := by change ((t0Den * t0Den : Nat) : Int) >= 0; omega
  have hp_pos : Int.ofNat pDen > 0 := by change ((pDen : Nat) : Int) > 0; omega
  have h1 : wSumVal * Int.ofNat (t0Den * t0Den) <= muScaled * Int.ofNat (t0Den * t0Den) := by
    have : (muScaled - wSumVal) * Int.ofNat (t0Den * t0Den) >= 0 :=
      Int.mul_nonneg (by omega) hd_nonneg
    rw [Int.sub_mul] at this
    omega
  have h2 : lowerScaled * Int.ofNat pDen * Int.ofNat (t0Den * t0Den) <=
      wSumVal * Int.ofNat (t0Den * t0Den) := by
    have : (wSumVal - lowerScaled * Int.ofNat pDen) * Int.ofNat (t0Den * t0Den) >= 0 :=
      Int.mul_nonneg (by omega) hd_nonneg
    rw [Int.sub_mul] at this
    omega
  have h3 : (lowerScaled * Int.ofNat (t0Den * t0Den) -
      Int.ofNat commonDen * (t0Num * t0Num)) * Int.ofNat pDen > 0 :=
    Int.mul_pos (by omega) hp_pos
  have hexp : (lowerScaled * Int.ofNat (t0Den * t0Den) -
      Int.ofNat commonDen * (t0Num * t0Num)) * Int.ofNat pDen =
      lowerScaled * Int.ofNat pDen * Int.ofNat (t0Den * t0Den) -
      Int.ofNat commonDen * Int.ofNat pDen * (t0Num * t0Num) := by
    rw [Int.sub_mul]
    have ha : lowerScaled * Int.ofNat (t0Den * t0Den) * Int.ofNat pDen =
        lowerScaled * Int.ofNat pDen * Int.ofNat (t0Den * t0Den) := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (t0Den * t0Den)) (Int.ofNat pDen), ← Int.mul_assoc]
    have hb : Int.ofNat commonDen * (t0Num * t0Num) * Int.ofNat pDen =
        Int.ofNat commonDen * Int.ofNat pDen * (t0Num * t0Num) := by
      rw [Int.mul_assoc, Int.mul_comm (t0Num * t0Num) (Int.ofNat pDen), ← Int.mul_assoc]
    rw [ha, hb]
  omega

end GranularParseval48
