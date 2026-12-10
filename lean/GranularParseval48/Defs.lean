import Init

namespace GranularParseval48

/-- Fast row of binomial coefficients `[C(k, 0), C(k, 1), ..., C(k, d)]`. -/
def chooseRowLoop (k : Nat) : Nat → Nat → Int → List Int → List Int
  | 0, _, _, acc => acc.reverse
  | rem + 1, j, c, acc =>
    let nextC := (c * Int.ofNat (k - j)) / Int.ofNat (j + 1)
    chooseRowLoop k rem (j + 1) nextC (nextC :: acc)

def chooseRow (k d : Nat) : List Int :=
  chooseRowLoop k d 0 1 [1]

/-- Strictly increasing check for support node list. -/
def strictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && strictlyInc (b :: rest)

/-- Check exact integer moment identity computed directly from `(n, d, t0, sig)`
    without any precomputed moment table, plus support validity and strict Farkas margin. -/
def checkCertFromParams
    (n d : Nat) (t0Num : Int) (t0Den : Nat)
    (sigPow2 : Nat) (sigNum : List Int)
    (support : List Nat) (wScaled : List Int) (commonDen : Int) : Bool :=
  let sigDen : Int := Int.ofNat (2 ^ sigPow2)
  let sigOk := sigNum.length == d && sigNum.all (fun s => -sigDen <= s && s <= sigDen)
  let suppOk :=
    support.length == d + 1 &&
    wScaled.length == d + 1 &&
    strictlyInc support &&
    (match support with | 0 :: 1 :: _ => true | _ => false) &&
    support.all (fun k => k <= n)
  let t0Ok := t0Den > 0 && commonDen > 0
  let sRows := support.map (fun k => chooseRow k d)
  let nRow := chooseRow n d
  let dRowTable := (List.range (d + 1)).map (fun r => chooseRow r d)
  let pow2dK : Int := Int.ofNat (2 ^ (d + sigPow2))
  let t0DenInt : Int := Int.ofNat t0Den
  let scaleLhs : Int := t0DenInt * Int.ofNat (2 ^ (2 * d + sigPow2))
  let eqsOk := (List.range (d + 1)).all fun r =>
    let lhsW := (List.zip wScaled sRows).foldl (fun (acc : Int) (p : Int × List Int) => acc + p.1 * p.2[r]!) (0 : Int)
    let rC := dRowTable[r]!
    let innerSig := (List.range r).foldl (fun (acc : Int) (j0 : Nat) =>
      let j := j0 + 1
      if j <= d then
        let sgn : Int := if j % 2 == 1 then -1 else 1
        acc + sgn * sigNum[j0]! * rC[j]!
      else acc) (0 : Int)
    let numerBase : Int := (2 * t0Num - t0DenInt) * pow2dK + t0DenInt * innerSig
    let lhsMuNum : Int := numerBase * nRow[r]! * Int.ofNat (2 ^ (d - r))
    lhsW * scaleLhs == lhsMuNum * commonDen
  let negSum := (List.zip support wScaled).foldl
    (fun (acc : Int) (kw : Nat × Int) => if kw.1 >= 2 && kw.2 < 0 then acc + kw.2 else acc) (0 : Int)
  let w1 := wScaled[1]!
  let marginOk := (w1 + negSum) * (t0DenInt * t0DenInt) > commonDen * (t0Num * t0Num)
  sigOk && suppOk && t0Ok && eqsOk && marginOk

/-- Pure integer Farkas infeasibility check for (14, 5) slice-aggregation system. -/
def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def colSumMat (mat : List (List Int)) (u : List Int) (col : Nat) : Int :=
  (List.zip u mat).foldl (fun (acc : Int) (p : Int × List Int) => acc + p.1 * p.2[col]!) (0 : Int)

def checkFarkasInt
    (numVars : Nat)
    (aEq : List (List Int)) (bEq : List Int)
    (aUb : List (List Int)) (bUb : List Int)
    (uEq uUb : List Int) : Bool :=
  let dimsOk := uEq.length == aEq.length && uEq.length == bEq.length &&
                uUb.length == aUb.length && uUb.length == bUb.length &&
                aEq.all (fun row => row.length == numVars) &&
                aUb.all (fun row => row.length == numVars)
  let uUbNonneg := uUb.all (fun u => u >= 0)
  let colsOk := (List.range numVars).all fun c =>
    colSumMat aEq uEq c + colSumMat aUb uUb c >= 0
  let rhsNeg := dotInt uEq bEq + dotInt uUb bUb < 0
  dimsOk && uUbNonneg && colsOk && rhsNeg

/-- Integer energy lower bound `psi(T, M)` on a Fourier level. -/
def psiInt (t : Int) (m : Nat) : Int :=
  if m == 0 then t * t
  else
    let absT := Int.natAbs t
    let q := absT / m
    let r := absT % m
    Int.ofNat ((m - r) * q * q + r * (q + 1) * (q + 1))

end GranularParseval48
