import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Primality
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026, original Hex ECPP rights holder.
Original author: Kim Morrison. The full upstream credit appears in the PR.
Licensed under Apache License 2.0, included as LICENSE in this repository.
Changes: projective arithmetic with coprimality guards, an elementary point
bound, embedded PARI certificate data, and consolidation into one module.
https://github.com/leanprover/hex-ecpp/tree/c3127662195cab3c24c729c4bd5f0e8324835c79
https://github.com/leanprover/hex-ecpp-theory/tree/2911ff9bb39ce993181c03d4c035279744d700bf
-/

namespace Rfc11CutpointCertificate

inductive Point where
  | infinity
  | projective (x y z : ℕ)
deriving Repr, BEq, DecidableEq

def Point.affine (x y : ℕ) : Point := .projective x y 1

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

def onCurve (n a b x y : Nat) : Bool :=
  (y*y) % n == (x*x*x+a*x+b) % n

/-- Homogenize the usual affine formulas with slope v/d. -/
def projectiveSum (n x y z u w v d : ℕ) : Point :=
  let B := (d*d*z*w) % n
  let A := modSub n (v*v*z*w) (d*d*(x*w+u*z))
  .projective ((A*z*d)%n)
    (modSub n (v*modSub n (x*B) (A*z)) (y*B*d))
    ((d*z*B)%n)

def add? (n a : Nat) (P Q : Point) : Option Point :=
  match P, Q with
  | .infinity, Q => some Q
  | P, .infinity => some P
  | .projective x y z, .projective u v w =>
    let dx := modSub n (u*z) (x*w)
    if dx = 0 then
      if (y*w+v*z)%n = 0 then some .infinity
      else if modSub n (v*z) (y*w) = 0 then
        let d := (2*y*z)%n
        if d.gcd n = 1 then
          some (projectiveSum n x y z x z ((3*x*x+a*z*z)%n) d)
        else none
      else none
    else
      if dx.gcd n = 1 then
        some (projectiveSum n x y z u w (modSub n (v*z) (y*w)) dx)
      else none

/-- Read the scalar bits from high to low, doubling the accumulated point
and adding the fixed point for each set bit. -/
def replayBits (n a q : Nat) (Q : Point) : (bits : Nat) → Point → Option Point
  | 0, R => some R
  | bits + 1, R => do
      let D ← add? n a R R
      let S ← if q.testBit bits then add? n a D Q else some D
      replayBits n a q Q bits S

def replay (n a q : Nat) (Q : Point) : Option Point :=
  replayBits n a q Q (q.log2 + 1) .infinity

def replayDone (n a q : Nat) (Q : Point) : Bool :=
  match replay n a q Q with
  | some .infinity => true
  | _ => false

theorem replayDone_eq_true_iff {n a q : Nat} {Q : Point} :
    replayDone n a q Q = true ↔ replay n a q Q = some .infinity := by
  unfold replayDone
  cases h : replay n a q Q with
  | none => simp
  | some P => cases P <;> simp
/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  have : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

theorem ne_zero_of_gcd_one {n p d : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (hg : d.gcd n = 1) : (d : ZMod p) ≠ 0 := by
  intro hd
  have hdp := (ZMod.natCast_eq_zero_iff d p).mp hd
  have h := Nat.dvd_gcd hdp hp
  rw [hg] at h
  exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp h)

-- Reduce homogeneous coordinates only over the prime divisor.
def Point.Rep (p a b : ℕ) [Fact p.Prime] (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .projective x y z =>
      (z : ZMod p) ≠ 0 ∧
        ∃ h : (shortCurve p a b).toAffine.Nonsingular (x / (z : ZMod p)) (y / (z : ZMod p)),
          P = .some _ _ h

theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    letI : Fact p.Prime := ⟨prime⟩
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  have : Fact p.Prime := ⟨prime⟩
  have : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  refine ⟨.some _ _ hnon, ?_, WeierstrassCurve.Affine.Point.some_ne_zero hnon⟩
  simp only [Point.affine, Point.Rep, Nat.cast_one, div_one]
  exact ⟨one_ne_zero, hnon, trivial⟩

theorem sum_coordinates {p n x y z u w v d : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n)
    (hz : (z : ZMod p) ≠ 0) (hw : (w : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0) :
    ∃ X Y Z : ℕ, projectiveSum n x y z u w v d = .projective X Y Z ∧
      (Z : ZMod p) ≠ 0 ∧
      (X : ZMod p)/Z = ((v : ZMod p)/d)^2 - (x : ZMod p)/z - (u : ZMod p)/w ∧
      (Y : ZMod p)/Z = ((v : ZMod p)/d)*((x : ZMod p)/z-(X : ZMod p)/Z) - (y : ZMod p)/z := by
  simp only [projectiveSum]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
  · simp only [cast_mod hp, Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero hd hz) (mul_ne_zero (mul_ne_zero (mul_ne_zero hd hd) hz) hw)
  · simp only [cast_mod hp, cast_modSub hp hn, Nat.cast_mul, Nat.cast_add]
    field_simp
    ring
  · simp only [cast_mod hp, cast_modSub hp hn, Nat.cast_mul, Nat.cast_add]
    field_simp

theorem projective_sum_rep {p n a b x y z u t w v d : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n)
    (hz : (z : ZMod p) ≠ 0) (hw : (w : ZMod p) ≠ 0)
    (hd : (d : ZMod p) ≠ 0)
    (hP : (shortCurve p a b).toAffine.Nonsingular (x/(z : ZMod p)) (y/(z : ZMod p)))
    (hQ : (shortCurve p a b).toAffine.Nonsingular (u/(w : ZMod p)) (t/(w : ZMod p)))
    (hxy : ¬((x : ZMod p)/z = u/w ∧ (y : ZMod p)/z =
      (shortCurve p a b).toAffine.negY (u/w) (t/w)))
    (hs : (shortCurve p a b).toAffine.slope (x/z) (u/w) (y/z) (t/w) = (v : ZMod p)/d) :
    (projectiveSum n x y z u w v d).Rep p a b (.some _ _ hP + .some _ _ hQ) := by
  obtain ⟨X,Y,Z,he,hZ,hX,hY⟩ := sum_coordinates hp hn hz hw hd
    (x:=x) (y:=y) (u:=u) (v:=v)
  rw [he]
  have hX' : (X : ZMod p)/Z =
      (shortCurve p a b).toAffine.addX (x/z) (u/w)
        ((shortCurve p a b).toAffine.slope (x/z) (u/w) (y/z) (t/w)) := by
    rw [hs]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, add_zero, sub_zero] using hX
  have hY' : (Y : ZMod p)/Z =
      (shortCurve p a b).toAffine.addY (x/z) (u/w) (y/z)
        ((shortCurve p a b).toAffine.slope (x/z) (u/w) (y/z) (t/w)) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
    rw [← hX', hs]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
    linear_combination hY
  have hh : (shortCurve p a b).toAffine.Nonsingular (X/(Z : ZMod p)) (Y/(Z : ZMod p)) := by
    rw [hX', hY']
    exact (shortCurve p a b).toAffine.nonsingular_add hP hQ hxy
  refine ⟨hZ, hh, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hX', ← hY']

theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q = some R) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | projective x y z =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | projective u t w =>
      obtain ⟨hz, h₁, rfl⟩ := hP
      obtain ⟨hw, h₂, rfl⟩ := hQ
      let dx := modSub n (u*z) (x*w)
      let dy := modSub n (t*z) (y*w)
      let d := (2*y*z)%n
      let vv := (3*x*x+a*z*z)%n
      change (if dx = 0 then
        if (y*w+t*z)%n = 0 then some .infinity
        else if dy = 0 then
          if d.gcd n = 1 then some (projectiveSum n x y z x z vv d) else none
        else none
        else if dx.gcd n = 1 then some (projectiveSum n x y z u w dy dx)
        else none) = some R at h
      have hxcast : (dx : ZMod p) = (u : ZMod p)*z - (x : ZMod p)*w :=
        by simp [dx, cast_modSub hp hn]
      have hycast : (dy : ZMod p) = (t : ZMod p)*z - (y : ZMod p)*w :=
        by simp [dy, cast_modSub hp hn]
      by_cases hdx : dx = 0
      · have hx : (x : ZMod p)/z = (u : ZMod p)/w := by
          rw [div_eq_div_iff hz hw]
          rw [hdx, Nat.cast_zero] at hxcast
          exact sub_eq_zero.mp hxcast.symm |>.symm
        by_cases hnY : (y*w+t*z)%n = 0
        · have hcast := congrArg (fun i : ℕ => (i : ZMod p)) hnY
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hcast
          have hy : (y : ZMod p)/z = (shortCurve p a b).toAffine.negY (u/w) (t/w) := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
            rw [← neg_div, div_eq_div_iff hz hw]
            linear_combination hcast
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq (h₁:=h₁) (h₂:=h₂) hx hy
          simp only [ite_eq_left hdx, ite_eq_left hnY, Option.some.injEq] at h
          subst R
          exact hgroup
        · by_cases hdy : dy = 0
          · by_cases hg : d.gcd n = 1
            · have hd := ne_zero_of_gcd_one hp hg
              have hd' : (2 : ZMod p)*y*z ≠ 0 := by
                simpa [d, cast_mod hp] using hd
              have hy : (y : ZMod p)/z = (t : ZMod p)/w := by
                rw [div_eq_div_iff hz hw]
                rw [hdy, Nat.cast_zero] at hycast
                exact sub_eq_zero.mp hycast.symm |>.symm
              have hsame : (WeierstrassCurve.Affine.Point.some _ _ h₁ :
                  (shortCurve p a b).toAffine.Point) = .some _ _ h₂ := by
                simp only [hx, hy]
              have hyne : (y : ZMod p)/z ≠ (shortCurve p a b).toAffine.negY (x/z) (y/z) := by
                simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
                intro he
                rw [← neg_div, div_eq_div_iff hz hz] at he
                apply hd'
                linear_combination he
              have hs : (shortCurve p a b).toAffine.slope (x/z) (x/z) (y/z) (y/z) =
                  (vv : ZMod p)/d := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne]
                simp only [vv, d, cast_mod hp, Nat.cast_add, Nat.cast_mul,
                  WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero]
                field_simp [hd']
                ring
              simp only [ite_eq_left hdx, ite_eq_right hnY, ite_eq_left hdy, ite_eq_left hg, Option.some.injEq] at h
              subst R
              rw [← hsame]
              exact projective_sum_rep hp hn hz hz hd h₁ h₁ (fun hh => hyne hh.2) hs
            · simp only [ite_eq_left hdx, ite_eq_right hnY, ite_eq_left hdy, ite_eq_right hg, reduceCtorEq] at h
          · simp only [ite_eq_left hdx, ite_eq_right hnY, ite_eq_right hdy, reduceCtorEq] at h
      · by_cases hg : dx.gcd n = 1
        · have hd := ne_zero_of_gcd_one hp hg
          have hxne : (x : ZMod p)/z ≠ (u : ZMod p)/w := by
            intro he
            rw [div_eq_div_iff hz hw] at he
            apply hd
            rw [hxcast, he, sub_self]
          have hs : (shortCurve p a b).toAffine.slope (x/z) (u/w) (y/z) (t/w) =
              (dy : ZMod p)/dx := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hxne, hycast, hxcast]
            have hd' : (u : ZMod p)*z - (x : ZMod p)*w ≠ 0 := hxcast ▸ hd
            have hdiff (s t : ZMod p) :
                s/(z : ZMod p)-t/(w : ZMod p) =
                  (s*w-t*z)/((z : ZMod p)*w) := by
              field_simp
            rw [hdiff, hdiff,
              show (y : ZMod p)*w-t*z = -((t : ZMod p)*z-y*w) by ring,
              show (x : ZMod p)*w-u*z = -((u : ZMod p)*z-x*w) by ring]
            simp only [neg_div, div_neg, neg_neg]
            field_simp [hd']
          simp only [ite_eq_right hdx, ite_eq_left hg, Option.some.injEq] at h
          subst R
          exact projective_sum_rep hp hn hz hw hd h₁ h₂ (fun hh => hxne hh.1) hs
        · simp only [ite_eq_right hdx, ite_eq_right hg, reduceCtorEq] at h
/-- The structurally recursive raw replay computes the canonical binary
initial bits of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a q Q k R = some S →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, U, hR, h => by
      simp only [replayBits, Option.some.injEq] at h
      subst S
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, U, hR, h => by
      cases hD : add? n a R R with
      | none => simp [replayBits, hD] at h
      | some D =>
        have hDrep := add_rep hp hn hR hR hD
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a q Q k D = some S := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : add? n a D Q with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some T =>
            have hrec : replayBits n a q Q k T = some S := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ hT
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V)
    (h : replay n a q Q = some .infinity) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  have ht : q < 2 ^ (q.log2 + 1) := by
    by_cases hq : q = 0
    · subst q
      decide
    · exact (Nat.log2_lt hq).mp (Nat.lt_succ_self _)
  simpa [Nat.mod_eq_of_lt ht] using hrep


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  have : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- An affine point is determined by its abscissa and which of its two
opposite ordinates has the smaller canonical representative. -/
private def pointCode {p a b : ℕ} (P : (shortCurve p a b).toAffine.Point) :
    Option (ZMod p × Bool) :=
  match P with
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_injective {p a b : ℕ} [Fact p.Prime] :
    Function.Injective (pointCode (p := p) (a := a) (b := b)) := by
  intro P Q he
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => simp [pointCode] at he
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [pointCode] at he
    | some x₂ y₂ h₂ =>
      simp only [pointCode, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hy : y₁ = y₂ := by
        rcases (shortCurve p a b).toAffine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with h | h
        · exact h
        · have hyneg : y₁ = -y₂ := by
            simpa [WeierstrassCurve.Affine.negY, shortCurve] using h
          rw [hyneg, neg_neg] at he
          rw [hyneg]
          have hle₁ : (-y₂).val ≤ y₂.val := by
            by_contra hh
            have hh' : y₂.val ≤ (-y₂).val := by omega
            simp [hh, hh'] at he
          have hle₂ : y₂.val ≤ (-y₂).val := by
            by_contra hh
            simp [hle₁, hh] at he
          exact ZMod.val_injective p (Nat.le_antisymm hle₁ hle₂)
      subst y₂
      rfl

/-- A checked point of order q would give at least q points over every
prime divisor p. Each x permits at most two y, so q ≤ 2p+1. -/
theorem prime_of_row {n a b x y discInv q : ℕ} (hq : q.Prime)
    (hn : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hcurve : onCurve n a b x y = true)
    (hdisc : (4 * a * a * a + 27 * b * b) * discInv % n = 1)
    (hsize : 4 * n < (q - 1) ^ 2)
    (hstep : replay n a q (.affine x y) = some .infinity) :
    n.Prime := by
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hpDiv : p ∣ n := Nat.minFac_dvd n
  have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hpDiv hmod
  have : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic hpPrime hp3 hpDiv hdisc
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hpPrime hp3 hpDiv hdisc hcurve
  have hzero : q • P = 0 := replay_zero hpDiv (by omega) _ P hP hstep
  have : Fintype (shortCurve p a b).toAffine.Point :=
    Fintype.ofInjective pointCode pointCode_injective
  have hcard := Fintype.card_le_of_injective
    (pointCode (p := p) (a := a) (b := b)) pointCode_injective
  have horder := prime_order_le_card hq hP0 hzero
  have hqle : q ≤ 2 * p + 1 := by
    apply horder.trans
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm] using hcard
  have hs : q - 1 ≤ 2 * p := by omega
  have hsq : (q - 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left hs 2
  nlinarith only [hsize, hsq, hpSq]

private theorem prime_of_check {n a b x y d q : ℕ} (hq : q.Prime)
    (h : (decide (3 < n) && (n % 6 == 1 || n % 6 == 5) &&
      onCurve n a b x y && ((4 * a * a * a + 27 * b * b) * d % n == 1) &&
      decide (4 * n < (q - 1) ^ 2)) = true)
    (hstep : replayDone n a q (.affine x y) = true) :
    n.Prime := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  exact prime_of_row hq h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
    (replayDone_eq_true_iff.mp hstep)



set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem minimumPbase : Nat.Prime 1634856705070897999 := by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 272476117511816333] },
.lucas { root := 2, primeFactors := [2, 1030021, 66133631623] },
.lucas { root := 2, primeFactors := [2, 3, 5, 17167] },
.lucas { root := 3, primeFactors := [2, 3, 2861] },
.lucas { root := 2, primeFactors := [2, 5, 11, 13] },
.lucas { root := 3, primeFactors := [2, 3, 11022271937] },
.lucas { root := 3, primeFactors := [2, 13, 1019071] },
.lucas { root := 3, primeFactors := [2, 3, 5, 13, 67] }])
private theorem minimumP25 : Nat.Prime 432406519637610288125899 := by
  exact prime_of_check (a := 0) (b := 1) (x := 25722614905138272551693) (y := 272430603423009584432313) (d := 416391463354735833010125) minimumPbase (by native_decide) (by native_decide)
private theorem minimumP24 : Nat.Prime 1292463087196777363575747271 := by
  exact prime_of_check (a := 0) (b := 322060009754456687516554170) (x := 774227862322332313802075559) (y := 805712854891370056300379663) (d := 979482664367323193570035220) minimumP25 (by native_decide) (by native_decide)
private theorem minimumP23 : Nat.Prime 2830313676245593922586034367588121493 := by
  exact prime_of_check (a := 0) (b := 1) (x := 2416708048382822413159239495112205390) (y := 2247026285086715102366572338203384627) (d := 1782049351710188766072688305518446866) minimumP24 (by native_decide) (by native_decide)
private theorem minimumP22 : Nat.Prime 6481418318602410082789810708011432986177 := by
  exact prime_of_check (a := 2269459113624825486874778008253209980305) (b := 0) (x := 5889735256984198132786339333666493919058) (y := 6438202552693379231534189890607482659662) (d := 4456637711229600004336604237514085064527) minimumP23 (by native_decide) (by native_decide)
private theorem minimumP21 : Nat.Prime 35459427143611989705565376150699686062285551114333 := by
  exact prime_of_check (a := 35459427143611989705565376150699686062285551114332) (b := 0) (x := 34261505525306817398641688922312525053898478292323) (y := 21649689290319966653667133688196275375537803078650) (d := 8864856785902997426391344037674921515571387778583) minimumP22 (by native_decide) (by native_decide)
private theorem minimumP20 : Nat.Prime 41249597001892391504587146430418786961012705775510151117 := by
  exact prime_of_check (a := 38040973411574695585683020704472677245257363134083344738) (b := 0) (x := 24407624284385169431981937363158219808700068003665007926) (y := 27306952948690282611414435292974813067510989188365377390) (d := 30135041853839869648714328391327562791820693671275911743) minimumP21 (by native_decide) (by native_decide)
private theorem minimumP19 : Nat.Prime 4110439842044573028649099967501369188003107505867920646732609 := by
  exact prime_of_check (a := 1) (b := 0) (x := 721825114731974702658015239264682320104360755175485756712594) (y := 2710519072453731628062089061296133956265961510308340536636287) (d := 3082829881533429771486824975626026891002330629400940485049457) minimumP20 (by native_decide) (by native_decide)
private theorem minimumP18 : Nat.Prime 225913793728935253246976553033643491467899712308152122650711728512723 := by
  exact prime_of_check (a := 225913793728935253246976553033643491467899712308152122650711577984723) (b := 629407744000) (x := 151660714915205168711310682931742756983719516549482235564598216123124) (y := 55140722156804618359424445439252633608207775984100183302389094503697) (d := 210199225959496046423446185690492707609312984856382613495738781819295) minimumP19 (by native_decide) (by native_decide)
private theorem minimumP17 : Nat.Prime 2033224143560417279222788977302791408541754305855989898297006364109669 := by
  exact prime_of_check (a := 65001711982057095168000) (b := 288900406576790260114183124892463274688132199356487042352755104289534) (x := 1454183446486176029433166318280781450184323420827148471140950590537311) (y := 204245759586489873292707833484717037996993431191233403580558828134447) (d := 252663184259844001782519562896062555380513405934988179952173771362971) minimumP18 (by native_decide) (by native_decide)
private theorem minimumP16 : Nat.Prime 1199730291057535199140439110190070528932575292147369158677985042223074118924857 := by
  exact prime_of_check (a := 0) (b := 560134641451787345861440346652878549956905608719258904565880314282737710835498) (x := 954134370950569269888073516038496005727826339599812835467303622184457691193715) (y := 19597568455324767038674136594509874112418177485776626759975863488556433803589) (d := 877211291002327868256028355929719095330652402635958148416118594600546030412403) minimumP17 (by native_decide) (by native_decide)
private theorem minimumP15 : Nat.Prime 8120974340168455762981632336876587410344667093197345070421593433524577002569882697 := by
  exact prime_of_check (a := 0) (b := 2384154245648011470274311609360581150274387115651510388605155680152741037981901399) (x := 4593182525720058466201514865779794598632990011191694875095945665495861936982571233) (y := 2361699914588000695206049872002649238027834862301441152654325774749389713488710101) (d := 2509294582513988543007267435794045935507607871853073597313166409153977745777164926) minimumP16 (by native_decide) (by native_decide)
private theorem minimumP14 : Nat.Prime 18575914789151381432488625743706274539547762659019922579189068542855559522618723534264855769 := by
  exact prime_of_check (a := 0) (b := 1) (x := 15873665309510702744078192954083443015272479055189392324572486766661366082089445818691984891) (y := 18364760936797788706610076990784373702156178058005953610302269899642591644053435698098615433) (d := 3439984220213218783794189952538198988805141233151837514664642322751029541225689543382380698) minimumP15 (by native_decide) (by native_decide)
private theorem minimumP13 : Nat.Prime 1767628323591278002971320159893857966359746451341882059116395694629462107166900029777410842383619 := by
  exact prime_of_check (a := 0) (b := 935211904749719406286355746063685177734948518408106993869392119311070713782888266541319703014099) (x := 401990524065431005957264709005590389721368950573630226575035669019799737719302388121734258480855) (y := 130863291519508460351292417241698347534189566122939289988543206185843643064740223571087544729273) (d := 485178746820706940777502537768026567493044072875222767599631594770938585210239065995534422550651) minimumP14 (by native_decide) (by native_decide)
private theorem minimumP12 : Nat.Prime 29175202184432972588160474180013055908856162268150581199459743508394730136960376797238442407268489856331 := by
  exact prime_of_check (a := 0) (b := 2334393340629443955351339061184676022423930306413130670753494111825378691723667213679825680427774790329) (x := 12812215278024696471157847911906080779692863691660491532616460750468787636313491085565368767512461018883) (y := 23560054992946059629951751452463684270909990745327154380117146730398998504480712510212986372673210387077) (d := 7447059776201156345204046849180058533233856730770749792144796730608131471183180351566145813989120221110) minimumP13 (by native_decide) (by native_decide)
private theorem minimumP11 : Nat.Prime 11701823493749852109440108267913076568371300411807980315086362378758767827521664066567346046785453040102881809 := by
  exact prime_of_check (a := 0) (b := 1) (x := 4259515314816308159909924279623705863666662125676914903642358517163593012816774770358722041212906870106651745) (y := 6258902802503166335992582421323740013393134757394690534456168234934491352705467587564382426964314707409917970) (d := 866801740277766822921489501326894560620096326800591134450841657685834653890493634560544151613737262229843097) minimumP12 (by native_decide) (by native_decide)
private theorem minimumP10 : Nat.Prime 13293271488899831996323962992349254981669797267813865637720226512318793833394828855223712422709379408432122449233 := by
  exact prime_of_check (a := 6260055166467868374665343752382037117614476032285599098033053775519458725664238281288777970036342041596664475320) (b := 2735458199695531623665698419435297907862591715705925603939239775488906873630196468328740359824930391468954344939) (x := 3001262488369329829210598404219007252844949249634387511407902245550922744251195133749159038974356882181323178614) (y := 11714524682324711090751349658841434010441768751721591233478498282659642919596257611132714772847380582261684245274) (d := 7109724282250671969934858574182591136369522059050229187874626597121511628783726848234571151556758389353898981799) minimumP11 (by native_decide) (by native_decide)
private theorem minimumP9 : Nat.Prime 769595009937984091166581075794796019475424033358977116337278735958436366243505203075022480489466561941343892795371609981 := by
  exact prime_of_check (a := 0) (b := 454860846722277429137495028368741117376333507387104372813007815079344530593333445555298046857936874372776840731706237731) (x := 75021537829873686965599702407726126229942868477803227982019205483479981015797785281711808119352032440897371324446024689) (y := 485920869075248526020118779882858879389082742011517079967921998876030086159085702891033100373722714296890616958201910031) (d := 760081701161272513754164855145641598998300286711816907166841272069801333830606278209311017628108796905407427045011277831) minimumP10 (by native_decide) (by native_decide)
private theorem minimumP8 : Nat.Prime 1281458940178158523407467162606466247101599711111233405974197531549378232312442213058568459019489453857356826962497961368354694027 := by
  exact prime_of_check (a := 486486882767556285874479745651541580478844489723018986750497400182224103467674927778011131004732108101996922620387401569014761429) (b := 1021090928895326626263130676031974038365770020376980669125074547982850668926042242072530143090998810625928839159074838816511577478) (x := 570920741003340091768465609921490243629446616720366566852679197889913979968718387614359418813193113711543543909797607387538622044) (y := 376201853604274505400416038013053106212952827387494186426672630477622714942461988566101681957096041612410446742443661780926228657) (d := 93783313326063564723257761151060561606663726505761323614094811613824816472652029827192132482708103931799585773524840147029211616) minimumP9 (by native_decide) (by native_decide)
private theorem minimumP7 : Nat.Prime 39823899483916632431933857012321151561176414222203800557460136687959889531338074547423607148510530752693872527317604508634509775627569 := by
  exact prime_of_check (a := 7015510963210792086126241851508473361656978238708621791893721973724808650031624421693385112623584103345066664032136080145617527958078) (b := 20027095852103866421055718209264036030812223514522290293909912678164464201058276326452296656621317076205768756837790336129856760856883) (x := 8180166348169809194679903329586920390786990204882067110081928547720394160534879373037595137374529938632718811145234967509506521036917) (y := 17757648343495746386527240328511537527269466159610182137417582990645621915188888065130468804341096641380379865840825566350475320887653) (d := 7303880541334129761419651911871129973684909665412731192201314699679844787077100638141545794466483465710282761562406232475119550119953) minimumP8 (by native_decide) (by native_decide)
private theorem minimumP6 : Nat.Prime 25534925053489409048826261380872273096420072093620188102241209803773138190555746254671245105139684581427603631273782710497650505494894202137 := by
  exact prime_of_check (a := 25534925053489409048826261380872273096420072093620188102241209803773138190555746254671245105139684581427603631273782710497650505494743674137) (b := 629407744000) (x := 21692341497347738348585917556629144132260906354343531576277409831799967005060867306303945034011492829522510768885555457423284817493435782397) (y := 16915285240890882665853641220046941062907285854416434345211959386941109706046413734035316480839319026449699329156204047450299378359335511899) (d := 11844342241655628932529715441333678148522071288054537420557802319920242477377653624095059731126923253614533653398734131393632857407888546019) minimumP7 (by native_decide) (by native_decide)
private theorem minimumP5 : Nat.Prime 149558056038287468798975412907768903525732362252333441714826765820699270616242060575678068029840334066004965578533574849474432432961000291861979 := by
  exact prime_of_check (a := 8072922531988556665142817895979551803159584256920710686582589186451334416638660972519551025152202644931589165660171574344232979620594431032202) (b := 48495063580704920572285459494288883930810910191210683077820161349087670123020785218140826093202813420478731723852269947445320330612938885700951) (x := 146040056687698484156574639158045423503966268260898702023695717327006772646810981930543699187985472300672926495674263313051583997025924378554998) (y := 94169298696305649787624992470097052594852663286919749598305706408267058211755043070014044971737814827882255884286021795898754526445262216227207) (d := 124088215592032072599561139888103211075753795375048610843697445201576981367326946730039908987239034893848088687451675694965741327456033709875066) minimumP6 (by native_decide) (by native_decide)
private theorem minimumP4 : Nat.Prime 43927593987341642185759862377618251267964006511306369166712058349792506968499274672906325065908319611241340359605848792994706189635015841976350560491 := by
  exact prime_of_check (a := 30876922079636142885742785384004538892458624060090010263328907011597557238215039673955606852148722392422681198313916188947399325686045448723880209775) (b := 34893308732443023668525929858031473360989438917361944870894767709231512998304428792182728923934427648404720637580735813962723895085022686089475737599) (x := 12429630159522058505414566432183839115234837492935831534914645429653221830002104308826072859958182227943530192039805916659518673216635257306676485956) (y := 14747319435106685441616449890949707971160263968433360614999843120876387226879172091941139263294730812032481151597726125479714598504092998346391003666) (d := 2128854941285589441606886093025655001308563012838816140967552045249334439918347780063995259392911898358155881528032300848234198365771195663621016095) minimumP5 (by native_decide) (by native_decide)
private theorem minimumP3 : Nat.Prime 2108524511392398824916473394125676060862272312542705720002178800790040334485223649043359358344162569659906167921036733848293280027484454835907607879789 := by
  exact prime_of_check (a := 0) (b := 1) (x := 771287293397752946038339408433258459951846613365308594595839971698145189138196065603173630385964413806829762283180946994844968556785974603015623571371) (y := 1727037894398570041054221215699314628878694217201351147083287533424965402045888981723185415638411478880708382425300087056017848274388097932697839106443) (d := 2030431010970458127697344749898799169719225189855938841483579585945964766541326476856568270998082474487317050590627965927986121507947993545688807587945) minimumP4 (by native_decide) (by native_decide)
private theorem minimumP2 : Nat.Prime 35085614548681183809325747320971349281938020505105606455192102684048890943130868504097037146273960026233707146335908114395157031366226571950477258879636821335553 := by
  exact prime_of_check (a := 0) (b := 26407390110685359644783833910878331601494530394331016361556935103055341232938959028030510661082049483534298631474649865495381054565401147613279181555320353794719) (x := 15876021381802366294821416637320689106801074579438468796701381993058376748420784754181269627685368982926671128641519123490813491314270325015708346687241867298798) (y := 25397177227681943070805441531156819630682034050332585634100281659265576876433045246767622912573971661867225514572550798976221489239433339568887272135987688219155) (d := 10995015936644790899398097574350771448526712372234327307976419782596710399640901033424615147988337546177890290580146016221616305273972417178618896337015365254949) minimumP3 (by native_decide) (by native_decide)
private theorem minimumP1 : Nat.Prime 304882201661551130425280810768141178886682667014478004611850427777883021868450355328282185257582474385371664289084655873548970350844660327480336580729031171098698807613 := by
  exact prime_of_check (a := 304882201661551130425280810768141178886682667014478004611850427777883021868450355328282185257582474385371664289084655873548970350844660327480336580729031171098647139738) (b := 304882201661551130425280810768141178886682667014478004611850427777883021868450355328282185257582474385371664289084655873548970350844660327480336580729031170922924696863) (x := 28019241814354853593565973719100675622024901531155631500084527493767747153034236547024043620386809951820624527329868924309878276175170029352651542565235551399522710315) (y := 10039556138209255672705037658091249231439509566658375542380559441201302048482052559269858209643808153013123255589874306322489380454182309257974673594559133394514987410) (d := 272404865368426272388258499256880727828853349441704153364193022623373141657783247985560466573847010230101648355208988650751018643585392438607993822430598148044709334987) minimumP2 (by native_decide) (by native_decide)
private theorem minimumP0 : Nat.Prime 2967964817677254652054980234419214603096647333391204363471404649528713418220815571446919698925290991915964970724048343293337097303761879091623533217723884667172602672621220869 := by
  exact prime_of_check (a := 2967964817677254652054980234419214603096647333391204363471404649528713418220815571446919698925290991915964970724048343293337097303761879091623533217723884667172602672621220868) (b := 0) (x := 2684034788607801354964081693728442562543582727010457538082063291325797329115593131058241969988378903585131404639437914754909508476441464823551229708176015496660465347758761321) (y := 893721207624145321258967598615532262967534585162075420216872847204794726191697817983352787313448156515098691531907931500371581845930687928687373444414325340254011623936774662) (d := 741991204419313663013745058604803650774161833347801090867851162382178354555203892861729924731322747978991242681012085823334274325940469772905883304430971166793150668155305217) minimumP1 (by native_decide) (by native_decide)
private theorem minimumCompbase : Nat.Prime 252848234639309 := by primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 179, 4586233669] },
.lucas { root := 2, primeFactors := [2, 3, 382186139] },
.lucas { root := 2, primeFactors := [2, 191093069] },
.lucas { root := 2, primeFactors := [2, 47773267] },
.lucas { root := 3, primeFactors := [2, 3, 29, 463, 593] }])
private theorem minimumComp23 : Nat.Prime 3761612632464343544577389897 := by
  exact prime_of_check (a := 1967781484500336136457580319) (b := 0) (x := 638724014773566628145820539) (y := 523300862405513975890772234) (d := 1432348529241169920258742554) minimumCompbase (by native_decide) (by native_decide)
private theorem minimumComp22 : Nat.Prime 51546395508985262094773076530907947429549846411 := by
  exact prime_of_check (a := 51546395508985262094773076530907947429498178536) (b := 51546395508985262094773076530907947253775735661) (x := 37110997914142439726181555252173927847574021222) (y := 40313365931549238757617706717876221635419823571) (d := 7687697773367943976432579231540286442964558946) minimumComp23 (by native_decide) (by native_decide)
private theorem minimumComp21 : Nat.Prime 76156487102634861413169707146359813900499767956723234158673 := by
  exact prime_of_check (a := 54776484459209161196752948093354011522841916800612244190953) (b := 64496248254256493139931469415508874479951825938362754173009) (x := 60926977745856719049727574839827328261034570930292650532006) (y := 44998003190541524758978468502457266862641864184248049056501) (d := 1040838664101672827508918585644328728639038127108725976371) minimumComp22 (by native_decide) (by native_decide)
private theorem minimumComp20 : Nat.Prime 29829277494308433057755963573914452017910428570085234991934597599 := by
  exact prime_of_check (a := 29829277494308433057755963573914452017910428567736957036375173599) (b := 1385073402076086505832448000) (x := 12765087673121400132624464341086968684136755310252170300647380225) (y := 12629790662377735404213831530731567992261097870789115335408613771) (d := 20291761680597453680528073685139304988062211618951826007299971226) minimumComp21 (by native_decide) (by native_decide)
private theorem minimumComp19 : Nat.Prime 21745543293350847699104097445383634282162452905907989922511876646851 := by
  exact prime_of_check (a := 0) (b := 7238015762876783366991738432818921327987323014125104347094253892099) (x := 9474307944625814414146774419988009379856593529079544161886606859496) (y := 18536833725578199085263258337237664009323561963086740265617272536391) (d := 7587606549860097544711613694278473628414610065943639011900656912128) minimumComp20 (by native_decide) (by native_decide)
private theorem minimumComp18 : Nat.Prime 6121285629459419558991776924895456054407286239384889720406257055140457054411 := by
  exact prime_of_check (a := 0) (b := 6121285629459419558991776924895456054407286239384889720406257055140457054410) (x := 1710324866455006254495217559557106293008046438308228887180666777592503008482) (y := 3235177814273389565614385021265460590576355920977007590491372740765114916427) (d := 3854142803733708611217044730489731589811995039612708342478013701384732219444) minimumComp19 (by native_decide) (by native_decide)
private theorem minimumComp17 : Nat.Prime 1686952864051462517423425819178088943122038423977378541498540631811434021493296781 := by
  exact prime_of_check (a := 1686952864051462517423425819178088943122038423977378541498475630099451964398128781) (b := 1686952864051462517423425819178088943122038423970999795503490216170905117235760781) (x := 154093563651700960683587652295190721842087871606816719592346083163445224125429824) (y := 1186166042426810484889977063434540430355566803894667563996794647207546398748778563) (d := 1317225665486655485111787487474535387239281139750745887967057860001643174152506050) minimumComp18 (by native_decide) (by native_decide)
private theorem minimumComp16 : Nat.Prime 205808249414278427125657949939726851060888457421840745248805517773136261870424456031 := by
  exact prime_of_check (a := 79028454409817135412961246577689837811569562982757782155541203925242636176512579175) (b := 58825655882653316738191576192511304690119600259950437083942153235029845302595928094) (x := 24249013762324694992607579235658967655393224694390356399491169354725448581940350241) (y := 19650772415626468103137093260523349974759797498953571437212397644740965504770249690) (d := 2497452760374941691539716305279823942862791963010032813669699784488895201141576920) minimumComp17 (by native_decide) (by native_decide)
private theorem minimumComp15 : Nat.Prime 7744976041958125769592759972131800859123354265682507359990386834629034003431074642895057 := by
  exact prime_of_check (a := 0) (b := 1) (x := 2974897379287056756536061629995696655046473336793862576437830705635766771964984951108642) (y := 3230156699221873826311497659909051650833000739387640385587872774954950104108475080887978) (d := 573701929033935242192056294231985248823952167828333878517806432194743259513412936510745) minimumComp16 (by native_decide) (by native_decide)
private theorem minimumComp14 : Nat.Prime 54214832293706880387149319804922606013863479505044744167492214708026047577822698119795517 := by
  exact prime_of_check (a := 0) (b := 23617192208912469035246448165922378398054249799087666428339163152303965368432651383557309) (x := 35344982937337620609495153522639673553583905238014366790270918680443691941918853507247454) (y := 32538124281348217646434811973470873801041821820620195930403872416333809515054465815287149) (d := 22416437001595421063332886294183584974216228299063081035607710389478750827738542573443) minimumComp15 (by native_decide) (by native_decide)
private theorem minimumComp13 : Nat.Prime 487933490643361923484343878244303454124771314229459266752606980564095345008761721145244741 := by
  exact prime_of_check (a := 0) (b := 191182848787006193271780093278525942852014040961473187622663378384131253298098017471667530) (x := 191919540683844542590658380076405424207670753102936193478868045339520857996868382500803605) (y := 339135557455755272663787954992595991900052024515060014077399839819389425450586366523644865) (d := 203534472501846380960197202881877304820812348693366225811865517631144728242093200246895764) minimumComp14 (by native_decide) (by native_decide)
private theorem minimumComp12 : Nat.Prime 3487697779337167682441046177311072902041331412855758254424732835028388160817242768604291184323422538931 := by
  exact prime_of_check (a := 260109277191428858491134080519143192909196616206597827905549600452301516614541644618113543942689596189) (b := 1775486533068120169867594373557177117367091315629945913639697840917203606160908482295893488941263793907) (x := 305850480998162904252234023533512169852601358320680847876350962377974399384941957545755747157951928531) (y := 3113699760107955522426309455670145769539088767058601307451822396855195166488295738128151078098971375885) (d := 2344230292987954352891876822466582681330460780596856038700702258047380316099802512688471919127803353943) minimumComp13 (by native_decide) (by native_decide)
private theorem minimumComp11 : Nat.Prime 55421017825052908543786012191765537030126190050703375942064299803966979084011543996615907545483233031159493868113132192057 := by
  exact prime_of_check (a := 0) (b := 21950527978854560185678568241540065260300771928522702703311214457908474130539868703375019823992717889856840758204305445443) (x := 45907400656945424262852368960915174295895824097612350963358727197748068138497347579675641919782609823947183979277213700201) (y := 33408536111702101580822299892702439936140330316075563850742524633136223368331292933851998669197589129864990657132766162196) (d := 25704869274713369841581856193783038731480350784664241223534529964984755487020716390326798144500468352114670045625705925158) minimumComp12 (by native_decide) (by native_decide)
private theorem minimumComp10 : Nat.Prime 407455323049788983613914761633860228245487749252771219926056733432394588931588812511465576097239316920684209089166212913237437 := by
  exact prime_of_check (a := 320760056415052041853696136696824888276217411720210238118948214418249355783738670041595428921470741303608008192585184589629019) (b := 210087364386694560103954032978041666560861333518314317703329568452546231690491923447617530152035719556426047234500032950424117) (x := 361154452180221083142258952111677299356868365462529358982866269779078960446227670613862989598900795510038313495422700742189503) (y := 348823575238563296178842235079338997931188567505443192401132037761626253459965441063933019528389620733625042998698654654993459) (d := 189792875227438752244720995075062969063685532066472575153889492125324320115161832006408433048796581735170868135276949200307665) minimumComp11 (by native_decide) (by native_decide)
private theorem minimumComp9 : Nat.Prime 9178746062342596433870657835325969361686102527417177271274280033912237288872660924928836384681327534636844197598921268963872037363 := by
  exact prime_of_check (a := 1308586538198018227024845130264400470834822899774625779948798267470986456001155956090592104821726620862690035948154981953141486814) (b := 1445109243010075474303220688504258718371252726237216109698799754505563975063271179375567135898700973510876467961283239461493611658) (x := 2900295413355451334981574067680330663562208162317179470058337011537953165583005188501895911750816609084112016290053064492180122739) (y := 5663696293780577217042165980386308930177933793991048289781315393400521843294868529657038054831989665013457510046902315417200499901) (d := 7404194673603481575400608180932324997542669904069333609272610934082590296003356919662704377422701396063706044147913945162859614532) minimumComp10 (by native_decide) (by native_decide)
private theorem minimumComp8 : Nat.Prime 25048798004132945668033025232604570388041373797321476773307510212555845862199664985439091980037783427746659962337276519907186217177939 := by
  exact prime_of_check (a := 25048798004132945668033025232604570388041373797321476773307510212555845862199664985439091980037783427746659962272274807925129122009939) (b := 6378745995050415640528904257536000) (x := 10611258153461839802636028437365346629659647138871278910657414318399492887957794315246762307015593604328375770965384987238073336246834) (y := 18518733571655021867261573524596263678856845652361237502690983862616897803436722751907686787390206517080446921409720804388076493261967) (d := 11748444648617022251363475685525800841022394795047310091391267496870853151900306039391881159918255307072931691173361921752504391272103) minimumComp9 (by native_decide) (by native_decide)
private theorem minimumComp7 : Nat.Prime 2012713753076669251763545913912924984494487935363974078460540801421325599917206348322762438799187952697776198332922146484882287873641953220891 := by
  exact prime_of_check (a := 1778875620034175683058554939895652228872254289710489569819898331368005292485965611417157544342601627687683510516606397062318658223334936002927) (b := 753165191160171628100250419412022619103004582432293108937274463913204964099349625418921483571006980064033634555614073949641929138233306659087) (x := 471095998351391580394748151338563373550951416825268598019144213332632496755992700325573980286831853136284465610007734425402625932150408110890) (y := 634195895384008857780057891994033484203761277215317915235429091231408727276568921732175344812946752837128969271315542465448482648208728417088) (d := 1784771903838900576773979119385870048358384846436136011737833691736499749841263703308548496049815974965046552773296065114569160941537141833376) minimumComp8 (by native_decide) (by native_decide)
private theorem minimumComp6 : Nat.Prime 4809822203123252328447090334248179973342025182271697791080972049560932575558807954659111898695883186339536418895947550617741010912551927926402576801824251 := by
  exact prime_of_check (a := 4809822203123252328447090334248179973342025182271697791080972049560932575558807954659111898695883186339536418895947550617741010912551927926402576651296251) (b := 629407744000) (x := 1535869805785457188110116507031181021784510537995562876656432640777523772258698189338304592331382911030347422236327310772310965518141685140275695108116560) (y := 195708428929301500545614345904926879069371274250909924340972894637971429040738477859433011965566431035251401505194999111557699744686524633712118060143345) (d := 1163395843947472356419454460759893343804484067813298116279441604298374786713341310583519806197359705228829252112348318501796639847437605569576269169000683) minimumComp7 (by native_decide) (by native_decide)
private theorem minimumComp5 : Nat.Prime 4910828469388840627344479231267391752782207711099403444693672462601712159645547322328207669932905307562086246277295598289840484316139735924389536512804111297 := by
  exact prime_of_check (a := 2055429398872498598584160000867877374487915409940529767095752246440574705813960891825527603119385202078284078487031047822789297937628616500959685006076666112) (b := 2840687387334643461210247520637968942988481832310049506370369970153948484794595667815086478254541537057135557725078109877085799775092663310427105383053770121) (x := 986828706835084986373728727117472840163492733701988011034769285867099014130236885011701492292220737390531248106374231855390641827822021927144170330689847098) (y := 3351297242256247347128759989732281894761049159030793307967951285256960177298442035429793485070305686335103550075898964737286764458044823961959258231887460148) (d := 1047164288350727441943105801044845593776003146935577756162732127291089855500925517157336782070287184436559228849811079960455959452419108733867557552864129019) minimumComp6 (by native_decide) (by native_decide)
private theorem minimumComp4 : Nat.Prime 883949124489991312922006261628130515500797387997892620044861043268308188736198497099405423823374528978667023572726628382082085879559608920721683033685776624067 := by
  exact prime_of_check (a := 883949124489991312922006261628130515500797387997892620044861043268308188736198497099405423823374528978667023572726628382082085879559608920721683031332916783555) (b := 1390483697106419712) (x := 413640349739438693353720638089227064214314017892279511822164937900099919522260344212992470163008652354497430377150410567709044893686420480389492015619855280602) (y := 231273469525643144735943832532143757134852540059872963297062399675500584857799299334086949901177535319594414987036836432362183023186307106063641995499778233170) (d := 365755606806997153111200589493338294189673826438545087663612370638696750995759954669522328310170526821225178839445100193557324098850299966606263159130168772702) minimumComp5 (by native_decide) (by native_decide)
private theorem minimumComp3 : Nat.Prime 5303694746939947877532037569768783093004784327987355720269166259609849132417190905251401593059026586327914741061091775514039068923148592755826495849088424194909 := by
  exact prime_of_check (a := 118144945351673956674707076790234723061409379946510333935821606699276173151251193093119425186314761984551280879849749491923771735505434977280979512609446176340) (b := 233848447765003032032210170166226852306046396585529177451921850202280666676277723026034028577816873306412267985434919716598602244191399065004400087972058274305) (x := 3312493730410381172867977330628656201071184817752058104734447450608347213453046612347131144494408184294894466259829900438605903631632147278274673831774727941202) (y := 4313131567254716641046204282304875176251784171278124106654756302179741104690551251986271356545329146251824686992425120457902307495271365479340667143286503330467) (d := 4458316907890041688936007472502113920918124707424600749427293039877013596701236858208159776424355064316461927440788383629331046698376251159672620231066182267799) minimumComp4 (by native_decide) (by native_decide)
private theorem minimumComp2 : Nat.Prime 17205185759073190914713929876329932353707520359990981956553175346174350585561367291414395770073029205314693775822517906474946381849351614136782921624630351192160373 := by
  exact prime_of_check (a := 0) (b := 16551169838982684555862823465800110168011992417914492004873814341152919877388780173706749501986530123363099504465943417043124896733012291576314524710011637346231366) (x := 12249696243778308015588354112751529498240222357100358502271748502821821787961246000665986193763510616737760120583157424663664471667874214461589607712189671801190311) (y := 4637737839619383395172721468502643121996902158794955749676500542392864962411429996253593585284292932958022714219926986253466796584310048103051205674669911150968848) (d := 2548916408751583839216878500197027015364077090369034363933803754988792679342424783913243817788596919305880559381113763922214278792496535427671543944389681658097833) minimumComp3 (by native_decide) (by native_decide)
private theorem minimumComp1 : Nat.Prime 13488865635113381677135721023042666965306695962232929853937689471400690859080111956398245034342245234822819230696623739593737781708305199417734544516991728207897224161 := by
  exact prime_of_check (a := 1) (b := 0) (x := 12208551367085385786584972644671058077731500939268648969934709488736881575310052590159968323892553307309772547613755501684678159549735545938206747286704670299471309060) (y := 10628211095584102501217105008681663888345118283309212550321550826468949770004043179403553059481558051982809781101821289789460517227283920462791448868144232247694716067) (d := 10116649226335036257851790767282000223980021971674697390453267103550518144310083967298683775756683926117114423022467804695303336281228899563300908387743796155922918121) minimumComp2 (by native_decide) (by native_decide)
private theorem minimumComp0 : Nat.Prime 423994973953893521722140033488459229013806761913029194781629235646959059745830795920988528417898713130852138674864049041905299614823125584517647602531983523881800381803031553 := by
  exact prime_of_check (a := 1) (b := 0) (x := 127206795282858536955117307427273237188773093331266805291141445546512728886080675595151012498760134698954519863927932319673317667107438412443452704839739911958556669231320223) (y := 131874120528934439522169563444660948762087954866120048707907268397570020760017080646342048809718996971284805414364078858536694652049376004514979282409407661415200822621700205) (d := 317996230465420141291605025116344421760355071434771896086221926735219294809373096940741396313424034848139104006148036781428974711117344188388235701898987642911350286352273665) minimumComp1 (by native_decide) (by native_decide)
private def N : Nat := 2967964817677254652054980234419214603096647333391204363471404649528713418220815571446919698925290991915964970724048343293337097303761879091623533217723884667172602673093299956
private def Q : Nat := 472079087
private def leaf : Nat := (N-Q+2)/7

private theorem leftCount : (N-Q+2).primeFactorsList.length ≤ 2 := by
  have hf : Nat.Prime leaf := minimumComp0
  have hp := Nat.perm_primeFactorsList_mul (by decide : (7:Nat) ≠ 0) hf.ne_zero
  have he : N-Q+2=7*leaf := by native_decide
  calc
    _ = (7*leaf).primeFactorsList.length := congrArg (fun z : Nat => z.primeFactorsList.length) he
    _ = ((7:Nat).primeFactorsList ++ leaf.primeFactorsList).length := hp.length_eq
    _ ≤ 2 := by rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7), Nat.primeFactorsList_prime hf]; decide

example : ∃ p ∈ Finset.range (N+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (N-p) ∧ (N-p+2).primeFactorsList.length ≤ 2) ∧ Nat.Prime (N-p+6) ∧ (N-p+6+2).primeFactorsList.length ≤ 2 := by
  refine ⟨N-Q,Finset.mem_range.mpr (by native_decide),?_⟩
  rw [show N-(N-Q)=Q by native_decide]
  refine ⟨⟨minimumP0,leftCount⟩,⟨?_,?_⟩,?_,?_⟩ <;> native_decide
end Rfc11CutpointCertificate

