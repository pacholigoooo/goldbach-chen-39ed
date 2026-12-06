import QuantRowsToJoint39DebitBudget

/-! The left debit loses an arbitrarily small inverse power of the rank.
The six-root densities at the two cutoffs are compared before choosing it. -/

namespace Chen39CofactorRankDebit

open Finset Filter ChenSquareSample
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary QuantRowsToJoint39Moment
open scoped Classical Topology

open private QuantRowsToJoint39DebitBudget.two_power_le_rank_decay from QuantRowsToJoint39DebitBudget
open private ChenSquareSample.ChenMinor.rate_pos from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

/-- Any prescribed polynomial rank loss in the lower main term is
    smaller than the saving of the canonical debit. -/
theorem eventually_rank_left_cost {A Cw c C₁ r : ℝ}
    (hA : 1 ≤ A) (hc : 0 < c) (hC₁ : 0 < C₁) (hr : 0 < r)
    (s D J : ℕ) :
    ∀ᶠ Q : ℕ in atTop,
      let C := A * (Q : ℝ)^s
      let δ := rankError Cw c Q
      (16 * C^3) * C₁ * ((δ + 18 / (2 : ℝ)^Q) / (rankAlpha Q)^D) ≤ r * (rankAlpha Q)^J := by
  let d := rateExponent c
  let E := Cw * (1 + Real.exp 6) + 18
  let K := 16 * A^3 * C₁ * E
  let j := 3 * s + 3 * D + 3 * J
  have hd : 0 < d := ChenSquareSample.ChenMinor.rate_pos hc
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) d hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul K
  rw [mul_zero] at hLim
  have hSmall := hLim.eventually (gt_mem_nhds hr)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with Q hSmall hQ
  intro C δ
  let x : ℝ := Q
  let e := Real.exp (-d * x)
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hExp : 1 / (2 : ℝ)^Q ≤ e := QuantRowsToJoint39DebitBudget.two_power_le_rank_decay c
  have hδ : δ + 18 / (2 : ℝ)^Q ≤ E * e := by
    change Cw * (1 + Real.exp 6) * e + 18 / (2 : ℝ)^Q ≤ E * e
    unfold E
    rw [add_mul, show 18 / (2 : ℝ)^Q = 18 * (1 / (2 : ℝ)^Q) by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hC : 0 ≤ C := by positivity
  change K * (x ^ (j : ℝ) * e) < r at hSmall
  rw [Real.rpow_natCast] at hSmall
  have hPow (k : ℕ) : (rankAlpha Q)^k = 1 / x^(3*k) := by
    change (1 / x^3)^k = _
    rw [div_pow, one_pow, ← pow_mul]
  apply le_of_mul_le_mul_right _ (pow_pos hx (3 * J))
  calc
    _ ≤ ((16 * C^3) * C₁ * ((E * e) / (rankAlpha Q)^D)) * x^(3*J) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hδ (pow_nonneg hα.le _)) (by positivity)) (by positivity)
    _ = K * (x^j * e) := by
      rw [hPow, div_div_eq_mul_div, div_one]
      change 16 * (A * x^s)^3 * C₁ * (E * e * x^(3*D)) * x^(3*J) = K * (x^j * e)
      rw [mul_pow, ← pow_mul, Nat.mul_comm s 3]
      unfold K j
      simp only [pow_add]
      ring
    _ ≤ r := hSmall.le
    _ = _ := by rw [hPow]; field_simp [hx.ne']

theorem eventually_small_cut_exponent {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Q : ℕ in atTop, 4 * rankAlpha Q ≤ η := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈4 / η⌉₊)] with Q hQ
  have hQ₁ : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr ((le_max_left ..).trans hQ)
  have hQ₀ : 0 < (Q : ℝ) := zero_lt_one.trans_le hQ₁
  have hReal : 4 / η ≤ (Q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hQ))
  have hPow : (Q : ℝ) ≤ (Q : ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hQ₁ (show 1 ≤ (3 : ℕ) by decide)
  unfold rankAlpha
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (pow_pos hQ₀ _)).mpr
  exact (((div_le_iff₀ hη).mp hReal).trans (mul_le_mul_of_nonneg_right hPow hη.le)).trans_eq (by ring)

theorem old_cut_le_richert {X Q : ℕ} {η : ℝ} (hX : 3 ≤ X) (hα : 0 ≤ rankAlpha Q)
    (h : 4 * rankAlpha Q ≤ η) :
    smallCut (3 * (3 * X / 5)) Q ≤ powerFloor X η := by
  let B := 3 * (3 * X / 5)
  have hpow : (B : ℝ) ≤ (X : ℝ)^2 := by
    have hB : (B : ℝ) ≤ 3 * (X : ℝ) := by
      exact_mod_cast (show B ≤ 3 * X by unfold B; omega)
    have h₃ : (3 : ℝ) ≤ X := by exact_mod_cast hX
    exact hB.trans ((mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg X)).trans_eq (sq _).symm)
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  unfold smallCut powerFloor
  apply Nat.floor_mono
  calc
    _ ≤ ((X : ℝ)^2)^(2 * rankAlpha Q) :=
      Real.rpow_le_rpow (Nat.cast_nonneg B) hpow (by positivity)
    _ = (X : ℝ)^(4 * rankAlpha Q) := by
      rw [show (X : ℝ)^2 = (X : ℝ)^(2 : ℝ) by norm_num, ← Real.rpow_mul (Nat.cast_nonneg X)]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX₁ h

/-- Changing from the common rough cutoff to the original Chen cutoff
    costs a polynomial in the inverse rank, uniformly in the target. -/
theorem density_comparison {K α : ℝ} {B Z w T : ℕ}
    (hK : 1 ≤ K) (hBand : ∀ z y : ℕ, y ≤ z →
      primeProduct (z.primesLE \ y.primesLE) ≤
        K * (1 + Real.log ((z : ℝ) + 1)) / (1 + Real.log ((y : ℝ) + 1)))
    (hα : 0 < α) (hα₁ : α ≤ 1) (hw : 2 ≤ w) (hwZ : w ≤ Z) (hZB : Z ≤ B)
    (hlog : α * Real.log ((B : ℝ) + 3) ≤ Real.log (w : ℝ)) :
    (α / K)^30 * density (rightRoots T) w ≤ density (rightRoots T) Z := by
  have hr : comparisonRatio B w ≤ 1 / α := full_log_ratio hα hα₁ (by omega) hlog
  let F := primeProduct (Z.primesLE \ w.primesLE)
  have hF : 0 ≤ F := by
    apply zero_le_one.trans
    exact product_one_le _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hV : 0 ≤ density (rightRoots T) Z := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hBand' : F ≤ K / α := calc
    _ ≤ K * (1 + Real.log ((Z : ℝ) + 1)) / (1 + Real.log ((w : ℝ) + 1)) := hBand Z w hwZ
    _ ≤ K * comparisonRatio B w := by
      rw [comparisonRatio, ← mul_div_assoc]
      have hd : 0 ≤ 1 + Real.log ((w : ℝ) + 1) := by
        have hL := Real.log_nonneg (show 1 ≤ (w : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) w])
        linarith only [hL]
      have hZB' : (Z : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hZB
      have hL := Real.log_le_log (by positivity : (0 : ℝ) < (Z : ℝ) + 1)
        (show (Z : ℝ) + 1 ≤ (B : ℝ) + 3 by linarith only [hZB'])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hL]) hK₀.le) hd
    _ ≤ _ := (mul_le_mul_of_nonneg_left hr hK₀.le).trans_eq (by ring)
  have hBoth := (density_cut_six (rightRoots T) hwZ (rightRoots_local T)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hF hBand' 30) hV)
  calc
    _ ≤ (α / K)^30 * (density (rightRoots T) Z * (K / α)^30) :=
      mul_le_mul_of_nonneg_left hBoth (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← mul_pow]
      field_simp [hK₀.ne', hα.ne']

#print axioms eventually_rank_left_cost
#print axioms old_cut_le_richert
#print axioms density_comparison

end Chen39CofactorRankDebit
