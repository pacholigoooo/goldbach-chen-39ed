import ChenHighBandAsymptotic

namespace ChenPowerHighBandGeometry

open Finset Filter
open scoped Classical

open private ChenHighBandAsymptotic.sqrt_bound from ChenHighBandAsymptotic

noncomputable def powerCut (X : ℕ) (θ : ℝ) : ℕ :=
  ⌈(X : ℝ) ^ (1 / 2 - θ)⌉₊

/-- A pointwise reciprocal bound for the fixed-exponent band of possible
smaller prime factors of the shift `n + 6`. -/
theorem power_high_band_geometry {θ α : ℝ} (hθ : 0 < θ) (hθMax : θ ≤ 1 / 4)
    (hα : α < 1 / 4) {X n w : ℕ} (hX : 3 ≤ X) (hn : n ≤ 2 * X)
    (hw : (w : ℝ) ≤ (X : ℝ) ^ α) (keep : ℕ → Prop) :
    w < powerCut X θ ∧
      (∑ r ∈ ChenBalancedSemiprimeDebit.primeBand (powerCut X θ) (n + 6) keep, 1 / (r : ℝ)) ≤
        8 * θ + 16 / Real.log (X : ℝ) := by
  let ℓ := Real.log (X : ℝ)
  let L := powerCut X θ
  let U := (n + 6).sqrt
  have hx₁ : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans hx₁
  have hℓ : 0 < ℓ := Real.log_pos hx₁
  have hLCeil : (X : ℝ) ^ (1 / 2 - θ) ≤ (L : ℝ) := Nat.le_ceil _
  have hwL : w < L := by
    apply (Nat.cast_lt (α := ℝ)).mp
    exact hw.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hx₁ (by linarith)).trans_le hLCeil)
  have hLogL : (1 / 2 - θ) * ℓ ≤ Real.log (L : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx _) hLCeil
    rwa [Real.log_rpow hx] at h
  have hLogL' : ℓ / 4 ≤ Real.log (L : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show (1 / 4 : ℝ) ≤ 1 / 2 - θ by linarith) hℓ.le
    linarith only [h, hLogL]
  have hLPos : 0 < Real.log (L : ℝ) := (by positivity : 0 < ℓ / 4).trans_le hLogL'
  have hL2 : 2 ≤ L := by
    by_contra! hSmall
    have h := Real.log_nonpos (Nat.cast_nonneg L) (Nat.cast_le.mpr (by omega : L ≤ 1))
    linarith only [h, hLPos]
  have hUPos : 0 < U := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ n + 6)
  have hULog : Real.log (U : ℝ) ≤ Real.log 2 + (1 / 2 : ℝ) * ℓ := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hUPos) (ChenHighBandAsymptotic.sqrt_bound hX hn)
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at h
  have hWidth : 1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 2 + θ * ℓ := by
    linarith only [hULog, hLogL, Real.log_two_lt_d9]
  refine ⟨hwL, ?_⟩
  change (∑ r ∈ ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep, 1 / (r : ℝ)) ≤ 8 * θ + 16 / ℓ
  by_cases hLU : L ≤ U
  · have hSub : ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep ⊆
        ChenPrimeBandHarmonics.primeBand L U := by
      intro p hp
      obtain ⟨hpR, hpP, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpR, hpP⟩
    have hFour : 0 ≤ Real.log 4 := by positivity
    have hFourTwo : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_two_lt_d9]
    have hN : 0 ≤ 2 + θ * ℓ := by positivity
    calc
      _ ≤ ∑ p ∈ ChenPrimeBandHarmonics.primeBand L U, 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) / Real.log (L : ℝ) :=
        ChenPrimeBandHarmonics.sum_inv_primeBand_le hL2 hLU
      _ ≤ Real.log 4 * (2 + θ * ℓ) / Real.log (L : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth hFour) hLPos.le
      _ ≤ Real.log 4 * (2 + θ * ℓ) / (ℓ / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg hFour hN) (by positivity) hLogL'
      _ ≤ 2 * (2 + θ * ℓ) / (ℓ / 4) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hFourTwo hN) (by positivity)
      _ = _ := by
        field_simp [hℓ.ne']
        ring
  · have hEmpty : ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact hLU (hLo.trans hHi)
    rw [hEmpty, sum_empty]
    positivity

theorem eventually_power_high_band_geometry {θ α : ℝ} (hθ : 0 < θ) (hθMax : θ ≤ 1 / 4)
    (hα : 0 < α) (hExp : 4129 * α < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ n w : ℕ, n ≤ 2 * X → (w : ℝ) ≤ (X : ℝ) ^ α →
      ∀ keep : ℕ → Prop, w < powerCut X θ ∧
        (∑ r ∈ ChenBalancedSemiprimeDebit.primeBand (powerCut X θ) (n + 6) keep, 1 / (r : ℝ)) ≤
          8 * θ + 16 / Real.log (X : ℝ) := by
  have hαQuarter : α < 1 / 4 := by linarith only [hα, hExp]
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX n w hn hw keep
  exact power_high_band_geometry hθ hθMax hαQuarter hX hn hw keep

#print axioms power_high_band_geometry
#print axioms eventually_power_high_band_geometry

end ChenPowerHighBandGeometry
