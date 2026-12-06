import Chen39CofactorP4Hybrid

/-! The strict linear band lies inside the cofactor window scale, and its
Euler density has a lower bound uniform in the fixed small-prime rank. -/

namespace Chen39CofactorP4Scale

open Filter Chen39CofactorP4Hybrid
open scoped Topology

open private Chen39CofactorDensityScale.scaleLog from Chen39CofactorDensityScale

/-- Every possible marker prime lies below the cofactor interval. -/
theorem eventually_hybrid_window (K : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      let y := lowCut X K
      let z := hybridBase X ^ 5
      7 ≤ y ∧ y ≤ z - 1 ∧ z ≤ X / 6 := by
  have hGap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 111 / 200)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (6 : ℝ)
  filter_upwards [eventually_hybrid_radii K, hGap, eventually_ge_atTop (1 : ℕ)] with
    X hRadii hGap hX y z
  obtain ⟨hBase, hy, hyz, _, hD, _⟩ := hRadii
  have hPos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hBasePos : 0 < hybridBase X := by omega
  have hzD : z ≤ hybridBase X ^ 11 := Nat.pow_le_pow_right hBasePos (by decide)
  have hzBound : (z : ℝ) ≤ (X : ℝ) ^ (89 / 200 : ℝ) := (Nat.cast_le.mpr hzD).trans hD
  have hSix : (6 : ℝ) * (z : ℝ) ≤ X := calc
    _ ≤ 6 * (X : ℝ) ^ (89 / 200 : ℝ) := mul_le_mul_of_nonneg_left hzBound (by norm_num)
    _ ≤ (X : ℝ) ^ (111 / 200 : ℝ) * (X : ℝ) ^ (89 / 200 : ℝ) :=
      mul_le_mul_of_nonneg_right hGap (by positivity)
    _ = _ := by rw [← Real.rpow_add hPos]; norm_num
  have hSixNat : 6 * z ≤ X := by exact_mod_cast hSix
  exact ⟨hy, by omega, by omega⟩

/-- The constant is independent of the small-prime rank. -/
theorem eventually_hybrid_band_density :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∀ᶠ X : ℕ in atTop,
      c * lowExponent K ≤ bandDensity (lowCut X K) (hybridBase X ^ 5) := by
  obtain ⟨c, hc, hTail⟩ := Chen39CofactorDensityScale.linearTail_lower
  refine ⟨c / 3, by positivity, ?_⟩
  intro K
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)
  filter_upwards [eventually_hybrid_window K, hLog, eventually_ge_atTop (1 : ℕ)] with
    X hWindow hLog hX
  let y := lowCut X K
  let z := hybridBase X ^ 5
  let L := Real.log (X : ℝ)
  obtain ⟨hy, hyz, hzX⟩ := hWindow
  have hL₁ : 1 ≤ L := hLog
  have hX₀ : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hz₀ : 0 < z := by omega
  have hLogY := Real.log_le_log (Real.rpow_pos_of_pos hX₀ (lowExponent K))
    (Nat.lt_floor_add_one ((X : ℝ) ^ lowExponent K)).le
  rw [Real.log_rpow hX₀] at hLogY
  change lowExponent K * L ≤ Real.log ((y : ℝ) + 1) at hLogY
  have hLogZ : Chen39CofactorDensityScale.scaleLog (z - 1) ≤ 3 * L := by
    have hNat : z - 1 + 1 = z := by omega
    have hC : ((z - 1 : ℕ) : ℝ) + 1 = z := by exact_mod_cast hNat
    unfold Chen39CofactorDensityScale.scaleLog
    rw [hC]
    have h := Real.log_le_log (Nat.cast_pos.mpr hz₀) (Nat.cast_le.mpr (hzX.trans (Nat.div_le_self X 6)))
    linarith only [h, hL₁, show L = Real.log (X : ℝ) from rfl]
  have hD : 0 < Chen39CofactorDensityScale.scaleLog (z - 1) := by
    unfold Chen39CofactorDensityScale.scaleLog
    exact add_pos_of_pos_of_nonneg one_pos
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hRatio : lowExponent K / 3 ≤
      Chen39CofactorDensityScale.scaleLog y / Chen39CofactorDensityScale.scaleLog (z - 1) := by
    apply (le_div_iff₀ hD).mpr
    have hNum : lowExponent K * L ≤ Chen39CofactorDensityScale.scaleLog y := by
      unfold Chen39CofactorDensityScale.scaleLog
      linarith only [hLogY]
    calc
      _ ≤ (lowExponent K / 3) * (3 * L) :=
        mul_le_mul_of_nonneg_left hLogZ (div_nonneg (lowExponent_pos K).le (by norm_num))
      _ = lowExponent K * L := by ring
      _ ≤ _ := hNum
  rw [bandDensity_eq (by omega : 2 ≤ y)]
  calc
    _ = c * (lowExponent K / 3) := by ring
    _ ≤ c * (Chen39CofactorDensityScale.scaleLog y / Chen39CofactorDensityScale.scaleLog (z - 1)) :=
      mul_le_mul_of_nonneg_left hRatio hc.le
    _ ≤ _ := hTail y (z - 1) hy hyz

#print axioms eventually_hybrid_window
#print axioms eventually_hybrid_band_density

end Chen39CofactorP4Scale
