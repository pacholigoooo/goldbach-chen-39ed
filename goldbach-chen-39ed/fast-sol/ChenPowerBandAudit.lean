import Chen39CofactorCommonDensity

namespace ChenPowerBandAudit

open Filter

open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity

/-- Fourth-power log comparison at the same scale as the small-cofactor estimate. -/
theorem eventually_log_shift_pow_four_le :
    ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X,
      Real.log ((n + 8 : ℕ) : ℝ) ^ 4 ≤ (3 / 2 : ℝ) * Real.log (X : ℝ) ^ 4 := by
  filter_upwards [Chen39CofactorCommonDensity.eventually_log_near_X] with X hX n hn
  calc
    _ ≤ ((11 / 10 : ℝ) * Real.log (X : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg _) (hX n hn) _
    _ = (11 / 10 : ℝ) ^ 4 * Real.log (X : ℝ) ^ 4 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Real.log_natCast_nonneg _) _)

#print axioms eventually_log_shift_pow_four_le

end ChenPowerBandAudit
