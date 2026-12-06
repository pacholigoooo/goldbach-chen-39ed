import Mathlib.Tactic

namespace Chen39ShortConductor

/-- Combining a first moment and a mean square at conductor exponent r. -/
theorem hybridExponent {r s u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hgap : 3 * s < 2 * (1 + r)) :
    min (3 * s * u / (1 + u) - r) (3 * s * u / (1 + u) / 2) < u := by
  rcases hu.eq_or_lt with hzero | hpos
  · subst u
    exact lt_of_le_of_lt (min_le_left _ _) (by simp [hr])
  have hden : 0 < 1 + u := by linarith
  have hstrict := mul_lt_mul_of_pos_right hgap hpos
  by_cases hle : u ≤ r
  · apply lt_of_le_of_lt (min_le_left _ _)
    apply (sub_lt_iff_lt_add).2
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hu1)]
  · apply lt_of_le_of_lt (min_le_right _ _)
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge hle))]

/-- A right-hand source interval serves all translations between zero and s. -/
theorem rightCommon {y s p q : ℤ} (hp : y < p) (hp' : p ≤ y + s)
    (hq : 0 ≤ q) (hq' : q ≤ s) : y < p + q ∧ p + q ≤ y + 2 * s := by
  omega

/-- The same simultaneous conclusion when the larger target side is on the left. -/
theorem leftCommon {y s p q : ℤ} (hp : y - 2 * s < p) (hp' : p ≤ y - s)
    (hq : 0 ≤ q) (hq' : q ≤ s) : y - 2 * s < p + q ∧ p + q ≤ y := by
  omega

#print axioms hybridExponent
#print axioms rightCommon
#print axioms leftCommon

end Chen39ShortConductor
