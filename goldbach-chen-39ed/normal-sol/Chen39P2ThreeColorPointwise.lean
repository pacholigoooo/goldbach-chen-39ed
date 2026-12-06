import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The three high bands and the common low-block correction for 39ed. -/

namespace Chen39P2ThreeColorPointwise

noncomputable section

def vectorLower (l₁ l₂ l₃ u₁ u₂ u₃ : ℝ) : ℝ :=
  l₁ * u₂ * u₃ + u₁ * l₂ * u₃ + u₁ * u₂ * l₃ - 2 * (u₁ * u₂ * u₃)

theorem vectorLower_le_product {x₁ x₂ x₃ l₁ l₂ l₃ u₁ u₂ u₃ : ℝ}
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hl₁ : l₁ ≤ x₁) (hl₂ : l₂ ≤ x₂) (hl₃ : l₃ ≤ x₃)
    (hu₁ : x₁ ≤ u₁) (hu₂ : x₂ ≤ u₂) (hu₃ : x₃ ≤ u₃)
    (hu₃₀ : 0 ≤ u₃) :
    vectorLower l₁ l₂ l₃ u₁ u₂ u₃ ≤ x₁ * x₂ * x₃ := by
  have hu₁₀ : 0 ≤ u₁ := hx₁.trans hu₁
  have hu₂₀ : 0 ≤ u₂ := hx₂.trans hu₂
  have h₁ : (u₁ - x₁) * u₂ * u₃ ≤ (u₁ - l₁) * u₂ * u₃ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hl₁ _) hu₂₀) hu₃₀
  have h₂ : x₁ * (u₂ - x₂) * u₃ ≤ u₁ * (u₂ - l₂) * u₃ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hu₁ (sub_le_sub_left hl₂ _) (sub_nonneg.mpr hu₂) hu₁₀) hu₃₀
  have h₃ : x₁ * x₂ * (u₃ - x₃) ≤ u₁ * u₂ * (u₃ - l₃) :=
    mul_le_mul (mul_le_mul hu₁ hu₂ hx₂ hu₁₀)
      (sub_le_sub_left hl₃ _) (sub_nonneg.mpr hu₃) (mul_nonneg hu₁₀ hu₂₀)
  calc
    _ = u₁ * u₂ * u₃ - ((u₁ - l₁) * u₂ * u₃ + u₁ * (u₂ - l₂) * u₃ +
          u₁ * u₂ * (u₃ - l₃)) := by unfold vectorLower; ring
    _ ≤ u₁ * u₂ * u₃ - ((u₁ - x₁) * u₂ * u₃ + x₁ * (u₂ - x₂) * u₃ +
          x₁ * x₂ * (u₃ - x₃)) := by linarith only [h₁, h₂, h₃]
    _ = _ := by ring

/-- Every debit may keep the same upper low weight. The displayed low gap
is paid once against the entire product of the three high upper weights. -/
theorem common_low_corrected_lower {x₁ x₂ x₃ l₁ l₂ l₃ u₁ u₂ u₃ al a au : ℝ}
    (ha₀ : 0 ≤ a) (hla : al ≤ a) (hua : a ≤ au)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    (hl₁ : l₁ ≤ x₁) (hl₂ : l₂ ≤ x₂) (hl₃ : l₃ ≤ x₃)
    (hu₁ : x₁ ≤ u₁) (hu₂ : x₂ ≤ u₂) (hu₃ : x₃ ≤ u₃) :
    au * vectorLower l₁ l₂ l₃ u₁ u₂ u₃ - (au - al) * (u₁ * u₂ * u₃) ≤
      a * (x₁ * x₂ * x₃) := by
  have hu₁₀ := hx₁.trans hu₁
  have hu₂₀ := hx₂.trans hu₂
  have hu₃₀ := hx₃.trans hu₃
  have hvec := vectorLower_le_product hx₁ hx₂ hl₁ hl₂ hl₃ hu₁ hu₂ hu₃ hu₃₀
  have hprod : x₁ * x₂ * x₃ ≤ u₁ * u₂ * u₃ :=
    mul_le_mul (mul_le_mul hu₁ hu₂ hx₂ hu₁₀) hu₃ hx₃ (mul_nonneg hu₁₀ hu₂₀)
  calc
    _ ≤ au * (x₁ * x₂ * x₃) - (au - a) * (x₁ * x₂ * x₃) :=
      sub_le_sub (mul_le_mul_of_nonneg_left hvec (ha₀.trans hua))
        (mul_le_mul (sub_le_sub_left hla _) hprod (by positivity)
          (sub_nonneg.mpr (hla.trans hua)))
    _ = _ := by ring

/-- The pointwise affine minorant behind the two-Dickman Jensen step. -/
theorem positive_part_sq_tangent (x m : ℝ) (hm : 0 ≤ m) :
    m ^ 2 + 2 * m * (x - m) ≤ max x 0 ^ 2 := by
  have hg : 0 ≤ 2 * m := by positivity
  have h := mul_le_mul_of_nonneg_left (le_max_left x 0) hg
  nlinarith only [h, sq_nonneg (max x 0 - m)]

#print axioms common_low_corrected_lower
#print axioms positive_part_sq_tangent

end
end Chen39P2ThreeColorPointwise
