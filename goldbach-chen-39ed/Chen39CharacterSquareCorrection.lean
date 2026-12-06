import Mathlib

namespace Chen39CharacterSquareCorrection

noncomputable def score (trace traceOfSquare : ℂ) : ℂ :=
  1 - (trace ^ 2 - traceOfSquare) / 2

theorem prime_score : score 0 0 = 1 := by
  norm_num [score]

theorem semiprime_score (z w : ℂ) (hw : z * w = 1) :
    score (z + w) (z ^ 2 + w ^ 2) = 0 := by
  unfold score
  linear_combination -hw

/-- The shared-character collision and its two possible single-axis terms. -/
theorem uncorrected_product (x u y v : ℂ) :
    (1 - x ^ 2 / 2) * (1 - y ^ 2 / 2) =
      score x u * score y v - (score x u * v + score y v * u) / 2 + u * v / 4 := by
  unfold score
  ring

theorem masked_product {ι : Type*} (s : Finset ι) (weight a u b v i₀ i₆ : ι → ℂ)
    (h₀ : ∀ x ∈ s, score (a x) (u x) = i₀ x)
    (h₆ : ∀ x ∈ s, score (b x) (v x) = i₆ x) :
    (∑ x ∈ s, weight x * score (a x) (u x) * score (b x) (v x)) =
      ∑ x ∈ s, weight x * i₀ x * i₆ x := by
  apply Finset.sum_congr rfl
  intro x hx
  rw [h₀ x hx, h₆ x hx]

end Chen39CharacterSquareCorrection
