import Chen39TrimmedCentral
import Chen39ForcedFiveBand

namespace Chen39HardTrimmedLowerScale

open Filter Finset Sol39Chen Chen39CofactorLowerTail Chen39MiddleCofactor
open Chen39HardPrimeWeight Chen39HardCentralScale Chen39TrimmedCentral
open ChenNearRightProductSquarefree
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg from Chen39SymmetricSquareSieve

private theorem endWeight_nonneg (S : Finset ℕ) (Y U : ℕ) : 0 ≤ endWeight S Y U :=
  sum_nonneg fun q _ => mul_nonneg
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 6))
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 8))

/-- At the lower threshold the trimmed central weight agrees with the
genuine prime contribution up to a uniformly small nonnegative error. -/
theorem eventually_hard_trimmed_error {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      let S := productSquarefreeAnchored X z n β
      0 ≤ centralWithoutFive X z n β - hardPrimeWeight S ∧
        centralWithoutFive X z n β - hardPrimeWeight S ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  let α : ℝ := min (β / 2) (1 / 16384)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  have hα₀ : α ≤ (1 / 16384 : ℝ) := min_le_right ..
  have hCutoff : α ≤ min (β / 2) (1 / 8192) :=
    le_min (min_le_left ..) (hα₀.trans (by norm_num))
  have hExp : 4129 * α < 1 / 2 := by linarith only [hα₀]
  filter_upwards [Chen39ForcedFiveBand.eventually_physical_hard_endWeight_le hβ hα hCutoff hExp hε,
    eventually_ge_atTop (120 : ℕ)] with X hEnds hX n hn hn5 z S
  rw [centralWithoutFive_eq_prime_add_ends hX hβ hCutoff, add_sub_cancel_left]
  exact ⟨endWeight_nonneg _ _ _, hEnds n hn hn5 z S Subset.rfl⟩

/-- A fixed positive lower bound at the new scale on a hard target
would yield an actual representation once the scale is large enough. -/
theorem eventually_failed_hard_trimmed_small {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      ¬ HasRepresentation n →
        centralWithoutFive X z n β ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  filter_upwards [eventually_hard_trimmed_error hβ hε, eventually_ge_atTop (120 : ℕ)]
    with X hError hX n hn hn5 z hf
  have hCutoff : (0 : ℝ) ≤ min (β / 2) (1 / 8192) := le_min (by positivity) (by norm_num)
  have hBound := (hError n hn hn5 z).2
  rwa [prime_weight_eq_zero_of_failure hX hβ hCutoff hf, sub_zero] at hBound

#print axioms eventually_hard_trimmed_error
#print axioms eventually_failed_hard_trimmed_small

end Chen39HardTrimmedLowerScale
