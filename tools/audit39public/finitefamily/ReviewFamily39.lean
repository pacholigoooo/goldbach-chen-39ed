import ChenFiniteShiftAmplification
import ChenSixLocalDensity

open Finset Sol39ChenObstruction
open scoped Classical

example :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Finset ℕ,
      (∀ q ∈ F, q % 6 = 5 ∧ (q.Prime ∧ (q + 2).primeFactorsList.length ≤ 2) ∧
        (q + 6).Prime ∧ (q + 6 + 2).primeFactorsList.length ≤ 2) →
      ∃ X₀ : ℕ, ∀ X ≥ X₀, c * (F.card : ℝ) * X / Real.log (X : ℝ) ^ 2 ≤
        ((RightWindowHits X).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := ChenFiniteShiftAmplification.finite_true_endpoints_log_sq
  exact ⟨c, hc, fun F hF => h F (fun q hq => hF q hq)⟩

#print axioms ChenFiniteShiftAmplification.finite_true_endpoints_log_sq
#print axioms ChenFiniteShiftAmplification.success_ratio_tendsto_atTop_of_infinite
#print axioms ChenSixLocalDensity.normalized_six_lower
#print axioms ChenSixLocalDensity.six_root_density
