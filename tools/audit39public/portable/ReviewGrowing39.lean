import ChenRightWindowLogTwo

open Finset ChenRightWindowLogTwo
open scoped Classical

private def literalChen (p : ℕ) : Prop :=
  Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2

private def literalRight (n q : ℕ) : Prop :=
  ∃ p : ℕ, p + q = n ∧ literalChen p ∧ literalChen q ∧ literalChen (q + 6)

example (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ c * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) →
      q % 6 = 5 → literalChen q → literalChen (q + 6) →
      (X : ℝ) ^ (1 - ε) ≤
        (((Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
          n % 6 = 4 ∧ literalRight n q ∧ ∀ s < q, ¬ literalRight n s).card : ℝ) := by
  exact LeastGrowing.least_right_almost_linear ε hε

#print axioms ChenRightWindowLogTwo.LocalHits.positive_in_every_two_prime_class_local
#print axioms ChenRightWindowLogTwo.Least.trillion_minimum
#print axioms ChenRightWindowLogTwo.LeastPrimorial.least_right_logarithmic_range
#print axioms ChenRightWindowLogTwo.LeastSparse.least_right_sparse_log_sq
#print axioms ChenRightWindowLogTwo.GapSixUpper.gap_six_capacity
#print axioms ChenRightWindowLogTwo.LeastGrowing.sparse_modulus_cost
#print axioms ChenRightWindowLogTwo.LeastGrowing.least_right_almost_linear
