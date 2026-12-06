import Chen39RightFourierSupply

open Filter Finset Chen39OneDimensionalTransfer
open scoped Classical

namespace Review39Transfer

theorem literal_frozen :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → OneDimensionalSaving γ →
    ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧
    ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ))
      ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
      (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      Nat.Prime (x6 - x7 + (6 : ℕ)) ∧
      (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤
      x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  frozen_of_one_dimensional

#print axioms literal_frozen
#print axioms Chen39RightFourierSupply.supply_in_progression
#print axioms Chen39RightFourierSupply.square_supply

end Review39Transfer
