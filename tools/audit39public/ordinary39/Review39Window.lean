import Chen39AdjustedConvolution
import Chen39HardModelObstruction
import QuantRowsToJoint39OmegaSquarefree
import Chen39RightProjectionUpper

open Filter Finset Chen39CofactorModel Chen39AdjustedConvolution
open scoped Classical Topology

namespace Review39Window

theorem literal_frozen {z : ℕ → ℕ} {β κ c J η C : ℝ}
    (hk : 0 < κ) (hk' : κ < 1) (hη : 0 < η) (hC : 0 < C)
    (h : ∀ᶠ X : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
      Calibrated (Chen39CofactorModel.box X) β κ c J ν m u v ∧
      ((low X (z X) β κ m v).card : ℝ) ≤ C*(X:ℝ)^(1-η)) : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x6 - x7 + (6 : ℕ)) ∧ (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  frozen_of_corrected_model hk hk' hη hC h

#check ChenSquareSample.SieveFourier.remove_presieved_logprime_explicit39
#print axioms QuantRowsToJoint39OmegaSquarefree.original_rank_log_joint_full_squarefree_count
#print axioms Chen39RightProjectionUpper.right_supply_order
#print axioms Chen39HardModelObstruction.not_model_lower_tail
#print axioms Chen39FiveAdjustedWeight.mass_comparison
#print axioms Chen39AdjustedConvolution.high_failed_card
#print axioms literal_frozen

end Review39Window
