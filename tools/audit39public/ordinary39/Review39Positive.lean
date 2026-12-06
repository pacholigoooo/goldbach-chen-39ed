import Chen39TrueRightProgressions
import Chen39CoveredRightTransfer
import Chen39SparseAPOriginal
import Chen39CofactorChenSquarefree
import Chen39PrimeCofactorDensity
import QuantRowsToJoint39WideWitness

namespace Review39Positive

open Finset
open scoped Classical

def SubmittedStatement : Prop :=
  ∃ (x₁ x₂ : ℝ), 0 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧
    ∃ x₃ : ℕ, ∀ x₄ : ℕ, x₃ ≤ x₄ →
      (↑{x₆ ∈ Icc (x₄+x₄/2+1) (2*x₄) | x₆%6=4 ∧ ¬∃ x₇ ∈ range (x₆+1),
        (x₇.Prime ∧ (x₇+2).primeFactorsList.length ≤ 2) ∧
        ((x₆-x₇).Prime ∧ (x₆-x₇+2).primeFactorsList.length ≤ 2) ∧
        (x₆-x₇+6).Prime ∧ (x₆-x₇+6+2).primeFactorsList.length ≤ 2}.card : ℝ) ≤
      x₂ * (x₄:ℝ) ^ (1-x₁)

theorem from_target_independent_progressions {η : ℝ} (h : 0 < η) (h' : η ≤ 1) :
    Chen39TrueRightProgressions.RightProgressionSupply η → SubmittedStatement :=
  Chen39TrueRightProgressions.frozen_of_right_progressions h h'

theorem from_physical_roughness {η : ℝ} (h : 0 < η) (h' : η ≤ 1) :
    Chen39TrueRightRoughTransfer.RoughTrueSupply η → SubmittedStatement :=
  Chen39TrueRightRoughTransfer.frozen_of_rough_true_supply h h'

theorem from_four_fourier_rows : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Chen39CoveredRightTransfer.CoveredSaving γ → SubmittedStatement :=
  Chen39CoveredRightTransfer.frozen_of_covered

#print axioms from_target_independent_progressions
#print axioms from_physical_roughness
#print axioms from_four_fourier_rows
#print axioms Chen39FourRowCover.minimal
#print axioms Chen39SparseAPOriginal.frozen_of_sparse_right_tests
#print axioms Chen39PrimeCofactorDensity.finite_euler
#print axioms Chen39CofactorChenSquarefree.squarefree_cofactor_chens_of_richert_supply
#print axioms QuantRowsToJoint39WideWheel.fixed_power_on_every_compatible_row

end Review39Positive
