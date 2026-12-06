import Chen39HyperbolaWeights
import ChenNearRightSquarefreeLogCount
import QuantRowsToJoint39FourMoment
import Chen39SymmetricSquareSieve
import ChenNearRightProductSquarefree
import Chen39CofactorLowerTail
import Chen39SignedFourier
import Chen39SeparatedCofactor
import Chen39CofactorCommonDensity

open ArithmeticFunction Finset Chen39HyperbolaWeights
open scoped Classical

namespace ReviewHyperbolaSquarefree39

theorem online_statement (h : TripleLowerTail) : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x6 - x7 + (6 : ℕ)) ∧ (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  frozen_of_triple_lower_tail h

/-- The local scalar is zero unless the natural factor list, with repeated
primes, has length one or two. The input is the literal factor list. -/
theorem literal_half_weight (t : ℕ) (ht : 1 < t) :
    0 < ((if t.Prime then vonMangoldt t else 0) * Real.log t +
      ∑ a ∈ t.divisors.filter (fun a => a.Prime ∧ a ≤ t / a),
        vonMangoldt a * (if (t / a).Prime then vonMangoldt (t / a) else 0)) ↔
      t.primeFactorsList.length ≤ 2 := exact_hyperbola_pos_iff ht

theorem actual_squarefree_shifts {X z n q : ℕ} {β : ℝ}
    (hq : q ∈ ChenNearRightSquarefreeLogCount.squarefreeAnchored X z n β) :
    Squarefree (q + 6) ∧ Squarefree (q + 8) :=
  ⟨(mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2.2⟩

#print axioms online_statement
#print axioms literal_half_weight
#print axioms actual_squarefree_shifts
#print axioms Chen39HyperbolaWeights.triple_mass_error
#print axioms ChenNearRightSquarefreeLogCount.near_pairs_logarithmic_squarefree
#print axioms QuantRowsToJoint39FourMoment.physical_right_slice_moment

theorem online_statement_symmetric (h : Chen39SymmetricSquareSieve.SiftedLowerTail) : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x6 - x7 + (6 : ℕ)) ∧ (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  Chen39SymmetricSquareSieve.frozen_of_sifted_lower_tail h

theorem explicit_product {X z n q : ℕ} {β : ℝ}
    (hq : q ∈ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β) :
    Squarefree (((n - q) * (n - q + 2)) * ((q * (q + 2)) * ((q + 6) * (q + 8)))) :=
  (mem_filter.mp hq).2

/-- At this target the only true right endpoint has q+2 equal to a prime square. -/
theorem witness226 :
    (Finset.range 227).filter (fun q => Sol39Chen.ChenPrime (226 - q) ∧
      Sol39Chen.ChenPrime q ∧ Sol39Chen.ChenPrime (q + 6)) = {47} := by
  decide +kernel

theorem witness226_square : ¬Squarefree (47 + 2 : ℕ) := by decide +kernel

#print axioms online_statement_symmetric
#print axioms explicit_product
#print axioms ChenNearRightProductSquarefree.near_pairs_logarithmic_product_squarefree
#print axioms witness226
#print axioms witness226_square

theorem online_statement_remaining {β ξ ε : ℝ} {z : ℕ → ℕ} (hβ : 0 < β)
    (hξ : 0 < ξ) (hξ' : ξ ≤ min (β / 2) (1 / 8192)) (hε : 0 < ε)
    (h : Chen39CofactorLowerTail.RemainingLowerTail z β ε) : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x6 - x7 + (6 : ℕ)) ∧ (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  Chen39CofactorLowerTail.frozen_of_remaining_lower_tail hβ hξ hξ' hε h

#print axioms online_statement_remaining
#print axioms Chen39SmallCofactorEstimate.eventually_physical_small_composites
#print axioms Chen39SmallCofactorCandidates.near_pairs_logarithmic_physical_candidates

theorem online_statement_separated {β ε : ℝ} {z : ℕ → ℕ} (hβ : 0 < β) (hβ' : β ≤ 2)
    (hε : 0 < ε) (h : Chen39SeparatedCofactor.ConvolutionLowerTail z β ε) : ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x6 - x7 + (6 : ℕ)) ∧ (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) :=
  Chen39SeparatedCofactor.frozen_of_convolution_lower_tail hβ hβ' hε h

#print axioms online_statement_separated
#print axioms Chen39MiddleCofactor.failure_central_small
#print axioms Chen39SeparatedCofactor.eventually_cross_charge
#print axioms Chen39CofactorCommonDensity.eventually_smallCompositeWeight_common_density

end ReviewHyperbolaSquarefree39
