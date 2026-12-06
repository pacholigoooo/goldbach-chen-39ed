import ChenNearRowCRT
import ChenSixRootDensity
import ChenNearRightMultiplicity

namespace ChenNearRowDensity

open Finset ChenNearRowCRT ChenNearRightMultiplicity
open scoped Classical

/-- Every target has a uniformly large set of distinct right classes. -/
theorem rightRows_log_six_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z n : ℕ,
      c * (rowModulus z : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 ≤ ((rightRows z n).card : ℝ) := by
  obtain ⟨C, hC, hProd⟩ := ChenSixRootDensity.six_root_nat_product_lower
  refine ⟨C / 150, by positivity, fun z n => ?_⟩
  calc
    _ = C * ((∏ ℓ ∈ largePrimes z, ℓ : ℕ) : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 := by
      unfold rowModulus
      push_cast
      ring
    _ ≤ ((∏ ℓ ∈ largePrimes z, (ℓ - 6) : ℕ) : ℝ) := hProd z
    _ ≤ _ := Nat.cast_le.mpr (product_le_rightRows z n)

def rowFiber (S : Finset ℕ) (z b : ℕ) : Finset ℕ :=
  S.filter (fun q => q % rowModulus z = b)

theorem row_fiber_card_sum_le (z n : ℕ) (S : Finset ℕ) :
    (∑ b ∈ rightRows z n, (rowFiber S z b).card) ≤ S.card := by
  have hDisjoint : ((rightRows z n : Finset ℕ) : Set ℕ).PairwiseDisjoint (rowFiber S z) := by
    intro b _ b' _ hne
    apply disjoint_left.mpr
    intro q hq hq'
    exact hne ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hq').2)
  rw [← card_biUnion hDisjoint]
  exact card_le_card (fun q hq => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp h).1)

/-- A uniform estimate `T / D` on all certified rows gives the same estimate
after summation with only six logarithms of the small-prime cutoff. -/
theorem card_ge_of_uniform_rows :
    ∃ c : ℝ, 0 < c ∧ ∀ (z n : ℕ) (S : Finset ℕ) (T : ℝ), 0 ≤ T →
      (∀ b ∈ rightRows z n, T / (rowModulus z : ℝ) ≤ ((rowFiber S z b).card : ℝ)) →
      c * T / Real.log ((z : ℝ) + 2) ^ 6 ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hCount⟩ := rightRows_log_six_lower
  refine ⟨c, hc, fun z n S T hT hRows => ?_⟩
  have hD : 0 < (rowModulus z : ℝ) := Nat.cast_pos.mpr (rowModulus_pos z)
  have hLog : 0 < Real.log ((z : ℝ) + 2) :=
    Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  calc
    _ = (c * (rowModulus z : ℝ) / Real.log ((z : ℝ) + 2) ^ 6) * (T / (rowModulus z : ℝ)) := by
      field_simp [hD.ne', hLog.ne']
    _ ≤ ((rightRows z n).card : ℝ) * (T / (rowModulus z : ℝ)) :=
      mul_le_mul_of_nonneg_right (hCount z n) (div_nonneg hT hD.le)
    _ = ∑ _b ∈ rightRows z n, T / (rowModulus z : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ rightRows z n, ((rowFiber S z b).card : ℝ) := sum_le_sum hRows
    _ ≤ _ := by exact_mod_cast row_fiber_card_sum_le z n S

theorem nearEndpoints_ge_of_uniform_rows :
    ∃ c : ℝ, 0 < c ∧ ∀ (z n : ℕ) (T : ℝ), 0 ≤ T →
      (∀ b ∈ rightRows z n, T / (rowModulus z : ℝ) ≤ ((rowFiber (nearEndpoints z n) z b).card : ℝ)) →
      c * T / Real.log ((z : ℝ) + 2) ^ 6 ≤ ((nearEndpoints z n).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := card_ge_of_uniform_rows
  exact ⟨c, hc, fun z n => h z n (nearEndpoints z n)⟩

end ChenNearRowDensity
