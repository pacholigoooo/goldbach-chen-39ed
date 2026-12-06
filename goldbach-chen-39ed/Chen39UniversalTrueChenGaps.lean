import Mathlib

open Finset
open scoped BigOperators

namespace Chen39CommonChenReturns

/-- Total coincidences of any finite family of translates. In the application
the ambient finite type is the product of the residue circles, and every
permutation translates all coordinates by the same amount. -/
theorem common_return_mass {α ι : Type*} [Fintype α] (s : Finset ι)
    (u : ι → Equiv.Perm α) (w : α → ℝ) :
    ((s.card : ℝ) * ∑ x, w x)^2 ≤
      Fintype.card α * (∑ i ∈ s, ∑ j ∈ s, ∑ x, w (u i x) * w (u j x)) := by
  classical
  let visits : α → ℝ := fun x => ∑ i ∈ s, w (u i x)
  have mass : (∑ x, visits x) = (s.card : ℝ) * ∑ x, w x := by
    dsimp only [visits]
    rw [sum_comm]
    simp only [Equiv.sum_comp, sum_const, nsmul_eq_mul]
  have pairs :
      (∑ x, (visits x)^2) = ∑ i ∈ s, ∑ j ∈ s, ∑ x, w (u i x) * w (u j x) := by
    simp only [visits, pow_two, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset α)) (f := visits)
  simpa only [mass, pairs, card_univ] using h

/-- The exact price for including the same shift twice when the weights
are indicators. It depends on the number of products of points, rather
than on the total mass of all pairs. -/
theorem diagonal_mass {α ι : Type*} [Fintype α] (s : Finset ι)
    (u : ι → Equiv.Perm α) (w : α → ℝ) (hw : ∀ x, w x * w x = w x) :
    (∑ i ∈ s, ∑ x, w (u i x) * w (u i x)) = (s.card : ℝ) * ∑ x, w x := by
  classical
  simp only [hw, Equiv.sum_comp, sum_const, nsmul_eq_mul]

#print axioms common_return_mass
#print axioms diagonal_mass

end Chen39CommonChenReturns

