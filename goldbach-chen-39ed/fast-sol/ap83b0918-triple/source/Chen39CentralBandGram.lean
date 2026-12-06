import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Chen39CentralBand

open Finset
open scoped symmDiff

theorem local_kernel_moments {p : ℝ} (hp : 2 < p) :
    (1/(p-2)) * (-1) + (1-1/(p-2)) * (1/(p-1)) =
      -2/((p-1)*(p-2)) ∧
    (1/(p-2)) * (-1)^2 + (1-1/(p-2)) * (1/(p-1))^2 =
      (p+1)/(p-1)^2 := by
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  constructor
  · field_simp [h₁,h₂]
    ring
  · field_simp [h₁,h₂]
    ring

private theorem symmetric_row_bound {α : Type*} (s : Finset α) (K : α → α → ℝ)
    {C : ℝ} (hSym : ∀ i ∈ s, ∀ j ∈ s, |K i j| = |K j i|)
    (hRow : ∀ i ∈ s, (∑ j ∈ s, |K i j|) ≤ C) (v : α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * v i * v j) ≤ C * ∑ i ∈ s, v i^2 := by
  have hsplit (i j : α) :
      |K i j| * ((v i^2+v j^2)/2) = (|K i j| * v i^2)/2 + (|K i j| * v j^2)/2 := by ring
  have hSwap :
      (∑ i ∈ s, ∑ j ∈ s, (|K i j| * v j^2)/2) =
        ∑ i ∈ s, ∑ j ∈ s, (|K i j| * v i^2)/2 := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hSym j hj i hi]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, |K i j| * ((v i^2+v j^2)/2) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have hv : |v i| * |v j| ≤ (v i^2+v j^2)/2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|),sq_abs (v i),sq_abs (v j)]
      calc
        _ ≤ |K i j * v i * v j| := le_abs_self _
        _ = |K i j| * (|v i| * |v j|) := by simp only [abs_mul,mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = (∑ i ∈ s, ∑ j ∈ s, (|K i j| * v i^2)/2) +
        (∑ i ∈ s, ∑ j ∈ s, (|K i j| * v j^2)/2) := by
      simp_rw [hsplit,sum_add_distrib]
    _ = ∑ i ∈ s, (∑ j ∈ s, |K i j|) * v i^2 := by
      rw [hSwap]
      simp_rw [div_eq_mul_inv,← Finset.sum_mul]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hRow i hi) (sq_nonneg _))

theorem twist_powerset_row {ι : Type*} [DecidableEq ι] (P s : Finset ι) (hs : s ⊆ P)
    (r : ι → ℝ) :
    (∑ t ∈ P.powerset, ∏ p ∈ s ∆ t, r p) = ∏ p ∈ P, (1+r p) := by
  have hMap (t : Finset ι) (ht : t ∈ P.powerset) : s ∆ t ∈ P.powerset :=
    mem_powerset.mpr (Finset.symmDiff_subset_union.trans (union_subset hs (mem_powerset.mp ht)))
  rw [prod_one_add]
  exact sum_bij' (fun t _ => s ∆ t) (fun t _ => s ∆ t) hMap hMap
    (fun t _ => symmDiff_symmDiff_cancel_left _ t)
    (fun t _ => symmDiff_symmDiff_cancel_left _ t) (fun _ _ => rfl)

/-- The finite matrix estimate after normalizing the local second factors. -/
theorem tensor_gram_bound {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (D : Finset (Finset ι)) (hD : D ⊆ P.powerset) (r : ι → ℝ) (v : Finset ι → ℝ) :
    (∑ s ∈ D, ∑ t ∈ D, (∏ p ∈ s ∆ t, r p)*v s*v t) ≤
      (∏ p ∈ P, (1+|r p|)) * ∑ s ∈ D, (v s)^2 := by
  apply symmetric_row_bound _ (fun s t => ∏ p ∈ s ∆ t, r p)
  · intro s _ t _
    rw [symmDiff_comm s t]
  · intro s hs
    simp_rw [Finset.abs_prod]
    exact (sum_le_sum_of_subset_of_nonneg hD (fun t _ _ => prod_nonneg (fun p _ => abs_nonneg _))).trans_eq
      (twist_powerset_row P s (mem_powerset.mp (hD hs)) (fun p => |r p|))

theorem wheel_factor {ι : Type*} [DecidableEq ι] (P : Finset ι) (r : ι → ℝ) :
    (∑ s ∈ P.powerset, ∏ p ∈ s, r p) = ∏ p ∈ P, (1+r p) :=
  (prod_one_add P).symm

#print axioms local_kernel_moments
#print axioms tensor_gram_bound
#print axioms wheel_factor

end Chen39CentralBand
