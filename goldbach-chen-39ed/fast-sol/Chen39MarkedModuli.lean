import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Different labelled sieve terms can have the same combined modulus.
The divisor power below pays for those coincidences after absolute values. -/

namespace Chen39MarkedModuli

open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

private theorem fiber_card_le (A : Finset α) (d : α → ℕ) {k m : ℕ}
    (f : α → Fin k → ℕ) (hInj : Set.InjOn f (A : Set α)) (hm : 0 < m)
    (hDvd : ∀ x ∈ A, ∀ i, f x i ∣ d x) :
    (A.filter (fun x => d x = m)).card ≤ m.divisors.card ^ k := by
  let F := A.filter (fun x => d x = m)
  have hSub : F.image f ⊆ Fintype.piFinset (fun _ : Fin k => m.divisors) := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    have hx' := mem_filter.mp hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Nat.mem_divisors.mpr ⟨hx'.2 ▸ hDvd x hx'.1 i, hm.ne'⟩
  have hf : Set.InjOn f (F : Set α) := hInj.mono (fun _ hx => (mem_filter.mp hx).1)
  calc
    F.card = (F.image f).card := (card_image_of_injOn hf).symm
    _ ≤ _ := (card_le_card hSub).trans_eq (by simp [Fintype.card_piFinset])

/-- The same row can contain a low divisor, multiple labelled high divisors
and explicit marked primes. Only the fact that each component divides the
actual modulus is needed. -/
theorem abs_sum_marked_errors_le (A : Finset α) (G : Finset ℕ) (d : α → ℕ) {k : ℕ}
    (f : α → Fin k → ℕ) (hInj : Set.InjOn f (A : Set α))
    (hRange : ∀ x ∈ A, d x ∈ G) (hPos : ∀ m ∈ G, 0 < m)
    (hDvd : ∀ x ∈ A, ∀ i, f x i ∣ d x)
    (weight err : α → ℝ) (C E : ℕ → ℝ)
    (hC : ∀ m ∈ G, 0 ≤ C m) (hE : ∀ m ∈ G, 0 ≤ E m)
    (hWeight : ∀ x ∈ A, |weight x| ≤ C (d x))
    (hErr : ∀ x ∈ A, |err x| ≤ E (d x)) :
    |∑ x ∈ A, weight x * err x| ≤ ∑ m ∈ G, (m.divisors.card : ℝ)^k * (C m * E m) := by
  calc
    _ ≤ ∑ x ∈ A, |weight x * err x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ A, C (d x) * E (d x) := by
      apply sum_le_sum
      intro x hx
      rw [abs_mul]
      exact mul_le_mul (hWeight x hx) (hErr x hx) (abs_nonneg _) (hC _ (hRange x hx))
    _ = ∑ m ∈ G, ((A.filter (fun x => d x = m)).card : ℝ) * (C m * E m) := by
      rw [← sum_fiberwise_of_maps_to (g := d) hRange]
      apply sum_congr rfl
      intro m _
      calc
        _ = ∑ _x ∈ A.filter (fun x => d x = m), C m * E m := by
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      have h := fiber_card_le A d f hInj (hPos m hm) hDvd
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (mul_nonneg (hC m hm) (hE m hm))

#print axioms abs_sum_marked_errors_le

end
end Chen39MarkedModuli
