import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open scoped BigOperators

namespace Chen39Evening

/-- The available log capacity dominates twice the next log prime factor. -/
def prefixRoom : List ℝ → ℝ → Prop
  | [], _ => True
  | x :: xs, room => 2 * x ≤ room ∧ prefixRoom xs (room - x)

/-- Place each log prime factor in one of the two specified capacities. -/
def twoBins : List ℝ → ℝ → ℝ → Prop
  | [], _, _ => True
  | x :: xs, a, b =>
    (x ≤ a ∧ twoBins xs (a - x) b) ∨ (x ≤ b ∧ twoBins xs a (b - x))

theorem support_splits (xs : List ℝ) :
    ∀ room a b : ℝ, prefixRoom xs room → room ≤ a + b → twoBins xs a b := by
  induction xs with
  | nil => intros; trivial
  | cons x xs ih =>
    intro room a b hroom hab
    obtain ⟨hx, htail⟩ := hroom
    by_cases ha : x ≤ a
    · exact Or.inl ⟨ha, ih (room - x) (a - x) b htail (by linarith)⟩
    · exact Or.inr ⟨by linarith, ih (room - x) a (b - x) htail (by linarith)⟩

/-- On squarefree P₂ support the Möbius sign is minus on the prime part. -/
theorem twice_prime_mass {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (primeAt : ι → Prop) [DecidablePred primeAt] :
    (∑ i ∈ s, w i) - (∑ i ∈ s, if primeAt i then -(w i) else w i) =
      2 * (∑ i ∈ s, if primeAt i then w i else 0) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : primeAt i <;> simp [h, two_mul]

theorem prime_supply_of_one_sided {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (primeAt : ι → Prop) [DecidablePred primeAt] {b η M : ℝ}
    (hmass : b * M ≤ ∑ i ∈ s, w i)
    (hsign : (∑ i ∈ s, if primeAt i then -(w i) else w i) ≤ (b - η) * M) :
    η * M / 2 ≤ ∑ i ∈ s, if primeAt i then w i else 0 := by
  have heq := twice_prime_mass s w primeAt
  rw [sub_mul] at hsign
  linarith

/-- Remove the true intersection of the two high-factor companion events. -/
theorem joint_companion_support {old fee : ℝ} {v u j k : ℕ}
    (hle : old ≤ fee) (hsupport : 0 < old → v ≤ k ∧ u ≤ k)
    (hnew : 0 < old - (if j < v ∧ v ≤ k ∧ j < u ∧ u ≤ k then fee else 0)) :
    v ≤ k ∧ u ≤ k ∧ min v u ≤ j := by
  by_cases h : j < v ∧ v ≤ k ∧ j < u ∧ u ≤ k
  · simp [h] at hnew
    linarith
  · simp [h] at hnew
    obtain ⟨hv, hu⟩ := hsupport hnew
    exact ⟨hv, hu, by omega⟩

/-- The low-factor counts partition each individual witness, including ties. -/
theorem oriented_companion_counts (v u : ℕ) :
    (v ≤ u ∨ u + 1 ≤ v) ∧ ¬(v ≤ u ∧ u + 1 ≤ v) := by omega

#print axioms support_splits
#print axioms twice_prime_mass
#print axioms prime_supply_of_one_sided
#print axioms joint_companion_support
#print axioms oriented_companion_counts

end Chen39Evening
