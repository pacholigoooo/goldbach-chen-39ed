import Mathlib

open Finset
open scoped BigOperators

namespace Chen39HardCoreReuse

/-- Two different targets sharing the projected right prime have only three
    possible differences between their genuine left endpoints. -/
theorem three_left_differences {p q p' q' u h : ℤ}
    (hq : q = 5*u - 8 ∨ q = 5*u - 2)
    (hq' : q' = 5*u - 8 ∨ q' = 5*u - 2)
    (hn : p'+q' = p+q+1050*h) :
    p'-p = 1050*h ∨ p'-p = 1050*h-6 ∨ p'-p = 1050*h+6 := by
  rcases hq with hq | hq <;> rcases hq' with hq' | hq' <;> omega

theorem no_four_root_degeneracy {d h : ℤ} (hh : h ≠ 0)
    (hd : d = 1050*h ∨ d = 1050*h-6 ∨ d = 1050*h+6) :
    d ≠ 0 ∧ d ≠ 2 ∧ d ≠ -2 := by
  rcases hd with hd | hd | hd <;> omega

/-- Cross pairs inside a physical rectangle still meet the original window
    with the exact floor at its lower endpoint. -/
theorem whole_rectangle {X p₀ q₀ p q : ℤ} (hX : 0 < X)
    (hlo : 13*X ≤ 8*(p₀+q₀)) (hhi : 8*(p₀+q₀) ≤ 15*X)
    (hp₁ : -X ≤ 100*(p-p₀)) (hp₂ : 100*(p-p₀) ≤ X)
    (hq₁ : -X ≤ 100*(q-q₀)) (hq₂ : 100*(q-q₀) ≤ X) :
    X + X/2 < p+q ∧ p+q ≤ 2*X := by
  omega

theorem same_hard_row {p₀ q₀ p q : ℤ} (h : (p₀+q₀)%1050 = 16)
    (hp : p%1050 = p₀%1050) (hq : q%1050 = q₀%1050) :
    (p+q)%1050 = 16 := by
  omega

/-- From a bounded total capacity recover the mass of labels where the real
    counting function realizes a specified fraction of that capacity. -/
theorem popular_label_mass {ι : Type*} (S : Finset ι) (v w : ι → ℝ)
    (c C : ℝ) (hc : 0 ≤ c) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hcap : ∀ i ∈ S, v i ≤ C*w i) :
    ∑ i ∈ S, v i ≤ c*(∑ i ∈ S, w i) + C*(∑ i ∈ S.filter (fun i => c*w i ≤ v i), w i) := by
  classical
  rw [mul_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : c*w i ≤ v i
  · simp only [h, ite_true]
    exact (hcap i hi).trans (le_add_of_nonneg_left (mul_nonneg hc (hw i hi)))
  · simp only [h, ite_false, add_zero]
    exact le_of_lt (lt_of_not_ge h)

/-- Abstract shifted-degree estimate for the two-coordinate deletion. The
    norm input is (j+1) bⱼ ≤ ρ²aⱼ₊₁ and λwⱼ=(j+1)wⱼ₊₁. -/
theorem deletion_trace {k : ℕ} (a b w : ℕ → ℝ) (intensity rsq : ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : 0 ≤ a 0) (hr : 0 ≤ rsq)
    (hend : a (k+1) = 0)
    (hweight : ∀ j, intensity*w j = (j+1:ℕ)*w (j+1))
    (hbound : ∀ j ∈ range (k+1), (j+1:ℕ)*b j ≤ rsq*a (j+1)) :
    intensity*(∑ j ∈ range (k+1), w j*b j) ≤
      rsq*(∑ j ∈ range (k+1), w j*a j) := by
  have one (j : ℕ) (hj : j ∈ range (k+1)) :
      intensity*(w j*b j) ≤ rsq*(w (j+1)*a (j+1)) := by
    calc
      _ = w (j+1)*((j+1:ℕ)*b j) := by rw [← mul_assoc, hweight]; ring
      _ ≤ w (j+1)*(rsq*a (j+1)) := mul_le_mul_of_nonneg_left (hbound j hj) (hw _)
      _ = _ := by ring
  have edge := Finset.sum_range_succ' (fun j => w j*a j) (k+1)
  rw [Finset.sum_range_succ, hend, mul_zero, add_zero] at edge
  have shifted : (∑ j ∈ range (k+1), w (j+1)*a (j+1)) ≤ ∑ j ∈ range (k+1), w j*a j := by
    linarith [mul_nonneg (hw 0) ha]
  calc
    _ ≤ ∑ j ∈ range (k+1), rsq*(w (j+1)*a (j+1)) := by rw [mul_sum]; exact sum_le_sum one
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left shifted hr

/-- Double counting the right endpoints which are new in a dyadic window. -/
theorem weighted_incidence {ι κ : Type*} (rows : Finset ι) (items : Finset κ)
    (newAt : ι → κ → Prop) [∀ i q, Decidable (newAt i q)]
    (w : κ → ℝ) (R : ℕ) (hw : ∀ q ∈ items, 0 ≤ w q)
    (hcard : ∀ q ∈ items, (rows.filter (fun i => newAt i q)).card ≤ R) :
    (∑ i ∈ rows, ∑ q ∈ items.filter (newAt i), w q) ≤
      R*(∑ q ∈ items, w q) := by
  classical
  calc
    _ = ∑ i ∈ rows, ∑ q ∈ items, if newAt i q then w q else 0 := by
      apply sum_congr rfl; intro i _; rw [sum_filter]
    _ = ∑ q ∈ items, ∑ i ∈ rows, if newAt i q then w q else 0 := sum_comm
    _ ≤ ∑ q ∈ items, (R:ℝ)*w q := by
      apply sum_le_sum
      intro q hq
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard q hq)) (hw q hq)
    _ = _ := (mul_sum ..).symm

/-- A nonuniform kernel may contain the individual root slots and the pairs. -/
theorem mixed_trace_triangle {E : Type*} [NormedAddCommGroup E]
    (main single both : E) (m a b : ℝ) (hm : m ≤ ‖main‖)
    (ha : ‖single‖ ≤ a) (hb : ‖both‖ ≤ b) :
    max 0 (m-a-b) ≤ ‖main+single+both‖ := by
  apply max_le (norm_nonneg _) _
  have h₁ := norm_sub_le (main+single+both) both
  have h₂ := norm_sub_le (main+single) single
  simp only [add_sub_cancel_right] at h₁ h₂
  linarith

end Chen39HardCoreReuse

#print axioms Chen39HardCoreReuse.three_left_differences
#print axioms Chen39HardCoreReuse.no_four_root_degeneracy
#print axioms Chen39HardCoreReuse.whole_rectangle
#print axioms Chen39HardCoreReuse.same_hard_row
#print axioms Chen39HardCoreReuse.popular_label_mass
#print axioms Chen39HardCoreReuse.deletion_trace
#print axioms Chen39HardCoreReuse.weighted_incidence
#print axioms Chen39HardCoreReuse.mixed_trace_triangle
