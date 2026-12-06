import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Chen39NegativeTailShape

open Finset

/-- A taper confined to the upper end of the logarithmic cutoff leaves the
medium three-factor sector strictly negative. -/
theorem near_cutoff_medium_three {a b c t : ℝ}
    (ha : 52/100 ≤ a) (ha' : a ≤ 55/100)
    (hb : 52/100 ≤ b) (hb' : b ≤ 55/100)
    (hc : 52/100 ≤ c) (hc' : c ≤ 55/100)
    (ht : 99/100 ≤ t) (ht' : t ≤ 1) :
    t - max (t-a) 0 - max (t-b) 0 - max (t-c) 0 +
      max (t-a-b) 0 + max (t-a-c) 0 + max (t-b-c) 0 -
      max (t-a-b-c) 0 ≤ -(33/100 : ℝ) := by
  rw [max_eq_left (show 0 ≤ t-a by linarith),max_eq_left (show 0 ≤ t-b by linarith),
    max_eq_left (show 0 ≤ t-c by linarith),max_eq_right (show t-a-b ≤ 0 by linarith),
    max_eq_right (show t-a-c ≤ 0 by linarith),max_eq_right (show t-b-c ≤ 0 by linarith),
    max_eq_right (show t-a-b-c ≤ 0 by linarith)]
  linarith

theorem weighted_nonnegative_comparison {α : Type*} (s : Finset α) (b k f : α → ℝ)
    (hb : ∀ u ∈ s, 0 ≤ b u) (hf : ∀ u ∈ s, 0 ≤ f u) :
    (∑ u ∈ s, b u * max (-k u) 0) ≤ ∑ u ∈ s, b u * |k u - f u| := by
  apply sum_le_sum
  intro u hu
  apply mul_le_mul_of_nonneg_left _ (hb u hu)
  apply max_le_iff.mpr
  have h := le_abs_self (f u-k u)
  rw [abs_sub_comm] at h
  exact ⟨by linarith [hf u hu],abs_nonneg _⟩

theorem nonnegative_euler_taper {α : Type*} (s : Finset α) (r w : α → ℝ)
    (hr : ∀ p ∈ s, -1 ≤ r p) (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ 1) :
    0 ≤ ∏ p ∈ s, (1+w p*r p) := by
  apply prod_nonneg
  intro p hp
  have h := mul_le_mul_of_nonneg_left (hr p hp) (hw p hp).1
  linarith [(hw p hp).2]

#print axioms near_cutoff_medium_three
#print axioms weighted_nonnegative_comparison
#print axioms nonnegative_euler_taper

end Chen39NegativeTailShape
