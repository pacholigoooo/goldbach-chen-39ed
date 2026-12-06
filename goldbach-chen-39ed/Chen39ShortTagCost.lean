import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Chen39ShortTagCost

/-- Each of the non-largest slots in a list of at least three prime factors is short. -/
theorem short_with_two_other_factors {r s A : ℕ} (hr : 0 < r) (hrs : r ≤ s)
    (hA : 1 < A) : r*r < r*s*A := by
  calc
    r*r ≤ r*s := Nat.mul_le_mul_left _ hrs
    _ < r*s*A := by
      simpa using Nat.mul_lt_mul_of_pos_left hA (Nat.mul_pos hr (lt_of_lt_of_le hr hrs))

/-- In a three-prime product either the largest prime or its complementary
semiprime lies strictly below the square root. This includes repeated primes. -/
theorem third_slot_or_pair {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    c*c < a*b*c ∨ (a*b)*(a*b) < a*b*c := by
  have hne : c ≠ a*b := fun he => Nat.not_prime_mul ha.ne_one hb.ne_one (he ▸ hc)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Nat.mul_lt_mul_of_pos_right h hc.pos)
  · exact Or.inr (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos ha.pos hb.pos))

/-- Six times the companion charge. A tested proper prime factor pays its
forced unit before the charge is applied. -/
def debit (tag : Bool) (D : ℕ) : ℕ := if tag then 3*(D-1) else 2*D

theorem debit_gap (tag : Bool) {D : ℕ} (h : D ≠ 2) :
    (D ≤ 1 → debit tag D ≤ 2) ∧ (1 < D → 6 ≤ debit tag D) := by
  cases tag <;> simp only [debit, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- On an actual A or B branch the four prime-slot costs sum to K.
The two remaining companion costs have the gap 1 to 3. -/
theorem branch_test (k l r : ℕ) (leftTag rightTag : Bool) (hl : l ≠ 2) (hr : r ≠ 2) :
    6*k + debit leftTag l + debit rightTag r < 6 ↔ k = 0 ∧ l ≤ 1 ∧ r ≤ 1 := by
  obtain ⟨hlgood, hlbad⟩ := debit_gap leftTag hl
  obtain ⟨hrgood, hrbad⟩ := debit_gap rightTag hr
  omega

#print axioms short_with_two_other_factors
#print axioms third_slot_or_pair
#print axioms branch_test

/-- The two complementary companion scores coincide at two thirds only when
the larger prime would be the square of the smaller one. -/
theorem two_scores {x : ℝ} (hx : x ≠ 1/3) : 2/3 < max (1-x) (2*x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

theorem unequal_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : p*p ≠ q := by
  intro h
  exact Nat.not_prime_mul hp.ne_one hp.ne_one (h ▸ hq)

theorem six_scores_one_bad (f : Fin 6 → ℝ) (hf : ∀ i, f i ≤ 1)
    (j : Fin 6) (hj : f j ≤ 0) : ∑ i, f i ≤ 5 := by
  calc
    ∑ i, f i ≤ ∑ i : Fin 6, if i = j then (0 : ℝ) else 1 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · simpa only [h] using hj
      · exact hf i
    _ = 5 := by fin_cases j <;> norm_num [Fin.sum_univ_succ]

#print axioms two_scores
#print axioms unequal_cube
#print axioms six_scores_one_bad

/-- The logarithmic mass of short prime slots is either at most a half, or one.
This quadratic has uniformly small cost over the entire first interval. -/
theorem quadratic_good {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1/2) :
    0 ≤ ((4*s-1)/3)^2 ∧ ((4*s-1)/3)^2 ≤ 1/9 := by
  constructor
  · positivity
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- At the three interpolation nodes a nonnegative quadratic cannot have
maximal cost smaller than one ninth if it costs one at s=1. -/
theorem quadratic_optimal {a b c v : ℝ} (h : a+b+c = 1)
    (h0 : c ≤ v) (h1 : 0 ≤ a/16+b/4+c) (h2 : a/4+b/2+c ≤ v) :
    1/9 ≤ v := by linarith

#print axioms quadratic_good
#print axioms quadratic_optimal

end Chen39ShortTagCost
