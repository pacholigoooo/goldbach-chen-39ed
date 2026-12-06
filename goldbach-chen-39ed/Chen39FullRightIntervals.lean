import Mathlib

namespace Chen39FullRightIntervals

open Finset
open scoped BigOperators

/-- An entire target/right interval pair fits into one fixed Chen block. -/
theorem common_block {S lo hi : ℕ} (hS : 2 ≤ S) (hlo : 6*S ≤ lo)
    (hh : lo ≤ hi) (hw : hi ≤ lo+2*S) :
    let N := (2*lo+hi)/4
    S ≤ N ∧ N < lo ∧ hi ≤ 2*N := by
  dsimp
  omega

/-- Distinct admissible rights give distinct natural left differences. -/
theorem short_left_count (right : Finset ℕ) (n cutoff : ℕ) :
    (right.filter fun q => q ≤ n ∧ n-q < cutoff).card ≤ cutoff := by
  apply le_trans _ (card_range cutoff).le
  apply card_le_card_of_injOn (fun q : ℕ => n-q)
  · intro q hq
    exact mem_range.mpr (mem_filter.mp hq).2.2
  · intro q hq r hr he
    have hqn := (mem_filter.mp hq).2.1
    have hrn := (mem_filter.mp hr).2.1
    change n-q = n-r at he
    omega

/-- For a fixed target, add the genuine counts from disjoint right intervals.
    Intervals below the local transfer threshold lose at most that threshold
    each, even if the true and rough right fibers have different supports. -/
theorem sum_right_intervals {ι : Type*} [DecidableEq ι] (cells : Finset ι)
    (label : ℕ → ι) (rough genuine : Finset ℕ) (threshold : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (assigned : ∀ q ∈ rough, label q ∈ cells)
    (rows : ∀ i ∈ cells, threshold ≤ (rough.filter fun q => label q = i).card →
      c * ((rough.filter fun q => label q = i).card : ℝ) ≤
        ((genuine.filter fun q => label q = i).card : ℝ)) :
    c * (rough.card : ℝ) ≤ (genuine.card : ℝ) + (cells.card : ℝ) * (c * threshold) := by
  let K (i : ι) : ℝ := (rough.filter fun q => label q = i).card
  let G (i : ι) : ℝ := (genuine.filter fun q => label q = i).card
  have hR : (rough.card : ℝ) = ∑ i ∈ cells, K i := by
    dsimp only [K]
    exact_mod_cast card_eq_sum_card_fiberwise (f := label) (s := rough) (t := cells) assigned
  have hG : (∑ i ∈ cells, G i) ≤ (genuine.card : ℝ) := by
    have h := (sum_card_fiberwise_eq_card_filter genuine cells label).trans_le
      (card_filter_le _ _)
    dsimp only [G]
    exact_mod_cast h
  have hrow (i : ι) (hi : i ∈ cells) : c * K i ≤ G i + c * threshold := by
    by_cases h : threshold ≤ (rough.filter fun q => label q = i).card
    · exact (rows i hi h).trans (le_add_of_nonneg_right (mul_nonneg hc (Nat.cast_nonneg _)))
    · have hsmall : K i ≤ (threshold : ℝ) := by
        dsimp only [K]
        exact_mod_cast (le_of_lt (Nat.lt_of_not_ge h))
      have hg : 0 ≤ G i := Nat.cast_nonneg _
      linarith [mul_le_mul_of_nonneg_left hsmall hc]
  calc
    c * (rough.card : ℝ) = ∑ i ∈ cells, c * K i := by rw [hR, mul_sum]
    _ ≤ ∑ i ∈ cells, (G i + c * threshold) := sum_le_sum hrow
    _ = (∑ i ∈ cells, G i) + (cells.card : ℝ) * (c * threshold) := by
      rw [sum_add_distrib]
      simp
    _ ≤ (genuine.card : ℝ) + (cells.card : ℝ) * (c * threshold) := by linarith only [hG]

#print axioms common_block
#print axioms short_left_count
#print axioms sum_right_intervals

end Chen39FullRightIntervals
