import Mathlib

namespace Chen39FourFactorSwitch

noncomputable section

open Finset

/-- Take the five smallest logarithmic factor sizes of a squarefree rough point. -/
theorem two_marks_among_five {a b c d e η g : ℝ}
    (hmin : η ≤ a) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e)
    (hsum : a + b + c + d + e ≤ 1) (hcut : 1 < η + 4*g) : b < g := by
  linarith

def markWeight (m : ℕ) : ℝ := 1 - (m : ℝ) / 2

def twoFactorWeight (k m : ℕ) : ℝ := if k ≤ 2 then max 0 (markWeight m) else 0

def switchCost (degree k m : ℕ) : ℝ := if k = degree then max 0 (markWeight m) else 0

theorem pointwise_switch (k m : ℕ) (hm : 5 ≤ k → 2 ≤ m) :
    markWeight m ≤ twoFactorWeight k m + switchCost 3 k m + switchCost 4 k m := by
  by_cases h : k ≤ 2
  · simp [twoFactorWeight, switchCost, h, show k ≠ 3 by omega, show k ≠ 4 by omega]
  by_cases h3 : k = 3
  · simp [twoFactorWeight, switchCost, h3]
  by_cases h4 : k = 4
  · simp [twoFactorWeight, switchCost, h4]
  have ht : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm (by omega)
  simp only [twoFactorWeight, switchCost, h, h3, h4, ite_false, add_zero]
  unfold markWeight
  linarith

/-- Sum on the actual right points already passing all the other tests. -/
theorem sum_switch {ι : Type*} (S : Finset ι) (k m : ι → ℕ)
    (hm : ∀ i ∈ S, 5 ≤ k i → 2 ≤ m i) :
    (∑ i ∈ S, markWeight (m i)) - (∑ i ∈ S, switchCost 3 (k i) (m i))
      - (∑ i ∈ S, switchCost 4 (k i) (m i)) ≤ ∑ i ∈ S, twoFactorWeight (k i) (m i) := by
  have h := sum_le_sum (s := S) (fun i hi => pointwise_switch (k i) (m i) (hm i hi))
  simp only [sum_add_distrib] at h
  linarith

/-- Repricing a semiprime at a different middle cutoff costs at most a factor two. -/
def semiScore (short upper : ℝ) : ℝ := if short ≤ upper then 1/2 else 1

theorem keep_old_score (short oldUpper newUpper : ℝ) :
    semiScore short newUpper / 2 ≤ semiScore short oldUpper := by
  unfold semiScore
  split <;> split <;> norm_num

#print axioms two_marks_among_five
#print axioms pointwise_switch
#print axioms sum_switch
#print axioms keep_old_score

end

end Chen39FourFactorSwitch
