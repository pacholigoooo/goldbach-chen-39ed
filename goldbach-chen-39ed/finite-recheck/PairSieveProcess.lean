import Mathlib

namespace Chen39PairSieveProcess

theorem radial_pair_integral (r u : ℝ) :
    (r-u)^2/2 + u*(r-u) = (r^2-u^2)/2 := by ring

theorem schur_row_bound {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (S r : ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) (hS : ∑ i ∈ I, x i = S) :
    ∑ i ∈ I, x i * (r^2-(S-x i)^2) ≤ r^2*S := by
  calc
    _ ≤ ∑ i ∈ I, x i * r^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hx i hi)
    _ = r^2 * S := by rw [← Finset.sum_mul, hS, mul_comm]

theorem positive_pair_margin {r g x intensity : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x)
    (hintensity : x^2 = 2*intensity) (hbudget : 2*(r+g) ≤ 1)
    (hpos : (max 0 (x-r))^2 < g^2) : intensity < 1/8 := by
  have hsmall : max 0 (x-r) < g := by
    by_contra! h
    have hsq := mul_self_le_mul_self hg h
    nlinarith
  have hupper : x < 1/2 := by linarith [le_max_right 0 (x-r)]
  nlinarith [mul_pos (sub_pos.mpr hupper) (show 0 < (1/2:ℝ)+x by linarith)]

theorem degree_one_discriminant (c intensity area : ℝ) :
    (1-c*intensity)*(c*intensity+c*area-1) + c^2*intensity*area =
      c*area-(c*intensity-1)^2 := by ring

#print axioms radial_pair_integral
#print axioms schur_row_bound
#print axioms positive_pair_margin
#print axioms degree_one_discriminant

end Chen39PairSieveProcess
