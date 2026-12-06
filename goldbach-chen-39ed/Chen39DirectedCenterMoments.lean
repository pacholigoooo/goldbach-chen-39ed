import Mathlib

namespace Chen39DirectedCenterMoments

/-- The two terms select the two signs for one prime divisor. -/
noncomputable def moment : List ℝ → ℕ → ℝ → ℝ
  | [], j, u => u ^ j
  | x :: xs, j, u => moment xs j (u + x) - moment xs j (u - x)

theorem three_factor_moments (a b c : ℝ) :
    moment [a,b,c] 3 0 / 2 = 24*a*b*c ∧
    moment [a,b,c] 5 0 / 2 = 80*a*b*c*(a^2+b^2+c^2) := by
  constructor <;> simp only [moment, zero_add, zero_sub] <;> ring

theorem four_factor_moments (a b c d : ℝ) :
    moment [a,b,c,d] 4 0 / 2 = 192*a*b*c*d ∧
    moment [a,b,c,d] 6 0 / 2 = 960*a*b*c*d*(a^2+b^2+c^2+d^2) := by
  constructor <;> simp only [moment, zero_add, zero_sub] <;> ring

theorem smaller_prime_orientation {a b u v : ℝ} (h : u+v=b) :
    a^2+u^2+v^2-(a^2+b^2/2) = (u-v)^2/2 := by
  rw [← h]
  ring

theorem larger_prime_orientation {a b u v : ℝ} (hab : a+b=1) (h : u+v=a) :
    b^2+u^2+v^2-(a^2+b^2/2) = (u-v)^2/2+(b-a)/2 := by
  rw [← h] at hab ⊢
  rw [show b=1-(u+v) by linarith]
  ring

theorem four_variance {a b c d : ℝ} (h : a+b+c+d=1) :
    a^2+b^2+c^2+d^2-1/4 =
      (a-1/4)^2+(b-1/4)^2+(c-1/4)^2+(d-1/4)^2 := by
  rw [show d=1-(a+b+c) by linarith]
  ring

theorem clipped_error {odd even u : ℝ} (hu : 0 ≤ u)
    (h : odd ≤ u ∨ even ≤ u) : max 0 (min odd even) ≤ u := by
  apply max_le hu
  rcases h with h | h
  · exact (min_le_left ..).trans h
  · exact (min_le_right ..).trans h

theorem semiprime_loss_max (u : ℝ) :
    u*(1-u)*(1-2*u)^2 ≤ 1/16 := by
  nlinarith only [sq_nonneg (u*(1-u)-1/8)]

theorem single_arm_threshold {m r w a b : ℝ} (ha : 0 ≤ a) (hw : -b*m ≤ w)
    (hu : w ≤ r-a*(m-r)) : (a-b)*m/(1+a) ≤ r := by
  apply (div_le_iff₀ (by linarith : 0 < 1+a)).mpr
  nlinarith only [hw, hu]

end Chen39DirectedCenterMoments
