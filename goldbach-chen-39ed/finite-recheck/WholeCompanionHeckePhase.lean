import Mathlib

namespace Chen39WholeCompanionHeckePhase

theorem one_false_packet (x : ℝ) (hl : -1 ≤ x) (hr : x ≤ 0) :
    x*(x+1)/2 ≤ 0 := by
  have hn : 0 ≤ x+1 := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr hn) (by norm_num)

theorem both_false_packet (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    x*y*(x+y)/2 ≤ 0 := by
  have hp : 0 ≤ x*y := mul_nonneg_of_nonpos_of_nonpos hx hy
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hp (add_nonpos hx hy)) (by norm_num)

theorem square_detector (a d s u : ℤ) (h : a+d=s+u-2) :
    (s+u-2)^2-4*(a*d)=(a-d)^2 := by
  rw [← h]
  ring

theorem nonsquare_leakage_parameter (u ell d s a : ℤ)
    (hu : u=d+2*s) (hd : d=(ell-1)*s+1) (ha : a=u-ell-1) :
    a*d+2=u*(d-ell+1) := by
  rw [ha, hu, hd]
  ring

theorem interval_excludes_quotient (s b j : ℤ) (hs : 0 < s)
    (hlo : s < b) (hhi : b < 3*s) (hb : b=s*j) (hj : j % 6 = 1) :
    False := by
  have h1 : 1 < j := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hs.le
    simp only [mul_one] at this
    omega
  have h3 : j < 3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hs.le
    nlinarith
  omega

theorem telescoping_gap (q : ℝ) (hq : 5 ≤ q) :
    1/((q+2)*(q+8))=(1/(q+2)-1/(q+8))/6 := by
  have h2 : q+2 ≠ 0 := by linarith
  have h8 : q+8 ≠ 0 := by linarith
  field_simp
  ring

theorem combined_packet_debt (m : ℝ) (hm : 91 ≤ m) :
    1/(m-1) ≤ (91/90)*(1/m) := by
  have h : 0 < m-1 := by linarith
  have hm0 : 0 < m := by linarith
  field_simp
  linarith

end Chen39WholeCompanionHeckePhase
