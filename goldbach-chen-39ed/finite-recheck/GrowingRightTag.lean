import Mathlib

namespace Chen39GrowingRightTag

theorem other_prime_forced {r s t : ℕ} (hr : Nat.Prime r) (hs : Nat.Prime s)
    (ht : Nat.Prime t) (hrs : r ≠ s) (hd : r ∣ s*t) : t = r := by
  rcases hr.dvd_mul.mp hd with h | h
  · exact False.elim (hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp h))
  · exact ((Nat.prime_dvd_prime_iff_eq hr ht).mp h).symm

theorem one_fixed_left {p v r s : ℕ} (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hv : Nat.Prime v) (hrs : r ≠ s) (h : p+2 = s*v) (hd : r ∣ p+2) : p+2 = s*r := by
  rw [h] at hd
  rw [h, other_prime_forced hr hs hv hrs hd]

theorem A_four_forms {q s t v : ℕ} (h : q+2=s*t) (hfive : q+8=5*v) :
    q+6=s*t+4 ∧ 5*v=s*t+6 := by omega

theorem B_four_forms {q s t v : ℕ} (h : q+8=s*t) (hfive : q+2=5*v) :
    q+6+2=s*t ∧ 5*v+6=s*t := by omega

theorem whole_row_coefficient :
    (192:ℚ)/(210*131072)*(35/8)^6 = 52521875/1073741824 ∧
    (52521875:ℚ)/1073741824 < 1/20 ∧ 0 < 1-20*(52521875:ℚ)/1073741824 := by
  norm_num

theorem one_lift_coefficient :
    (192:ℚ)/(210*131072)*(77/16)^6 = 29774625727/343597383680 ∧
    (29774625727:ℚ)/343597383680 < 1/10 := by norm_num

theorem budget_scaling (a : ℚ) (h : a<2) :
    (3072:ℚ)/((2^17)*(2/(2-a))^4*(2-a)^4) = 192/131072 := by
  have hne : 2-a ≠ 0 := by linarith
  field_simp
  ring

#print axioms other_prime_forced
#print axioms one_fixed_left
#print axioms A_four_forms
#print axioms B_four_forms
#print axioms whole_row_coefficient
#print axioms one_lift_coefficient
#print axioms budget_scaling

end Chen39GrowingRightTag
