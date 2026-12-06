import Mathlib

namespace Chen39RightTerminalSize

theorem five_layer_residues :
    (∀ a : Fin 7, a.val ≠ 0 → a.val ≠ 1 → a.val ≠ 6 → a.val ≠ 2 →
      a.val = 3 ∨ a.val = 4 ∨ a.val = 5) ∧
    (∀ a : Fin 7, a.val ≠ 0 → a.val ≠ 1 → a.val ≠ 5 → a.val ≠ 2 →
      a.val ≠ 4 → a.val = 3 ∨ a.val = 6) := by
  constructor <;> intro a <;> have ha := a.isLt <;> omega

theorem eleven_types :
    (∀ t : Fin 210, (11*t.val+28)%30 = 17 →
      ((11*t.val+5)%7 = 3 → t.val = 59) ∧ ((11*t.val+5)%7 = 4 → t.val = 89)) ∧
    (∀ t : Fin 210, (11*t.val+22)%30 = 23 →
      (11*t.val+6)%7 = 3 → t.val = 71) := by
  constructor <;> intro t <;> have ht := t.isLt <;> omega

theorem two_fixed_left_marks {p v : ℕ} (hv : Nat.Prime v)
    (hp : p+2 = 11*v) (hseven : 7 ∣ p+2) : p = 75 := by
  have hprime : Nat.Prime 7 := by norm_num
  rw [hp] at hseven
  rcases hprime.dvd_mul.mp hseven with h | h
  · norm_num at h
  · have h7v := (Nat.prime_dvd_prime_iff_eq hprime hv).mp h
    omega

theorem eleven_escape_excluded :
    ¬Nat.Prime 75 ∧ (16-53 : ℤ)%7 = 5 ∧ ¬Nat.Prime 33 ∧ ¬Nat.Prime 69 := by
  norm_num

theorem five_layer_coefficient :
    (5*192:ℚ)/(210*131072)*(35/8)^6 = 262609375/1073741824 ∧
    (262609375:ℚ)/1073741824 < 1/4 := by norm_num

theorem eleven_layer_coefficient :
    (192:ℚ)/(11*210*8192)*(77/16)^6 = 2706784157/21474836480 ∧
    (2706784157:ℚ)/21474836480 < 1/6 := by norm_num

theorem twin_quotient_coefficient :
    (5*5760:ℚ)/(210*2^27)*(35/8)^8 = 4825447265625/35184372088832 ∧
    (4825447265625:ℚ)/35184372088832 < 1/4 := by norm_num

theorem twin_quotient_samples :
    Nat.Prime 47 ∧ Nat.Prime 53 ∧ Nat.Prime 83 ∧ Nat.Prime 89 ∧
    Nat.Prime 983 ∧ Nat.Prime 1019 ∧ Nat.Prime 197 ∧ Nat.Prime 1021 ∧
    Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 29 ∧ Nat.Prime 31 ∧ Nat.Prime 13 ∧
    47+2 = 7^2 ∧ 47+8 = 5*11 ∧ 83+2 = 5*17 ∧ 83+8 = 7*13 ∧
    1066 = 1019+47 ∧ 1066 = 983+83 ∧ 983+2 = 5*197 ∧
    (47+4)/3 = 17 ∧ (47+10)/3 = 19 ∧ (83+4)/3 = 29 ∧
    (83+10)/3 = 31 := by norm_num

theorem two_remaining_classes :
    (∀ x : Fin 630, x.val%30 = 17 → x.val%9 = 2 → x.val%7 = 5 → x.val = 47) ∧
    (∀ x : Fin 630, x.val%30 = 23 → x.val%9 = 2 → x.val%7 = 6 → x.val = 83) := by
  constructor <;> intro x <;> have hx := x.isLt <;> omega

theorem linear_quotients (t : ℕ) :
    (630*t+55)/5 = 126*t+11 ∧ (630*t+49)/7 = 90*t+7 ∧
    (630*t+51)/3 = 210*t+17 ∧ (630*t+57)/3 = 210*t+19 ∧
    (630*t+85)/5 = 126*t+17 ∧ (630*t+91)/7 = 90*t+13 ∧
    (630*t+87)/3 = 210*t+29 ∧ (630*t+93)/3 = 210*t+31 := by omega

set_option maxRecDepth 5000 in
theorem two_low_wheels :
    ((Finset.range 35).filter fun t => (126*t+11)%5 ≠ 0 ∧ (90*t+7)%7 ≠ 0).card = 24 ∧
    ((Finset.range 35).filter fun t => (126*t+17)%5 ≠ 0 ∧ (90*t+13)%7 ≠ 0).card = 24 := by
  decide

theorem exact_six_branch_bound :
    (2*5760:ℚ)/(630*2^24)*(35/8)^8*(24/35)*(5*11^5/10^6)
      = 1421061682425/17592186044416 ∧ (1421061682425:ℚ)/17592186044416 < 1/12 := by
  norm_num

theorem samples_prime :
    Nat.Prime 11 ∧ Nat.Prime 83 ∧ Nat.Prime 17 ∧ Nat.Prime 59 ∧ Nat.Prime 139 ∧
    Nat.Prime 281 ∧ Nat.Prime 617 ∧ Nat.Prime 647 ∧ Nat.Prime 653 ∧ Nat.Prime 131 ∧
    Nat.Prime 2711 ∧ Nat.Prime 3083 ∧ Nat.Prime 3089 ∧ Nat.Prime 19319 ∧
    Nat.Prime 29819 := by norm_num

theorem samples_factors :
    3166%1050 = 16 ∧ 19966%1050 = 16 ∧ 30466%1050 = 16 ∧
    3166%11 = 9 ∧ 19966%11 = 1 ∧ 30466%11 = 7 ∧
    3166 = 83+3083 ∧ 83+2 = 5*17 ∧ 3083+2 = 5*617 ∧ 3083+8 = 11*281 ∧
    19966 = 19319+647 ∧ 19319+2 = 139^2 ∧
    30466 = 29819+647 ∧ 29819+2 = 11*2711 ∧
    647+2 = 11*59 ∧ 647+8 = 5*131 := by decide

#print axioms five_layer_residues
#print axioms eleven_types
#print axioms two_fixed_left_marks
#print axioms eleven_escape_excluded
#print axioms five_layer_coefficient
#print axioms eleven_layer_coefficient
#print axioms twin_quotient_coefficient
#print axioms twin_quotient_samples
#print axioms two_remaining_classes
#print axioms linear_quotients
#print axioms two_low_wheels
#print axioms exact_six_branch_bound
#print axioms samples_prime
#print axioms samples_factors

end Chen39RightTerminalSize
