import Mathlib

namespace Chen39CompanionHurwitzGcd

theorem proper_odd_lift (u a d k j : ℤ) (hu : 5 ≤ u) (huOdd : Odd u)
    (haOdd : Odd a) (ha : 1 < a) (hd : 0 < d)
    (hka : a = k * u + 1) (hjd : d = j * u - 2) :
    u^2 < a*d+2 := by
  have hu0 : 0 ≤ u := by omega
  have hk : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hu0
    omega
  have hk1 : k ≠ 1 := by
    intro h
    rw [h, one_mul] at hka
    obtain ⟨v, hv⟩ := huOdd
    obtain ⟨w, hw⟩ := haOdd
    omega
  have hk2 : 2 ≤ k := by omega
  have hj : 1 ≤ j := by
    by_contra! h
    have hz : j ≤ 0 := by omega
    have := mul_nonpos_of_nonpos_of_nonneg hz hu0
    omega
  have hA : 2*u+1 ≤ a := by
    have := mul_le_mul_of_nonneg_right hk2 hu0
    omega
  have hD : u-2 ≤ d := by
    have := mul_le_mul_of_nonneg_right hj hu0
    simp only [one_mul] at this
    omega
  have hU : 0 < u*(u-3) := mul_pos (by omega) (by omega)
  have hAD : (2*u+1)*(u-2) ≤ a*d :=
    mul_le_mul hA hD (by omega) (by omega)
  nlinarith

theorem isolated_divisor (u a d k j : ℤ) (hu : 5 ≤ u) (huOdd : Odd u)
    (haOdd : Odd a) (ha : 0 < a) (hd : 0 < d)
    (hka : a = k * u + 1) (hjd : d = j * u - 2) (hupper : a*d+2 ≤ u^2) :
    a = 1 := by
  by_contra! h
  have ha1 : 1 < a := by omega
  have := proper_odd_lift u a d k j hu huOdd haOdd ha1 hd hka hjd
  omega

theorem tag_factorization (s k l : ℤ) :
    (k*s+1)*(l*s-2)+2 = s*(k*l*s+l-2*k) ∧
    k*l*s+l-2*k = k*(l*s-2)+l ∧
    k*l*s+l-2*k = (k*s+1)*l-2*k := by
  constructor
  · ring
  constructor <;> ring

theorem companion_separation (s k l h : ℤ) :
    (k*s+1)*(l*s-2)+h-s*(k*l*s+l-2*k) = h-2 := by ring

end Chen39CompanionHurwitzGcd
