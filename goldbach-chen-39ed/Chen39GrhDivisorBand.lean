import Mathlib

namespace Chen39GrhDivisorBand

/-- Two integer fractions approximating the same frequency agree if the
sum of the error radii times their denominator product is less than one. -/
theorem same_candidate {u v : ℤ} {m n : ℕ} {x r s : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hu : |(u : ℝ) / m - x| ≤ r) (hv : |x - (v : ℝ) / n| ≤ s)
    (hsep : (r+s)*((m : ℝ)*n) < 1) : u*(n : ℤ)=v*(m : ℤ) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hdist : |(u : ℝ)/m-(v : ℝ)/n| ≤ r+s :=
    (abs_sub_le _ x _).trans (add_le_add hu hv)
  have hcross : ((u*(n : ℤ)-v*(m : ℤ) : ℤ) : ℝ) =
      ((u : ℝ)/m-(v : ℝ)/n)*((m : ℝ)*n) := by
    push_cast
    field_simp
  have hsmall : |((u*(n : ℤ)-v*(m : ℤ) : ℤ) : ℝ)| < 1 := by
    rw [hcross, abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ)*n by positivity)]
    exact (mul_le_mul_of_nonneg_right hdist (by positivity)).trans_lt hsep
  have hInt : |u*(n : ℤ)-v*(m : ℤ)| < (1 : ℤ) := by exact_mod_cast hsmall
  obtain ⟨hLo,hHi⟩ := abs_lt.mp hInt
  omega

/-- The residual divisor changes the physical totient by precisely its own
totient when its prime factors avoid both the fixed wheel and the arc denominator. -/
theorem physical_totient {m r g e : ℕ} (hg : g ∣ r) (hco : (m*r).Coprime e) :
    (m*Nat.lcm (g*e) r).totient = (m*r).totient * e.totient := by
  have hr : r.Coprime e := hco.coprime_dvd_left (dvd_mul_left r m)
  have he : e ∣ Nat.lcm (g*e) r := (dvd_mul_left e g).trans (Nat.dvd_lcm_left ..)
  have hl : Nat.lcm (g*e) r = r*e := Nat.dvd_antisymm
    (Nat.lcm_dvd (Nat.mul_dvd_mul_right hg e) (dvd_mul_right r e))
    (hr.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right ..) he)
  rw [hl, ← Nat.mul_assoc, Nat.totient_mul hco]

theorem example_exponents :
    (0.009 : ℚ) < 1/4-0.240 ∧ 0.009 < (0.020 : ℚ) ∧
    (0.009 : ℚ) < (0.150-0.020)/2 ∧ (0.009 : ℚ) < 1/2-0.240-0.020 ∧
    (0.01 : ℚ) < 2*0.009 := by norm_num

#print axioms same_candidate
#print axioms physical_totient
#print axioms example_exponents

end Chen39GrhDivisorBand
