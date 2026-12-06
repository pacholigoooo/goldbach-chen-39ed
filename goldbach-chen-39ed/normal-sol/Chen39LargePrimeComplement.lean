import Chen39SignedLongDivisors

/-! The sign of the long divisor sum when a prime factor exceeds the cutoff. -/

namespace Chen39LargePrimeComplement

open ArithmeticFunction Finset Chen39SignedLongDivisors
open scoped Classical

theorem short_part_mul_large_prime {D s p : ℕ} (hs : 0 < s)
    (hp : p.Prime) (hDp : D < p) : shortPart D (s * p) = shortPart D s := by
  unfold shortPart
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, _⟩, hd⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨a, ha⟩ (mul_pos hs hp.pos)
    have hpd : ¬p ∣ d := fun h => (hDp.not_ge (Nat.le_of_dvd hdpos h |>.trans hd))
    have hpa : p ∣ a := (hp.dvd_mul.mp (show p ∣ d * a by rw [← ha]; exact dvd_mul_left p s)).resolve_left hpd
    obtain ⟨b, rfl⟩ := hpa
    have hmul : s * p = (d * b) * p := by
      calc
        _ = d * (p * b) := ha
        _ = _ := by ring
    exact ⟨⟨⟨b, Nat.eq_of_mul_eq_mul_right hp.pos hmul⟩, hs.ne'⟩, hd⟩
  · rintro ⟨⟨hd, _⟩, hD⟩
    exact ⟨⟨hd.trans (dvd_mul_right s p), mul_ne_zero hs.ne' hp.ne_zero⟩, hD⟩

private theorem mul_large_prime_not_prime_power {s p : ℕ}
    (hs : 1 < s) (hp : p.Prime) (hsp : s < p) : ¬IsPrimePow (s * p) := by
  obtain ⟨r, hr, hrs⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  intro h
  obtain ⟨a, ha, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  have h₁ := hu r ⟨hr, hrs.trans (dvd_mul_right s p)⟩
  have h₂ := hu p ⟨hp, dvd_mul_left p s⟩
  have hSmall := Nat.le_of_dvd (by omega : 0 < s) hrs
  omega

/-- After a factor above both the cutoff and its cofactor is extracted, the
composite row has an exact debit given by the short sum on the cofactor. -/
theorem long_part_mul_large_prime {D s p : ℕ} (hs : 1 < s) (hp : p.Prime)
    (hsp : s < p) (hDp : D < p) : longPart D (s * p) = -shortPart D s := by
  have h := short_add_long D (s * p)
  rw [short_part_mul_large_prime (by omega : 0 < s) hp hDp,
    vonMangoldt_eq_zero_iff.mpr (mul_large_prime_not_prime_power hs hp hsp)] at h
  linarith

theorem small_cofactor_parts {D s p : ℕ} (hs : 1 < s) (hp : p.Prime)
    (hsD : s ≤ D) (hDp : D < p) :
    shortPart D (s * p) = vonMangoldt s ∧ longPart D (s * p) = -vonMangoldt s := by
  have hEmpty : s.divisors.filter (D < ·) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    have h := mem_filter.mp hd
    exact h.2.not_ge
      ((Nat.le_of_dvd (by omega : 0 < s) (Nat.mem_divisors.mp h.1).1).trans hsD)
  have hShort := short_add_long D s
  rw [show longPart D s = 0 by simp [longPart, hEmpty], add_zero] at hShort
  exact ⟨(short_part_mul_large_prime (by omega) hp hDp).trans hShort,
    (long_part_mul_large_prime hs hp (hsD.trans_lt hDp) hDp).trans (congrArg Neg.neg hShort)⟩

/-- The upper bound survives every nonnegative weight on the individual
positions, including a factor weight or the target-dependent Chen marks. -/
theorem weighted_long_small_cofactor_le_zero (Q : Finset ℕ) (w : ℕ → ℝ) (D : ℕ)
    (hw : ∀ q ∈ Q, 0 ≤ w q)
    (hfact : ∀ q ∈ Q, ∃ s p : ℕ, 1 < s ∧ s ≤ D ∧ D < p ∧ p.Prime ∧ q + 6 = s * p) :
    (∑ q ∈ Q, w q * longPart D (q + 6)) ≤ 0 := by
  apply sum_nonpos
  intro q hq
  obtain ⟨s, p, hs, hsD, hDp, hp, he⟩ := hfact q hq
  rw [he, (small_cofactor_parts hs hp hsD hDp).2]
  exact mul_nonpos_of_nonneg_of_nonpos (hw q hq) (neg_nonpos.mpr vonMangoldt_nonneg)

#print axioms long_part_mul_large_prime
#print axioms small_cofactor_parts
#print axioms weighted_long_small_cofactor_le_zero

end Chen39LargePrimeComplement
