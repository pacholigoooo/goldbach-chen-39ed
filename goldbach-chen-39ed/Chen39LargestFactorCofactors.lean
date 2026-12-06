import Mathlib

namespace Chen39LargestFactorCofactors

private theorem cofactor_one {r a : ℕ} (hr : r.Prime) (hp : (r * a).Prime) :
    a = 1 := by
  rcases Nat.prime_mul_iff.mp hp with h | h
  · exact h.2
  · exact (hr.ne_one h.2).elim

/-- Two coprime centers have equal complementary factors precisely when both
    are prime, provided the removed factors are prime. -/
theorem equal_iff_both_prime {q t r s a b : ℕ}
    (hc : q.Coprime t) (hr : r.Prime) (hs : s.Prime)
    (hq : q = r * a) (ht : t = s * b) :
    a = b ↔ q.Prime ∧ t.Prime := by
  constructor
  · rintro rfl
    have haq : a ∣ q := hq ▸ dvd_mul_left a r
    have hat : a ∣ t := ht ▸ dvd_mul_left a s
    have ha := Nat.eq_one_of_dvd_coprimes hc haq hat
    simpa only [hq, ht, ha, mul_one] using And.intro hr hs
  · rintro ⟨hpq, hpt⟩
    exact (cofactor_one hr (hq ▸ hpq)).trans (cofactor_one hs (ht ▸ hpt)).symm

/-- The cross congruence after projection to a prime residue field. -/
theorem cross_test {K : Type*} [Field K] {q r s a b : K}
    (hr : r ≠ 0) (hs : s ≠ 0) (hq : q = r * a) (ht : q + 6 = s * b) :
    q * (s - r) = 6 * r ↔ a = b := by
  have h : q * (s - r) - 6 * r = (r * s) * (a - b) := by
    calc
      q * (s - r) - 6 * r = q * s - (q + 6) * r := by ring
      _ = (r * s) * (a - b) := by rw [ht, hq]; ring
  rw [← sub_eq_zero, h, mul_eq_zero]
  simp [hr, hs, sub_eq_zero]

/-- Subtract the same false-positive allowance on the original nonnegative
    weight. The parameter u may already be a power of the test average. -/
theorem directed_bound (T : Prop) [Decidable T] {u θ : ℝ}
    (hθ : θ < 1) (htrue : T → u = 1) (hfalse : ¬T → u ≤ θ) :
    (u - θ) / (1 - θ) ≤ (if T then 1 else 0) := by
  apply (div_le_iff₀ (by linarith : 0 < 1 - θ)).mpr
  by_cases h : T
  · simp [h, htrue h]
  · simpa [h] using sub_nonpos.mpr (hfalse h)

private theorem tag_residue (r M a : ℕ) : r * (1 + M * a) ≡ r [MOD M] := by
  have h : r * (1 + M * a) = r + (r * a) * M := by ring
  rw [h]
  simp [Nat.ModEq]

/-- If both complementary factors are one modulo M, small prime tags
    inherit the original gap as an integer equality. -/
theorem inherited_gap {q t r s M a b : ℕ}
    (hq : q = r * (1 + M * a)) (ht : t = s * (1 + M * b)) (hgap : t = q + 6)
    (hr : r + 6 < M) (hs : s < M) : s = r + 6 := by
  have hqr : q ≡ r [MOD M] := hq ▸ tag_residue r M a
  have hts : t ≡ s [MOD M] := ht ▸ tag_residue s M b
  have htr : t ≡ r + 6 [MOD M] := hgap ▸ hqr.add_right 6
  exact (hts.symm.trans htr).eq_of_lt_of_lt hs hr

#print axioms equal_iff_both_prime
#print axioms cross_test
#print axioms directed_bound
#print axioms inherited_gap

end Chen39LargestFactorCofactors
