import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Chen39CaiS8

/-- Splitting at the cofactor's least prime gives the corrected Buchstab
term. The two marked primes stay in the multiplier, outside the test. -/
theorem split_cofactor {X p₁ p₂ u : ℕ} (hu : 1 < u) (hX : p₁ * p₂ * u < X) :
    (u.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ u → X ≤ p₁ * p₂ * r ^ 2) ∨
      (u.minFac.Prime ∧ u.minFac ∣ u ∧ p₁ * p₂ * u.minFac ^ 2 < X) := by
  have hp : u.minFac.Prime := Nat.minFac_prime hu.ne'
  have hd : u.minFac ∣ u := Nat.minFac_dvd u
  by_cases h : X ≤ p₁ * p₂ * u.minFac ^ 2
  · left
    constructor
    · by_contra hn
      exact (not_le_of_gt hX) (h.trans (Nat.mul_le_mul_left _
        (Nat.minFac_sq_le_self (by omega) hn)))
    · intro r hr hru
      exact h.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hr.two_le hru) 2))
  · exact Or.inr ⟨hp, hd, Nat.lt_of_not_ge h⟩

/-- The lower edge of the physical window excludes the empty cofactor. -/
theorem cofactor_gt_one {L p₁ p₂ u : ℕ} (hMarks : p₁ * p₂ ≤ L)
    (hWin : L < p₁ * p₂ * u) : 1 < u := by
  by_contra hu
  have h : u ≤ 1 := by omega
  have hMul := Nat.mul_le_mul_left (p₁ * p₂) h
  rw [Nat.mul_one] at hMul
  exact (not_le_of_gt hWin) (hMul.trans hMarks)

theorem published_cutoff_example :
    Nat.Prime 84714947 ∧ Nat.Prime 84714953 ∧ Nat.Prime 11 ∧ Nat.Prime 131 ∧
      Nat.Prime 58789 ∧ 84714947 + 2 = 11 * 131 * 58789 ∧
      11 * 131 * 131 ^ 2 < 100000000 ∧ 100000000 ≤ 11 * 131 * 58789 ^ 2 := by
  norm_num

#print axioms split_cofactor
#print axioms cofactor_gt_one
#print axioms published_cutoff_example

end Chen39CaiS8
