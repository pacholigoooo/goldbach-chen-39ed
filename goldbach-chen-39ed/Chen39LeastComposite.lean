import Mathlib

namespace Chen39LeastComposite

/-- A composite is charged at its least prime factor. The cofactor may have
the same least factor, which is needed for squares and higher powers. -/
def Tag (z w p : ℕ) : Prop :=
  p.Prime ∧ p ∣ w ∧ z ≤ p ∧ p ≤ w / p ∧
    ∀ q, q.Prime → q ∣ w / p → p ≤ q

theorem tag_iff {z w p : ℕ} (hw : 2 ≤ w) :
    Tag z w p ↔ ¬ w.Prime ∧ z ≤ w.minFac ∧ p = w.minFac := by
  have hw1 : w ≠ 1 := by omega
  have hmf := Nat.minFac_prime hw1
  constructor
  · rintro ⟨hp, hd, hz, horder, hsmall⟩
    have hprod : p * (w / p) = w := Nat.mul_div_cancel' hd
    have hmvd : w.minFac ∣ p * (w / p) := by
      rw [hprod]
      exact Nat.minFac_dvd w
    have hle : p ≤ w.minFac := by
      rcases hmf.dvd_mul.mp hmvd with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hmf hp).mp h).ge
      · exact hsmall _ hmf h
    have heq : p = w.minFac := le_antisymm hle (Nat.minFac_le_of_dvd hp.two_le hd)
    refine ⟨?_, heq ▸ hz, heq⟩
    intro hwprime
    have hpw := (Nat.prime_dvd_prime_iff_eq hp hwprime).mp hd
    rw [hpw, Nat.div_self (by omega : 0 < w)] at horder
    omega
  · rintro ⟨hnp, hz, rfl⟩
    refine ⟨hmf, Nat.minFac_dvd w, hz, Nat.minFac_le_div (by omega) hnp, ?_⟩
    intro q hq hd
    have hco : w / w.minFac ∣ w := by
      refine ⟨w.minFac, ?_⟩
      rw [Nat.mul_comm]
      exact (Nat.mul_div_cancel' (Nat.minFac_dvd w)).symm
    exact Nat.minFac_le_of_dvd hq.two_le (hd.trans hco)

theorem prime_eq_rough_minus_composite {z w : ℕ} (hz : z ≤ w) :
    (if w.Prime then (1 : ℤ) else 0) =
      (if z ≤ w.minFac then 1 else 0) -
      (if ¬ w.Prime ∧ z ≤ w.minFac then 1 else 0) := by
  by_cases h : w.Prime
  · simp [h, hz]
  · by_cases hmin : z ≤ w.minFac <;> simp [h, hmin]

theorem composite_band {z₁ z₂ w : ℕ} (hz : z₁ ≤ z₂) (hw : z₂ ≤ w) :
    (if z₁ ≤ w.minFac then (1 : ℤ) else 0) -
      (if z₂ ≤ w.minFac then 1 else 0) =
    (if ¬ w.Prime ∧ z₁ ≤ w.minFac ∧ w.minFac < z₂ then 1 else 0) := by
  by_cases hp : w.Prime
  · simp [hp, hw, hz.trans hw]
  · by_cases h₂ : z₂ ≤ w.minFac
    · simp [hp, h₂, hz.trans h₂, not_lt.mpr h₂]
    · by_cases h₁ : z₁ ≤ w.minFac <;> simp [hp, h₁, h₂, lt_of_not_ge h₂]

/-- The upper product and the sum of single-block errors bracket the
product of exact nonnegative masks, without multiplying signed lower bounds. -/
theorem next_block_gap {a b u v d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hau : a ≤ u) (hbv : b ≤ v) (hd : u-a ≤ d) (he : v-b ≤ e) :
    a*b ≤ u*v ∧ u*v-a*b ≤ d*v+u*e := by
  have hu := ha.trans hau
  have hd0 : 0 ≤ d := (sub_nonneg.mpr hau).trans hd
  refine ⟨mul_le_mul hau hbv hb hu, ?_⟩
  calc
    u*v-a*b = (u-a)*b+u*(v-b) := by ring
    _ ≤ d*b+u*e := add_le_add (mul_le_mul_of_nonneg_right hd hb)
        (mul_le_mul_of_nonneg_left he hu)
    _ ≤ d*v+u*e := add_le_add (mul_le_mul_of_nonneg_left hbv hd0) le_rfl

#print axioms tag_iff
#print axioms prime_eq_rough_minus_composite
#print axioms composite_band
#print axioms next_block_gap

end Chen39LeastComposite
