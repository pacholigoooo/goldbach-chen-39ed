import Chen39CofactorParity

/-! Exact separation of the two endpoint signs on one right inventory.
The debit removes odd composite endpoints, even when no P₂ cap is assumed. -/

namespace Chen39DoubleParity

open Finset ArithmeticFunction Chen39CofactorParity
open scoped Classical
noncomputable section

abbrev omegaCount (t : ℕ) : ℕ := t.primeFactorsList.length

def oddComposite (t : ℕ) : ℝ := if Odd (omegaCount t) ∧ 3 ≤ omegaCount t then 1 else 0

def oddPart (t : ℕ) : ℝ := (1 - paritySign t) / 2

private theorem sign_eq_pow {t : ℕ} (ht : 1 < t) :
    paritySign t = (-1 : ℝ) ^ omegaCount t := by
  unfold paritySign
  rw [liouville_apply (by omega : t ≠ 0)]
  push_cast
  norm_num [cardFactors_apply]

private theorem omega_one_or_ge_three {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    k = 1 ∨ 3 ≤ k := by
  obtain ⟨r, hr⟩ := ho
  omega

theorem prime_sign {t : ℕ} (ht : t.Prime) : paritySign t = -1 := by
  rw [sign_eq_pow ht.one_lt]
  have h : omegaCount t = 1 := cardFactors_eq_one_iff_prime.mpr ht
  rw [h, pow_one]

theorem odd_part_eq {t : ℕ} (ht : 1 < t) : oddPart t = primeSelection t + oddComposite t := by
  have hPos : 0 < omegaCount t := cardFactors_pos_iff_one_lt.mpr ht
  have hP : t.Prime ↔ omegaCount t = 1 := cardFactors_eq_one_iff_prime.symm
  unfold oddPart oddComposite primeSelection
  rw [sign_eq_pow ht]
  rcases Nat.even_or_odd (omegaCount t) with hE | hO
  · rw [hE.neg_one_pow]
    have hN : ¬ Odd (omegaCount t) := Nat.not_odd_iff_even.mpr hE
    have h1 : omegaCount t ≠ 1 := fun h => hN (h ▸ (show Odd (1 : ℕ) by decide))
    rw [ite_eq_right (fun hp => h1 (hP.mp hp)), ite_eq_right (fun h => hN h.1)]
    norm_num
  · rw [hO.neg_one_pow]
    rcases omega_one_or_ge_three hPos hO with h1 | h3
    · rw [ite_eq_left (hP.mpr h1), ite_eq_right (fun h => by omega)]
      norm_num
    · rw [ite_eq_right (fun hp => (show omegaCount t ≠ 1 by omega) (hP.mp hp)),
          ite_eq_left ⟨hO, h3⟩]
      norm_num

theorem prime_eq_parity_sub_odd {t : ℕ} (ht : 1 < t) :
    primeSelection t = (1 - paritySign t) / 2 - oddComposite t := by
  have h := odd_part_eq ht
  unfold oddPart at h
  linarith

theorem prime_eq_parity_on_p2 {t : ℕ} (ht : 1 < t) (hK : omegaCount t ≤ 2) :
    primeSelection t = (1 - paritySign t) / 2 := by
  rw [prime_eq_parity_sub_odd ht, oddComposite, ite_eq_right (fun h => by omega), sub_zero]

theorem odd_composite_as_tail {t K : ℕ} (hK : omegaCount t ≤ K) :
    oddComposite t =
      ∑ k ∈ (Icc 3 K).filter Odd, (if omegaCount t = k then 1 else 0 : ℝ) := by
  have hmem : omegaCount t ∈ (Icc 3 K).filter Odd ↔ Odd (omegaCount t) ∧ 3 ≤ omegaCount t := by
    simp only [mem_filter, mem_Icc, hK, and_true]
    exact and_comm
  rw [sum_ite_eq, oddComposite]
  by_cases h : omegaCount t ∈ (Icc 3 K).filter Odd
  · rw [ite_eq_left h, ite_eq_left (hmem.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun he => h (hmem.mpr he))]

/-- First charge the odd composite on the first endpoint, then charge the
one on the second endpoint only when the first endpoint is genuinely prime. -/
def jointOddDebit (s t : ℕ) : ℝ :=
  oddComposite s * oddPart t + primeSelection s * oddComposite t

theorem two_prime_indicator_eq {s t : ℕ} (hs : 1 < s) (ht : 1 < t) :
    primeSelection s * primeSelection t =
      (1 - paritySign s - paritySign t + paritySign s * paritySign t) / 4 -
        jointOddDebit s t := by
  have h₁ := odd_part_eq hs
  have h₂ := odd_part_eq ht
  have hProd : (1 - paritySign s - paritySign t + paritySign s * paritySign t) / 4 =
      oddPart s * oddPart t := by unfold oddPart; ring
  rw [hProd, jointOddDebit, h₁, h₂]
  ring

theorem two_prime_indicator_on_p2 {s t : ℕ} (hs : 1 < s) (ht : 1 < t)
    (hs₂ : omegaCount s ≤ 2) (ht₂ : omegaCount t ≤ 2) :
    primeSelection s * primeSelection t =
      (1 - paritySign s - paritySign t + paritySign s * paritySign t) / 4 := by
  rw [prime_eq_parity_on_p2 hs hs₂, prime_eq_parity_on_p2 ht ht₂]
  ring

theorem joint_odd_debit_eq_indicator {s t : ℕ} (hs : 1 < s) (ht : 1 < t) :
    jointOddDebit s t = if Odd (omegaCount s) ∧ Odd (omegaCount t) ∧
      (3 ≤ omegaCount s ∨ 3 ≤ omegaCount t) then 1 else 0 := by
  have hsP : s.Prime ↔ omegaCount s = 1 := cardFactors_eq_one_iff_prime.symm
  have htP : t.Prime ↔ omegaCount t = 1 := cardFactors_eq_one_iff_prime.symm
  have hsN : 0 < omegaCount s := cardFactors_pos_iff_one_lt.mpr hs
  have hsOdd := odd_part_eq hs
  have htOdd := odd_part_eq ht
  rw [jointOddDebit, htOdd]
  clear hsOdd
  rcases Nat.even_or_odd (omegaCount s) with hsE | hsO
  · have hno : ¬ Odd (omegaCount s) := Nat.not_odd_iff_even.mpr hsE
    have h1 : omegaCount s ≠ 1 := fun h => hno (h ▸ (show Odd (1 : ℕ) by decide))
    simp [oddComposite, primeSelection, hsP, hno, h1]
  · rcases Nat.even_or_odd (omegaCount t) with htE | htO
    · have hno : ¬ Odd (omegaCount t) := Nat.not_odd_iff_even.mpr htE
      have h1 : omegaCount t ≠ 1 := fun h => hno (h ▸ (show Odd (1 : ℕ) by decide))
      simp [oddComposite, primeSelection, htP, hno, h1]
    · have htN : 0 < omegaCount t := cardFactors_pos_iff_one_lt.mpr ht
      rcases omega_one_or_ge_three hsN hsO with hs1 | hs3 <;>
        rcases omega_one_or_ge_three htN htO with ht1 | ht3
      · norm_num [oddComposite, primeSelection, hsP, htP, hs1, ht1]
      · have ht1 : omegaCount t ≠ 1 := by omega
        norm_num [oddComposite, primeSelection, hsP, htP, hs1, ht1, htO, ht3]
      · have hs1 : omegaCount s ≠ 1 := by omega
        norm_num [oddComposite, primeSelection, hsP, htP, hs1, ht1, hsO, hs3]
      · have hs1 : omegaCount s ≠ 1 := by omega
        have ht1 : omegaCount t ≠ 1 := by omega
        norm_num [oddComposite, primeSelection, hsP, htP, hs1, ht1, hsO, htO, hs3, ht3]

#print axioms prime_eq_parity_sub_odd
#print axioms odd_composite_as_tail
#print axioms two_prime_indicator_eq
#print axioms joint_odd_debit_eq_indicator

end
end Chen39DoubleParity
