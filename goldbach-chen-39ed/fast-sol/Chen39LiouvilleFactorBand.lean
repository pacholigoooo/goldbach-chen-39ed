import Mathlib

/-!
# Extreme largest-prime-factor bands in the 39ed right inventory

These finite statements identify the squarefree modulus formed by all factors
except one tagged prime. They do not use a distribution estimate.
-/

namespace Chen39LiouvilleFactorBand

open Finset

theorem erased_primeFactors_card_succ {m p : ℕ} (hm : Squarefree m)
    (hp : p.Prime) (hd : p ∣ m) :
    (m.primeFactors.erase p).card + 1 = m.primeFactorsList.length := by
  have hpMem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne_zero⟩
  rw [Finset.card_erase_add_one hpMem, ← Nat.toFinset_factors,
    List.toFinset_card_of_nodup hm.nodup_primeFactorsList]

/-- On the integer side of the largest-factor cutoff, all remaining prime
factors lie in the narrow band `[Y,B]` and give a single squarefree label. -/
theorem cofactor_band_of_cap {m p Y B k : ℕ} (hm : Squarefree m)
    (hp : p.Prime) (hd : p ∣ m) (hY : 0 < Y)
    (hRough : ∀ r ∈ m.primeFactors, Y ≤ r)
    (hOmega : m.primeFactorsList.length = k + 1)
    (hCap : m ≤ p * (Y ^ (k - 1) * B)) :
    let S := m.primeFactors.erase p
    S.card = k ∧ m = p * (∏ r ∈ S, r) ∧
      (∏ r ∈ S, r) ≤ Y ^ (k - 1) * B ∧
      ∀ r ∈ S, r.Prime ∧ Y ≤ r ∧ r ≤ B := by
  dsimp only
  let S := m.primeFactors.erase p
  have hpMem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne_zero⟩
  have hCard : S.card = k := by
    have h := erased_primeFactors_card_succ hm hp hd
    rw [hOmega] at h
    exact Nat.add_right_cancel h
  have hExact : p * (∏ r ∈ S, r) = m :=
    (Finset.mul_prod_erase m.primeFactors (fun r => r) hpMem).trans
      (Nat.prod_primeFactors_of_squarefree hm)
  have hProd : (∏ r ∈ S, r) ≤ Y ^ (k - 1) * B :=
    Nat.le_of_mul_le_mul_left (hExact ▸ hCap) hp.pos
  refine ⟨hCard, hExact.symm, hProd, ?_⟩
  intro r hr
  have hrDiv := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2
  refine ⟨hrDiv.1, hRough _ (Finset.mem_erase.mp hr).2, ?_⟩
  have hEraseCard : (S.erase r).card = k - 1 := by
    have h := Finset.card_erase_add_one hr
    rw [hCard] at h
    exact Nat.eq_sub_of_add_eq h
  have hLow : Y ^ (k - 1) ≤ ∏ t ∈ S.erase r, t := by
    rw [← hEraseCard]
    exact Finset.pow_card_le_prod _ (fun t => t) Y
      (fun t ht => hRough t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2)
  have hCmp : Y ^ (k - 1) * r ≤ Y ^ (k - 1) * B := calc
    Y ^ (k - 1) * r ≤ (∏ t ∈ S.erase r, t) * r := Nat.mul_le_mul_right _ hLow
    _ = ∏ t ∈ S, t := Finset.prod_erase_mul S (fun t => t) hr
    _ ≤ Y ^ (k - 1) * B := hProd
  exact Nat.le_of_mul_le_mul_left hCmp (pow_pos hY _)

/-- If a prime factor leaves less than `Y^3`, and there are already at least
three prime factors, exactly two distinct factors remain after the tag. -/
theorem omega_eq_three_of_prime_cap {m p Y : ℕ} (hm : Squarefree m)
    (hp : p.Prime) (hd : p ∣ m) (hY : 0 < Y)
    (hRough : ∀ r ∈ m.primeFactors, Y ≤ r)
    (hThree : 3 ≤ m.primeFactorsList.length) (hCap : m < p * Y ^ 3) :
    m.primeFactorsList.length = 3 := by
  let S := m.primeFactors.erase p
  have hpMem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne_zero⟩
  have hCard : S.card + 1 = m.primeFactorsList.length := erased_primeFactors_card_succ hm hp hd
  have hExact : p * (∏ r ∈ S, r) = m :=
    (Finset.mul_prod_erase m.primeFactors (fun r => r) hpMem).trans
      (Nat.prod_primeFactors_of_squarefree hm)
  have hLow : Y ^ S.card ≤ ∏ r ∈ S, r :=
    Finset.pow_card_le_prod S (fun r => r) Y (fun r hr => hRough r (Finset.mem_erase.mp hr).2)
  have hShort : S.card < 3 := by
    by_contra! hLong
    have hPower := Nat.pow_le_pow_right hY hLong
    have hBound := Nat.mul_le_mul_left p (hPower.trans hLow)
    rw [hExact] at hBound
    exact hCap.not_ge hBound
  omega

/- The numerical bound uses the ordered-to-unordered factors 2!, 4!, ..., 10!. -/
theorem five_tail_budget :
    (35 : ℚ) *
      ((1 / 1000) ^ 2 / 2 + (1 / 1000) ^ 4 / 24 + (1 / 1000) ^ 6 / 720 +
        (1 / 1000) ^ 8 / 40320 + (1 / 1000) ^ 10 / 3628800) < 1751 / 100000000 := by
  norm_num

/-- The larger band uses the improved linear sieve coefficient. -/
theorem wider_five_tail_budget :
    (249 / 100 : ℚ) *
      ((4 / 1000) ^ 2 / 2 + (4 / 1000) ^ 4 / 24 + (4 / 1000) ^ 6 / 720 +
        (4 / 1000) ^ 8 / 40320 + (4 / 1000) ^ 10 / 3628800) < 1993 / 100000000 := by
  norm_num

#print axioms wider_five_tail_budget
#print axioms five_tail_budget
#print axioms cofactor_band_of_cap
#print axioms omega_eq_three_of_prime_cap

end Chen39LiouvilleFactorBand
