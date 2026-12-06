import ChenNearRightProductSquarefree
import Chen39SymmetricSquareSieve
import ChenNearRowCRT

/-!
Forcing two distinct prime divisors of the sixth form is compatible with
the genuine Chen rows. Once the sixth form is squarefree and larger than
the product of the two primes, its second Mangoldt weight vanishes.
-/

namespace Chen39RightWeightZero

open Finset ArithmeticFunction ChenNearRowCRT
open Chen39SymmetricSquareSieve
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve
open private ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows
open private ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenNearRightProductSquarefree.largePrimeDivisors
  ChenNearRightProductSquarefree.large_prime_card_le from ChenNearRightProductSquarefree

/-- Two distinct prime marks and a nontrivial cofactor annihilate the second
Mangoldt weight on a squarefree integer. -/
theorem lambdaTwo_zero_of_two_marks {t r s : ℕ} (ht : Squarefree t)
    (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s) (hrd : r ∣ t) (hsd : s ∣ t)
    (hSize : r * s < t) : lambdaTwo t = 0 := by
  have hprod := ((Nat.coprime_primes hr hs).mpr hne).mul_dvd_of_dvd_of_dvd hrd hsd
  obtain ⟨k, htk⟩ := hprod
  have hk : 1 < k := by
    by_contra! h
    exact hSize.not_ge (htk ▸
      (Nat.mul_le_mul_left (r * s) h).trans_eq (Nat.mul_one _))
  have hCard : 2 < cardFactors t := by
    rw [htk, cardFactors_mul (Nat.mul_pos hr.pos hs.pos).ne' (by omega),
      cardFactors_mul hr.ne_zero hs.ne_zero,
      cardFactors_eq_one_iff_prime.mpr hr, cardFactors_eq_one_iff_prime.mpr hs]
    have hK := cardFactors_pos_iff_one_lt.mpr hk
    omega
  refine le_antisymm (le_of_not_gt ?_) (Chen39SymmetricSquareSieve.lambdaTwo_nonneg t)
  intro hPositive
  have h := Chen39SymmetricSquareSieve.lambdaTwo_support ht hPositive
  rw [cardFactors_apply] at hCard
  exact hCard.not_ge h

private theorem coprime_row_modulus_of_large_prime {z r : ℕ} (hz : 150 ≤ z)
    (hr : r.Prime) (hR : z < r) : (rowModulus z).Coprime r := by
  have hbase : r.Coprime 150 := hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (hz.trans_lt hR))
  have hprod : r.Coprime (∏ p ∈ largePrimes z, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    have ⟨hpz, hpP⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact (Nat.coprime_primes hr hpP).mpr (ne_of_gt (hpz.trans_lt hR))
  exact (hbase.mul_right hprod).symm

private theorem four_coprime_of_minus_six {n a b r : ℕ} (hr : r.Prime) (hR : 7 < r)
    (hSum : a + b ≡ n [MOD r]) (hSix : r ∣ b + 6)
    (hL : ¬ r ∣ n + 6) (hL₂ : ¬ r ∣ n + 8) :
    (a * (a + 2) * b * (b + 2)).Coprime r := by
  have hZero := Nat.modEq_zero_iff_dvd.mpr hSix
  have ha : a ≡ n + 6 [MOD r] := by
    have h₁ : a + (b + 6) ≡ a [MOD r] := by simpa only [Nat.add_zero] using hZero.add_left a
    have h₂ : a + (b + 6) ≡ n + 6 [MOD r] := by
      simpa only [Nat.add_assoc] using hSum.add_right 6
    exact h₁.symm.trans h₂
  have ha₂ : a + 2 ≡ n + 8 [MOD r] := by
    simpa only [Nat.add_assoc] using ha.add_right 2
  have hca : a.Coprime r := ChenAllResidueRows.coprime_of_congruent ha
    (hr.coprime_iff_not_dvd.mpr hL).symm
  have hca₂ : (a + 2).Coprime r := ChenAllResidueRows.coprime_of_congruent ha₂
    (hr.coprime_iff_not_dvd.mpr hL₂).symm
  have hcb : r.Coprime b := hr.coprime_iff_not_dvd.mpr fun hb =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) (by omega : 6 < r)
      (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hSix hb)
  have hcb₂ : r.Coprime (b + 2) := hr.coprime_iff_not_dvd.mpr fun hb =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < r)
      (by
        have h := Nat.dvd_sub hSix hb
        rwa [show b + 6 - (b + 2) = 4 by omega] at h)
  exact (((hca.symm.mul_right hca₂.symm).mul_right hcb).mul_right hcb₂).symm

/-- Each retained base residue lifts to an admissible genuine Chen row on
which both marked primes divide the sixth form. -/
theorem lift_row_with_two_marks {z n b r s : ℕ} (hz : 150 ≤ z) (hn : n % 6 = 4)
    (hb : b ∈ rightRows z n) (hr : r.Prime) (hs : s.Prime)
    (hR : z < r) (hS : z < s) (hrL : ¬ r ∣ n + 6) (hrL₂ : ¬ r ∣ n + 8)
    (hsL : ¬ s ∣ n + 6) (hsL₂ : ¬ s ∣ n + 8) :
    let D := rowModulus z
    let d := D * (r * s)
    ∃ B : ℕ, ChenPowerRows.admissible d n ((n + d - B) % d) B ∧
      B % D = b ∧ ∀ q : ℕ, q % d = B → q % D = b ∧ r * s ∣ q + 6 := by
  dsimp only
  let D := rowModulus z
  let d := D * (r * s)
  let a := (n + D - b) % D
  have hD : 0 < D := rowModulus_pos z
  have hRS : 0 < r * s := Nat.mul_pos hr.pos hs.pos
  have hd : 0 < d := Nat.mul_pos hD hRS
  have hdr : D.Coprime (r * s) :=
    (coprime_row_modulus_of_large_prime hz hr hR).mul_right
      (coprime_row_modulus_of_large_prime hz hs hS)
  let B : ℕ := Nat.chineseRemainder hdr b (r * s - 6)
  have hBd : B < d := Nat.chineseRemainder_lt_mul hdr _ _ hD.ne' hRS.ne'
  have hBD : B ≡ b [MOD D] := (Nat.chineseRemainder hdr b (r * s - 6)).property.1
  have hBRS : B ≡ r * s - 6 [MOD r * s] :=
    (Nat.chineseRemainder hdr b (r * s - 6)).property.2
  have hSize : 6 ≤ r * s := (show 6 ≤ r by omega).trans (Nat.le_mul_of_pos_right _ hs.pos)
  have hB₆ : r * s ∣ B + 6 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := hBRS.add_right 6
    rw [Nat.sub_add_cancel hSize] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  let A := (n + d - B) % d
  have hSum : A + B ≡ n [MOD d] := by
    have h := (Nat.mod_modEq (n + d - B) d).add_right B
    rw [Nat.sub_add_cancel (by omega : B ≤ n + d)] at h
    exact h.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
  obtain ⟨hOld, _⟩ := rightRow_certificate hn hb
  obtain ⟨_, hbLt, hBase, hOldSum⟩ := hOld
  have hDA : A ≡ a [MOD D] := hBD.add_right_cancel
    ((hSum.of_dvd (dvd_mul_right D (r * s))).trans hOldSum)
  have hcD : (A * (A + 2) * B * (B + 2)).Coprime D :=
    ChenAllResidueRows.coprime_of_congruent (ChenNearRightRows.four_congruent hDA hBD) hBase
  have hcR := four_coprime_of_minus_six hr (by omega)
    (hSum.of_dvd ((dvd_mul_right r s).trans (dvd_mul_left (r * s) D)))
    ((dvd_mul_right r s).trans hB₆) hrL hrL₂
  have hcS := four_coprime_of_minus_six hs (by omega)
    (hSum.of_dvd ((dvd_mul_left s r).trans (dvd_mul_left (r * s) D)))
    ((dvd_mul_left s r).trans hB₆) hsL hsL₂
  have hBD' : B % D = b % D := hBD
  have hB₀ : B % D = b := hBD'.trans (Nat.mod_eq_of_lt hbLt)
  refine ⟨B, ⟨Nat.mod_lt _ hd, hBd, hcD.mul_right (hcR.mul_right hcS), hSum.symm⟩, hB₀, ?_⟩
  intro q hq
  have hEq : q ≡ B [MOD d] := hq.trans (Nat.mod_eq_of_lt hBd).symm
  have hqD : q % D = B % D := hEq.of_dvd (dvd_mul_right D (r * s))
  exact ⟨hqD.trans hB₀,
    Nat.modEq_zero_iff_dvd.mp (((hEq.of_dvd (dvd_mul_left (r * s) D)).add_right 6).trans
      (Nat.modEq_zero_iff_dvd.mpr hB₆))⟩

noncomputable def hitPairs (t : ℕ) (P Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ Q).filter (fun rs => rs.1 ∣ t ∧ rs.2 ∣ t)

/-- The multiplicity of the labels is bounded independently of the scale. -/
theorem hit_pair_card_le {X t : ℕ} {ε : ℝ} (hX : 1 < X) (ht : 0 < t) (hSize : t ≤ X ^ 2)
    (hε : 0 < ε) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ (X : ℝ) ^ ε < (p : ℝ))
    (hQ : ∀ p ∈ Q, p.Prime ∧ (X : ℝ) ^ ε < (p : ℝ)) :
    ((hitPairs t P Q).card : ℝ) ≤ (2 / ε) ^ 2 := by
  let A := ChenNearRightProductSquarefree.largePrimeDivisors X t ε
  have hSub : hitPairs t P Q ⊆ A ×ˢ A := by
    intro rs hrs
    obtain ⟨hmem, hd, he⟩ := mem_filter.mp hrs
    obtain ⟨hp, hq⟩ := mem_product.mp hmem
    obtain ⟨hR, hRsize⟩ := hP _ hp
    obtain ⟨hS, hSsize⟩ := hQ _ hq
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hR, hd, ht.ne'⟩, hRsize⟩,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hS, he, ht.ne'⟩, hSsize⟩⟩
  calc
    _ ≤ ((A ×ˢ A).card : ℝ) := Nat.cast_le.mpr (card_le_card hSub)
    _ = (A.card : ℝ) ^ 2 := by simp [pow_two]
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (ChenNearRightProductSquarefree.large_prime_card_le hX ht hSize hε) 2

/-- Endpoints having at least one label in each of the two bands. -/
noncomputable def markedEndpoints (S P Q : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => (hitPairs (q + 6) P Q).Nonempty)

/-- Summing the certified row counts over the two prime labels loses only a
fixed factor when the distinct endpoints are recovered. -/
theorem labelled_sum_le_distinct_bound {X : ℕ} {ε : ℝ} (hX : 1 < X) (hε : 0 < ε)
    {S P Q : Finset ℕ} (hS : ∀ q ∈ S, q + 6 ≤ X ^ 2)
    (hP : ∀ p ∈ P, p.Prime ∧ (X : ℝ) ^ ε < (p : ℝ))
    (hQ : ∀ p ∈ Q, p.Prime ∧ (X : ℝ) ^ ε < (p : ℝ)) :
    (∑ rs ∈ P ×ˢ Q, (((S.filter (fun q => rs.1 ∣ q + 6 ∧ rs.2 ∣ q + 6)).card) : ℝ)) ≤
      (2 / ε) ^ 2 * ((markedEndpoints S P Q).card : ℝ) := by
  let T := markedEndpoints S P Q
  let f (q : ℕ) (rs : ℕ × ℕ) : ℝ := if rs.1 ∣ q + 6 ∧ rs.2 ∣ q + 6 then 1 else 0
  have hFirst (rs : ℕ × ℕ) :
      ((S.filter (fun q => rs.1 ∣ q + 6 ∧ rs.2 ∣ q + 6)).card : ℝ) = ∑ q ∈ S, f q rs := by
    dsimp only [f]
    rw [← sum_filter]
    simp
  have hSecond (q : ℕ) : (∑ rs ∈ P ×ˢ Q, f q rs) = ((hitPairs (q + 6) P Q).card : ℝ) := by
    dsimp only [f]
    rw [← sum_filter]
    simp [hitPairs]
  calc
    _ = ∑ rs ∈ P ×ˢ Q, ∑ q ∈ S, f q rs := by simp only [hFirst]
    _ = ∑ q ∈ S, ∑ rs ∈ P ×ˢ Q, f q rs := sum_comm
    _ = ∑ q ∈ S, ((hitPairs (q + 6) P Q).card : ℝ) := by simp only [hSecond]
    _ = ∑ q ∈ T, ((hitPairs (q + 6) P Q).card : ℝ) := by
      symm
      apply sum_subset (show T ⊆ S from filter_subset _ _)
      intro q hqS hq
      have hempty : hitPairs (q + 6) P Q = ∅ := by
        by_contra! he
        exact hq (mem_filter.mpr ⟨hqS, he⟩)
      simp only [hempty, card_empty, Nat.cast_zero]
    _ ≤ ∑ _q ∈ T, (2 / ε) ^ 2 := by
      apply sum_le_sum
      intro q hq
      exact hit_pair_card_le hX (by omega) (hS q (mem_filter.mp hq).1) hε hP hQ
    _ = _ := by simp [T, mul_comm]

#print axioms Chen39RightWeightZero.labelled_sum_le_distinct_bound
#print axioms Chen39RightWeightZero.lambdaTwo_zero_of_two_marks
#print axioms Chen39RightWeightZero.lift_row_with_two_marks
#print axioms Chen39RightWeightZero.hit_pair_card_le

end Chen39RightWeightZero

