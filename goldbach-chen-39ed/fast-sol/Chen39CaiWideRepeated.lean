import Chen39RepeatedLongDivisor
import Chen39CaiSlidingBudget

namespace Chen39CaiWideRepeated

open Finset Chen39RepeatedLongDivisor
open scoped Classical
noncomputable section

def sixLabelStock (X : ℕ) : Finset ℕ :=
  (primeBand X (4 / 25) (19 / 100)).biUnion fun p =>
    marks p (primeBand X (1 / 200) (17 / 1000)) 6

def wideDebit (X q : ℕ) : Prop :=
  let t := q + 6
  t.primeFactorsList.length = 11 ∧
    ((q + 2).Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ q + 2 = r * s ∧
      (X : ℝ) ^ (1 / 13 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ (4 / 25 : ℝ)) ∧
    7 ≤ (smallMarkPrimes X t).card ∧
    ∃ p ∈ t.primeFactors,
      (X : ℝ) ^ (4 / 25 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (19 / 100 : ℝ)

theorem narrow_implies_wide {X q : ℕ} (hX : 1 < X) (hq : repeatedDebit X q) : wideDebit X q := by
  obtain ⟨hEleven, ⟨r, s, hr, hs, hrs, hProd, hrLo, hrHi⟩, hEight, hMid⟩ := hq
  have hCast : (1 : ℝ) < X := by exact_mod_cast hX
  refine ⟨hEleven, Or.inr ⟨r, s, hr, hs, hrs, hProd, hrLo, ?_⟩, by omega, hMid⟩
  exact hrHi.trans (Real.rpow_le_rpow_of_exponent_le hCast.le (by norm_num))

theorem seven_short_labels {X q : ℕ} (hX : 1 < X) (hq : wideDebit X q) :
    ∃ S : Finset ℕ, S.card = 7 ∧ S ⊆ sixLabelStock X ∧ ∀ D ∈ S,
      D ∣ (q + 6) ∧ (X : ℝ) ^ (1 / 7 : ℝ) < (D : ℝ) ∧
        (D : ℝ) ≤ (X : ℝ) ^ (73 / 250 : ℝ) := by
  obtain ⟨_, _, hSeven, p, hp, hpLo, hpHi⟩ := hq
  obtain ⟨P, hP, hCard⟩ := Finset.exists_subset_card_eq hSeven
  have hCast : (1 : ℝ) < X := by exact_mod_cast hX
  have hPF : P ⊆ (q + 6).primeFactors := fun _ h => (mem_filter.mp (hP h)).1
  have hpP : p ∉ P := by
    intro hp'
    have hU := (mem_filter.mp (hP hp')).2.2
    have hB : (X : ℝ) ^ (17 / 1000 : ℝ) < (X : ℝ) ^ (4 / 25 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hCast (by norm_num)
    exact (not_lt_of_ge (hpLo.trans hU)) hB
  have hLo : (X : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hCast (by norm_num : (1 / 7 : ℝ) < 4 / 25)).trans_le hpLo
  have hSmall : P ⊆ primeBand X (1 / 200) (17 / 1000) := by
    intro ℓ hℓ
    obtain ⟨hℓFactors, hℓBounds⟩ := mem_filter.mp (hP hℓ)
    exact mem_primeBand.mpr ⟨Nat.prime_of_mem_primeFactors hℓFactors, hℓBounds⟩
  refine ⟨marks p P 6, ?_, ?_, ?_⟩
  · rw [card_marks (Nat.prime_of_mem_primeFactors hp).pos
      (fun _ hℓ => Nat.prime_of_mem_primeFactors (hPF hℓ)), hCard]
    decide
  · intro D hD
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hD
    obtain ⟨hUP, hCardU⟩ := mem_powersetCard.mp hU
    exact mem_biUnion.mpr ⟨p, mem_primeBand.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpLo, hpHi⟩,
      mem_image.mpr ⟨U, mem_powersetCard.mpr ⟨hUP.trans hSmall, hCardU⟩, rfl⟩⟩
  · intro D hD
    obtain ⟨hLowD, hHighD⟩ := mem_marks_interval hPF hLo hpHi
      (fun ℓ hℓ => (mem_filter.mp (hP hℓ)).2.2) hD
    refine ⟨mem_marks_dvd hp hPF hpP hD, hLowD, hHighD.trans_eq ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X), ← Real.rpow_add (zero_lt_one.trans hCast)]
    congr 1
    norm_num

theorem seven_mul_card_le_mark_rows {X : ℕ} (hX : 1 < X) (A : Finset ℕ)
    (hA : ∀ q ∈ A, wideDebit X q) :
    7 * A.card ≤ ∑ D ∈ sixLabelStock X, (A.filter fun q => D ∣ q + 6).card := by
  have hAsSum (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ x ∈ S, if p x then (1 : ℕ) else 0 := by
    rw [sum_ite, sum_const_zero, add_zero]
    simp
  calc
    7 * A.card = ∑ _q ∈ A, (7 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ A, ((sixLabelStock X).filter fun D => D ∣ q + 6).card := by
      apply sum_le_sum
      intro q hq
      obtain ⟨S, hCard, hSub, hDvd⟩ := seven_short_labels hX (hA q hq)
      rw [← hCard]
      exact card_le_card fun D hD => mem_filter.mpr ⟨hSub hD, (hDvd D hD).1⟩
    _ = ∑ q ∈ A, ∑ D ∈ sixLabelStock X, if D ∣ q + 6 then 1 else 0 := by
      exact sum_congr rfl fun _ _ => hAsSum ..
    _ = ∑ D ∈ sixLabelStock X, ∑ q ∈ A, if D ∣ q + 6 then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun _ _ => (hAsSum ..).symm

theorem switch_budget :
    let variance : ℚ := 442 / 1000000
    let center : ℚ := 234 / 1000
    let meanInv (level : ℚ) := 1 / (level - center) +
      variance / ((level - center)^2 * (level - 292 / 1000))
    let common : ℚ := (172 / 1000) * (1224 / 1000)^6 / (7 * (Nat.factorial 6 : ℚ))
    (4999 / 10000 : ℚ) + 1 / 10^13 < 9999 / 20000 ∧
    (4179 / 10000 : ℚ) + 1 / 10^13 < (84 / 100) * (9999 / 20000) ∧
    (475 / 1000 : ℚ) * (1412 / 1000) < (671 / 1000) ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / (84 / 100) < (8 / 10) ∧
    (671 / 1000 : ℚ) * common * meanInv (4749 / 10000) < 33 / 100000 ∧
    (8 / 10 : ℚ) * (733 / 1000) * common * meanInv (3929 / 10000) < 44 / 100000 := by
  norm_num [Nat.factorial]

#print axioms narrow_implies_wide
#print axioms seven_short_labels
#print axioms seven_mul_card_le_mark_rows
#print axioms switch_budget

end
end Chen39CaiWideRepeated
