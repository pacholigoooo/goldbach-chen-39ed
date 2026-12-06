import Chen39P10ShapeTrims

/-! Distinct complementary divisor labels for an eleven-factor band, the
exact semiprime switch window, and a transfer interface for its analytic cost. -/

namespace Chen39RepeatedLongDivisor

open Finset Filter
open Chen39P10ShapeTrims Chen39OddBuchstabCuts
open Chen39P11QuotientOmega
open Chen39TrueChenShiftTransfer Chen39CofactorChenCore
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical

noncomputable section

def marks (p : ℕ) (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (P.powersetCard j).image fun S => p * ∏ ℓ ∈ S, ℓ

theorem card_marks {p : ℕ} {P : Finset ℕ} (hp : 0 < p)
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (j : ℕ) : (marks p P j).card = P.card.choose j := by
  rw [marks, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro S hS T hT h
  have hST : (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ T, ℓ := Nat.eq_of_mul_eq_mul_left hp h
  have hS' (ℓ : ℕ) (hℓ : ℓ ∈ S) : ℓ.Prime :=
    hP ℓ ((Finset.mem_powersetCard.mp hS).1 hℓ)
  have hT' (ℓ : ℕ) (hℓ : ℓ ∈ T) : ℓ.Prime :=
    hP ℓ ((Finset.mem_powersetCard.mp hT).1 hℓ)
  simpa only [Nat.primeFactors_prod hS', Nat.primeFactors_prod hT'] using
    congrArg Nat.primeFactors hST

theorem mem_marks_dvd {p t D j : ℕ} {P : Finset ℕ} (hp : p ∈ t.primeFactors)
    (hP : P ⊆ t.primeFactors) (hpP : p ∉ P) (hD : D ∈ marks p P j) : D ∣ t := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hD
  have hSP := (Finset.mem_powersetCard.mp hS).1
  have hNot : p ∉ S := fun h => hpP (hSP h)
  have hSub : insert p S ⊆ t.primeFactors := by
    intro ℓ hℓ
    rcases Finset.mem_insert.mp hℓ with rfl | hℓ
    · exact hp
    · exact hP (hSP hℓ)
  have hProd := (Finset.prod_dvd_prod_of_subset _ _ id hSub).trans (Nat.prod_primeFactors_dvd t)
  simpa only [Finset.prod_insert hNot, id_eq] using hProd

theorem mem_marks_interval {p t j D : ℕ} {P : Finset ℕ} {A B C : ℝ}
    (hP : P ⊆ t.primeFactors) (hLo : A < (p : ℝ))
    (hHi : (p : ℝ) ≤ B) (hBound : ∀ ℓ ∈ P, (ℓ : ℝ) ≤ C) (hD : D ∈ marks p P j) :
    A < (D : ℝ) ∧ (D : ℝ) ≤ B * C ^ j := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨hSP, hCard⟩ := Finset.mem_powersetCard.mp hS
  have hOne : 1 ≤ ∏ ℓ ∈ S, ℓ :=
    Finset.one_le_prod fun ℓ hℓ => (Nat.prime_of_mem_primeFactors (hP (hSP hℓ))).one_lt.le
  have hLo' : p ≤ p * ∏ ℓ ∈ S, ℓ := by
    simpa only [mul_one] using Nat.mul_le_mul_left p hOne
  have hProduct : (∏ ℓ ∈ S, (ℓ : ℝ)) ≤ C ^ j := by
    rw [← hCard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ℓ hℓ => hBound ℓ (hSP hℓ)
  refine ⟨hLo.trans_le (Nat.cast_le.mpr hLo'), ?_⟩
  push_cast
  exact mul_le_mul hHi hProduct (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    ((Nat.cast_nonneg p).trans hHi)

/-- Different short divisors give different complements on the same positive integer. -/
theorem distinct_complements {t D E : ℕ} (ht : 0 < t) (hD : D ∣ t) (hE : E ∣ t)
    (hne : D ≠ E) : t / D ≠ t / E := by
  intro h
  have h₁ := Nat.mul_div_cancel' hD
  have h₂ := Nat.mul_div_cancel' hE
  have hPos : 0 < t / D := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h₁
    omega
  apply hne
  apply Nat.eq_of_mul_eq_mul_right hPos
  rw [h₁, h, h₂]

def smallMarkPrimes (X t : ℕ) : Finset ℕ := t.primeFactors.filter fun p =>
  (X : ℝ) ^ (1 / 200 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (17 / 1000 : ℝ)

def primeBand (X : ℕ) (lo hi : ℝ) : Finset ℕ :=
  (Nat.floor ((X : ℝ) ^ hi)).primesLE.filter fun p => (X : ℝ) ^ lo ≤ (p : ℝ)

theorem mem_primeBand {X p : ℕ} {lo hi : ℝ} : p ∈ primeBand X lo hi ↔
    p.Prime ∧ (X : ℝ) ^ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ hi := by
  rw [primeBand, mem_filter, Nat.mem_primesLE, Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) hi)]
  tauto

def shortLabelStock (X : ℕ) : Finset ℕ :=
  (primeBand X (4 / 25) (19 / 100)).biUnion fun p =>
    marks p (primeBand X (1 / 200) (17 / 1000)) 7

def repeatedDebit (X q : ℕ) : Prop :=
  let t := q + 6
  t.primeFactorsList.length = 11 ∧
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ q + 2 = r * s ∧
      (X : ℝ) ^ (1 / 13 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ (13 / 100 : ℝ)) ∧
    8 ≤ (smallMarkPrimes X t).card ∧
    ∃ p ∈ t.primeFactors,
      (X : ℝ) ^ (4 / 25 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (19 / 100 : ℝ)

/-- Seven-of-eight repeated labels satisfy the smaller cap used in the switch. -/
theorem repeated_short_stock_labels {X q : ℕ} (hX : 1 < X) (hq : repeatedDebit X q) :
    ∃ S : Finset ℕ, S.card = 8 ∧ S ⊆ shortLabelStock X ∧ ∀ D ∈ S,
      D ∣ (q + 6) ∧ (X : ℝ) ^ (1 / 7 : ℝ) < (D : ℝ) ∧
        (D : ℝ) ≤ (X : ℝ) ^ (309 / 1000 : ℝ) := by
  obtain ⟨_, _, hEight, p, hp, hpLo, hpHi⟩ := hq
  obtain ⟨P, hP, hCard⟩ := Finset.exists_subset_card_eq hEight
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hPF : P ⊆ (q + 6).primeFactors := fun _ h => (Finset.mem_filter.mp (hP h)).1
  have hpP : p ∉ P := by
    intro h
    have hU := (Finset.mem_filter.mp (hP h)).2.2
    have hB : (X : ℝ) ^ (17 / 1000 : ℝ) < (X : ℝ) ^ (4 / 25 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hX' (by norm_num)
    exact (not_lt_of_ge (hpLo.trans hU)) hB
  have hLo : (X : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hX' (by norm_num : (1 / 7 : ℝ) < 4 / 25)).trans_le hpLo
  refine ⟨marks p P 7, ?_, ?_, ?_⟩
  · rw [card_marks (Nat.prime_of_mem_primeFactors hp).pos
      (fun _ hℓ => Nat.prime_of_mem_primeFactors (hPF hℓ)), hCard]
    decide
  · intro D hD
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hSP, hSC⟩ := Finset.mem_powersetCard.mp hS
    have hPB : P ⊆ primeBand X (1 / 200) (17 / 1000) := by
      intro ℓ hℓ
      obtain ⟨hℓPrime, hℓBounds⟩ := Finset.mem_filter.mp (hP hℓ)
      exact mem_primeBand.mpr ⟨Nat.prime_of_mem_primeFactors hℓPrime, hℓBounds⟩
    exact Finset.mem_biUnion.mpr ⟨p, mem_primeBand.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpLo, hpHi⟩,
      Finset.mem_image.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hSP.trans hPB, hSC⟩, rfl⟩⟩
  · intro D hD
    have hD' := mem_marks_interval hPF hLo hpHi
      (fun ℓ hℓ => (Finset.mem_filter.mp (hP hℓ)).2.2) hD
    refine ⟨mem_marks_dvd hp hPF hpP hD, hD'.1, hD'.2.trans_eq ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀, ← Real.rpow_add (zero_lt_one.trans hX')]
    congr 1
    norm_num

theorem repeated_short_labels {X q : ℕ} (hX : 1 < X) (hq : repeatedDebit X q) :
    ∃ S : Finset ℕ, S.card = 8 ∧ ∀ D ∈ S,
      D ∣ (q + 6) ∧ (X : ℝ) ^ (1 / 7 : ℝ) < (D : ℝ) ∧
        (D : ℝ) ≤ (X : ℝ) ^ (309 / 1000 : ℝ) := by
  obtain ⟨S, hCard, _, hDiv⟩ := repeated_short_stock_labels hX hq
  exact ⟨S, hCard, hDiv⟩

/-- The common label stock counts every point of this part of the old stock at least eight times. -/
theorem eight_mul_card_le_mark_rows {X : ℕ} (hX : 1 < X) (A : Finset ℕ)
    (hA : ∀ q ∈ A, repeatedDebit X q) :
    8 * A.card ≤ ∑ D ∈ shortLabelStock X, (A.filter fun q => D ∣ q + 6).card := by
  calc
    8 * A.card = ∑ q ∈ A, (8 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ A, ((shortLabelStock X).filter fun D => D ∣ q + 6).card := by
      apply sum_le_sum
      intro q hq
      obtain ⟨S, hCard, hSub, hDiv⟩ := repeated_short_stock_labels hX (hA q hq)
      rw [← hCard]
      exact card_le_card fun D hD => Finset.mem_filter.mpr ⟨hSub hD, (hDiv D hD).1⟩
    _ = _ := by
      have hCardSum (B : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
          (B.filter P).card = ∑ x ∈ B, if P x then (1 : ℕ) else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        simp
      calc
        _ = ∑ q ∈ A, ∑ D ∈ shortLabelStock X, if D ∣ q + 6 then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro q _
          exact hCardSum (shortLabelStock X) (fun D => D ∣ q + 6)
        _ = ∑ D ∈ shortLabelStock X, ∑ q ∈ A, if D ∣ q + 6 then (1 : ℕ) else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro D _
          exact (hCardSum A (fun q => D ∣ q + 6)).symm

theorem switch_window {r s q L U : ℕ} (hr : 0 < r) (hqs : q + 2 = r * s) :
    (L < q ∧ q ≤ U) ↔ ((L + 2) / r < s ∧ s ≤ (U + 2) / r) := by
  rw [Nat.div_lt_iff_lt_mul hr, Nat.le_div_iff_mul_le hr, mul_comm s r, ← hqs]
  omega

theorem switch_mark_coprime {r s q D : ℕ} (hr : r.Prime) (h7 : 7 < r)
    (hqs : q + 2 = r * s) (hD : D ∣ q + 6) : Nat.Coprime r D := by
  rw [hr.coprime_iff_not_dvd]
  intro hrd
  have hm : r ∣ q + 2 := ⟨s, hqs⟩
  have ht : r ∣ (q + 2) + 4 := by
    simpa only [show q + 2 + 4 = q + 6 by omega] using hrd.trans hD
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < r))
    ((Nat.dvd_add_iff_right hm).mpr ht)

theorem shifted_wheel_unit {b : ℕ} (hb : b = 11 ∨ b = 311 ∨ b = 347 ∨ b = 647) :
    Nat.Coprime (b + 2) 1050 := by
  rcases hb with rfl | rfl | rfl | rfl <;> decide

/-- All support factors participate in the same modulus. -/
theorem switch_exponents :
    (309 / 1000 : ℚ) + 1009 / 10000 + 1 / 40 + 1 / 10^13 <
      (87 / 100) * (9999 / 20000) ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / ((1009 / 10000) * (87 / 100)) < 8 := by
  norm_num

theorem label_budget :
    (525 / 1000 : ℚ) * (173 / 1000) * (1224 / 1000)^7 / (Nat.factorial 7 : ℚ) < 8 / 100000 ∧
      (1 / 2400 : ℚ) < 1 / 2000 - 8 / 100000 := by
  norm_num [Nat.factorial]

theorem widened_switch_exponents :
    (292 / 1000 : ℚ) + 1009 / 10000 + 1 / 40 + 1 / 10^13 <
      (84 / 100) * (9999 / 20000) ∧
    (2029 / 10000 : ℚ) / 3 < 1 / 13 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / (84 / 100) < 8 / 10 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / ((1009 / 10000) * (84 / 100)) < 8 := by
  norm_num

theorem seven_mark_budget :
    let H : ℚ := (733 / 1000) * (172 / 1000) * (1224 / 1000)^6 / ((Nat.factorial 6 : ℚ) * 7)
    let R : ℚ := 1 / (1589 / 10000) + (45 / 100000) / ((1589 / 10000)^2 * (1009 / 10000))
    (8 / 7 : ℚ) * (733 / 1000) * (173 / 1000) * (1224 / 1000)^6 /
        (Nat.factorial 6 : ℚ) < 68 / 100000 ∧
    ((3 / 100 : ℚ)^2 + 6 * (12 / 1000)^2) / 4 + (1 / 1000)^2 < 45 / 100000 ∧
    (233 / 1000 : ℚ) < (3 / 100) / (172 / 1000) + 6 * (12 / 1000) / (1224 / 1000) ∧
    (3 / 100 : ℚ) / (1715 / 10000) + 6 * (12 / 1000) / (1221 / 1000) < 234 / 1000 ∧
    R < 6470 / 1000 ∧
    (8 / 10 : ℚ) * H * (6470 / 1000) < 44 / 100000 ∧
    (1 / 17000 : ℚ) < 1 / 2000 - 44 / 100000 := by
  norm_num [Nat.factorial]

def switchRights (a b X Z : ℕ) : Finset ℕ :=
  (narrowRights a b X Z).filter fun q => ¬ repeatedDebit X q

theorem switch_rights_subset_shift (a b X Z : ℕ) : switchRights a b X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (narrower_subset_shift ..)

/-- A row-wise analytic debit on the same physical support is enough to feed
the existing simultaneous Chen transfer in each selected wheel class. -/
theorem relative_supply_after_switch {a b : ℕ} {targets : ℕ → Finset ℕ} {m : ℝ} (hm : 0 < m)
    (M : ℕ → ℕ → ℝ)
    (hRows : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let Z := powerFloor X certifiedEta
      let S := roughFiber X n Z (narrowRights a b X Z)
      0 ≤ M X n ∧ m * (X : ℝ) * density (rightRoots n) Z ≤ M X n ∧
        M X n / 2000 ≤ (S.card : ℝ) ∧
        ((S.filter (repeatedDebit X)).card : ℝ) ≤ 8 * M X n / 100000) :
    RelativeRoughSupply certifiedEta targets (switchRights a b) := by
  refine ⟨m / 2400, by positivity, ?_⟩
  filter_upwards [hRows] with X hX
  intro n hn Z
  obtain ⟨hNN, hScale, hOld, hDebit⟩ := hX n hn
  let S := roughFiber X n Z (narrowRights a b X Z)
  change M X n / 2000 ≤ (S.card : ℝ) at hOld
  change ((S.filter (repeatedDebit X)).card : ℝ) ≤ 8 * M X n / 100000 at hDebit
  have hSplit : ((S.filter (repeatedDebit X)).card : ℝ) +
      ((S.filter fun q => ¬ repeatedDebit X q).card : ℝ) = S.card := by
    exact_mod_cast S.card_filter_add_card_filter_not (repeatedDebit X)
  have hEq : roughFiber X n Z (switchRights a b X Z) = S.filter fun q => ¬ repeatedDebit X q := by
    ext q
    simp only [S, roughFiber, switchRights, mem_filter]
    tauto
  rw [hEq]
  calc
    _ = (m * (X : ℝ) * density (rightRoots n) Z) / 2400 := by ring
    _ ≤ M X n / 2400 := div_le_div_of_nonneg_right hScale (by norm_num)
    _ ≤ _ := by linarith only [hOld, hDebit, hSplit, hNN]

#print axioms card_marks
#print axioms mem_marks_dvd
#print axioms distinct_complements
#print axioms repeated_short_labels
#print axioms eight_mul_card_le_mark_rows
#print axioms switch_window
#print axioms switch_mark_coprime
#print axioms shifted_wheel_unit
#print axioms switch_exponents
#print axioms label_budget
#print axioms widened_switch_exponents
#print axioms seven_mark_budget
#print axioms relative_supply_after_switch

end
end Chen39RepeatedLongDivisor
