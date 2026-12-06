import Mathlib

namespace Chen39CenterReverseBudget

open Finset ArithmeticFunction

noncomputable section

def term (w d : ℕ) : ℝ :=
  (moebius d : ℝ) * Real.log ((w / d : ℕ) : ℝ)

theorem mangoldt_divisors (w : ℕ) :
    vonMangoldt w = ∑ d ∈ w.divisors, term w d := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  change (∑ x ∈ w.divisorsAntidiagonal, (moebius x.1 : ℝ) * log x.2) = _
  simp only [log_apply]
  exact Nat.sum_divisorsAntidiagonal (fun d m => (moebius d : ℝ) * Real.log m)

private theorem quotient_eq {w d : ℕ} (hd : d ∈ w.divisors) :
    w / (w / d) = d := by
  obtain ⟨hDiv, hW⟩ := Nat.mem_divisors.mp hd
  have hw := Nat.pos_of_ne_zero hW
  have hPos : 0 < w / d := Nat.div_pos (Nat.le_of_dvd hw hDiv)
    (Nat.pos_of_dvd_of_pos hDiv hw)
  calc
    w / (w / d) = ((w / d) * d) / (w / d) :=
      congrArg (fun n : ℕ => n / (w / d)) (Nat.div_mul_cancel hDiv).symm
    _ = d := Nat.mul_div_cancel_left d hPos

private theorem quotient_mem {w d : ℕ} (hd : d ∈ w.divisors) :
    w / d ∈ w.divisors := by
  obtain ⟨hDiv, hW⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hDiv, hW⟩

/-- In the reversed half the cofactor one contributes zero. This identity
retains natural divisors and hence also retains squares. -/
theorem mangoldt_split_reversed (w D : ℕ) :
    vonMangoldt w =
      (∑ d ∈ w.divisors.filter (· ≤ D), term w d) +
      ∑ m ∈ w.divisors.filter (fun m => 1 < m ∧ D < w / m),
        (moebius (w / m) : ℝ) * Real.log m := by
  have hRev :
      (∑ d ∈ w.divisors.filter (D < ·), term w d) =
      ∑ m ∈ w.divisors.filter (fun m => D < w / m), (moebius (w / m) : ℝ) * Real.log m := by
    apply sum_bij (fun d _ => w / d)
    · intro d hd
      obtain ⟨hd, hD⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨quotient_mem hd, by rwa [quotient_eq hd]⟩
    · intro d hd e he h
      rw [← quotient_eq (mem_filter.mp hd).1, ← quotient_eq (mem_filter.mp he).1, h]
    · intro m hm
      obtain ⟨hm, hD⟩ := mem_filter.mp hm
      exact ⟨w / m, mem_filter.mpr ⟨quotient_mem hm, hD⟩, quotient_eq hm⟩
    · intro d hd
      rw [quotient_eq (mem_filter.mp hd).1]
      rfl
  have hDrop :
      (∑ m ∈ w.divisors.filter (fun m => 1 < m ∧ D < w / m),
        (moebius (w / m) : ℝ) * Real.log m) =
      ∑ m ∈ w.divisors.filter (fun m => D < w / m), (moebius (w / m) : ℝ) * Real.log m := by
    apply sum_subset
    · intro m hm
      obtain ⟨hm, _, hD⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm, hD⟩
    · intro m hm hNot
      obtain ⟨hm, hD⟩ := mem_filter.mp hm
      have h1 : ¬ 1 < m := fun h => hNot (mem_filter.mpr ⟨hm, h, hD⟩)
      have hPos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm)
        (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hm))
      have : m = 1 := by omega
      simp [this]
  rw [mangoldt_divisors, hDrop, ← hRev]
  simpa only [not_le] using (sum_filter_add_sum_filter_not w.divisors (· ≤ D) (term w)).symm

/-- Group the reversed half by its cofactor without moving the original
argument of the weight. The upper cofactor uses the strict divisor cutoff. -/
theorem weighted_mangoldt_split (I : Finset ℕ) (g : ℕ → ℝ) (w : ℕ → ℕ)
    (D V : ℕ) (hV : ∀ k ∈ I, w k ≤ V) :
    (∑ k ∈ I, g k * vonMangoldt (w k)) =
      (∑ k ∈ I, g k * ∑ d ∈ (w k).divisors.filter (· ≤ D), term (w k) d) +
      ∑ m ∈ Icc 2 (V / (D + 1)), Real.log (m : ℝ) *
        ∑ k ∈ I.filter (fun k => m ∈ (w k).divisors ∧ D < w k / m),
          g k * (moebius (w k / m) : ℝ) := by
  have hFilter (k : ℕ) (hk : k ∈ I) :
      (w k).divisors.filter (fun m => 1 < m ∧ D < w k / m) =
      (Icc 2 (V / (D + 1))).filter (fun m => m ∈ (w k).divisors ∧ D < w k / m) := by
    ext m
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨hm, hm₂, hmD⟩
      have hd := Nat.dvd_of_mem_divisors hm
      have hProd : m * (D + 1) ≤ V :=
        (Nat.mul_le_mul_left m (Nat.succ_le_of_lt hmD)).trans ((Nat.mul_div_cancel' hd).le.trans (hV k hk))
      exact ⟨⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mpr hProd⟩, hm, hmD⟩
    · rintro ⟨⟨hm₂, _⟩, hm, hmD⟩
      exact ⟨hm, by omega, hmD⟩
  simp_rw [mangoldt_split_reversed _ D, mul_add, sum_add_distrib]
  congr 1
  calc
    _ = ∑ k ∈ I, ∑ m ∈ Icc 2 (V / (D + 1)),
        if m ∈ (w k).divisors ∧ D < w k / m then
          Real.log (m : ℝ) * (g k * (moebius (w k / m) : ℝ)) else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [hFilter k hk, sum_filter, mul_sum]
      apply sum_congr rfl
      intro m _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [sum_filter, mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp

end

def smallCofactors (q B : ℕ) : Finset ℕ := (Icc 2 B).filter (·.Coprime q)

noncomputable def debit (q B : ℕ) : ℝ :=
  ∑ m ∈ smallCofactors q B, Real.log (m : ℝ) / (m.totient : ℝ)

/-- A rational upper bound for the weighted cost of one cofactor. -/
def debitRat (q B : ℕ) : ℚ :=
  ∑ m ∈ smallCofactors q B, (7 / 10 : ℚ) * (Nat.log 2 (m - 1) + 1 : ℕ) / m.totient

private theorem log_le_rational_dyadic {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m : ℝ) ≤ (7 / 10 : ℝ) * (Nat.log 2 (m - 1) + 1 : ℕ) := by
  let j := Nat.log 2 (m - 1) + 1
  have hNat : m ≤ 2 ^ j := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (m - 1)
    change m - 1 < 2 ^ j at h
    omega
  have hR : (m : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hNat
  have hPos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTwo : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.log ((2 : ℝ) ^ j) := Real.log_le_log hPos hR
    _ = (j : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (j : ℝ) * (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left hTwo (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem debit_le_debitRat (q B : ℕ) : debit q B ≤ (debitRat q B : ℝ) := by
  unfold debit debitRat
  push_cast
  apply sum_le_sum
  intro m hm
  have hLow := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h := log_le_rational_dyadic hLow
  push_cast at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem debitRat_30 : debitRat 30 101 ≤ 49 / 16 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem debitRat_210 : debitRat 210 293 ≤ 31 / 8 := by decide +kernel

theorem reserve_30 : (65 / 64 : ℝ) ≤ 25 / 2 - (15 / 4) * debit 30 101 := by
  have hRat : (debitRat 30 101 : ℝ) ≤ ((49 / 16 : ℚ) : ℝ) := by exact_mod_cast debitRat_30
  have h : debit 30 101 ≤ (49 / 16 : ℝ) :=
    (debit_le_debitRat ..).trans (by simpa using hRat)
  linarith

theorem reserve_210 :
    (133 / 128 : ℝ) ≤ (35 / 8) ^ (2 : ℕ) * (47 / 50) - (35 / 8) * debit 210 293 := by
  have hRat : (debitRat 210 293 : ℝ) ≤ ((31 / 8 : ℚ) : ℝ) := by exact_mod_cast debitRat_210
  have h : debit 210 293 ≤ (31 / 8 : ℝ) :=
    (debit_le_debitRat ..).trans (by simpa using hRat)
  linarith

/-- A lower bound for each finite cofactor row gives a one-sided bound on the
sum with its actual logarithmic weights. -/
theorem signed_small_debit {q B : ℕ} {H : ℝ} (T : ℕ → ℝ)
    (hT : ∀ m ∈ smallCofactors q B, -H / (m.totient : ℝ) ≤ T m) :
    -(H * debit q B) ≤ ∑ m ∈ smallCofactors q B, Real.log (m : ℝ) * T m := by
  unfold debit
  rw [mul_sum, ← sum_neg_distrib]
  apply sum_le_sum
  intro m hm
  have h₁ : 1 ≤ (m : ℝ) := by
    have := (mem_Icc.mp (mem_filter.mp hm).1).1
    exact_mod_cast (show 1 ≤ m by omega)
  calc
    _ = Real.log (m : ℝ) * (-H / (m.totient : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hT m hm) (Real.log_nonneg h₁)

#print axioms mangoldt_split_reversed
#print axioms weighted_mangoldt_split
#print axioms reserve_30
#print axioms reserve_210
#print axioms signed_small_debit

end Chen39CenterReverseBudget
