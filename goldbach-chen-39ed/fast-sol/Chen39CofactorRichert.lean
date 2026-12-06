import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree

namespace Chen39CofactorRichert

open Finset
open scoped Classical

/-- The weighted debit omits prime factors above the upper cutoff. -/
noncomputable def richertDebit (t : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ t.primeFactors.filter (fun r : ℕ => (r : ℝ) < y),
    (1 - Real.log (r : ℝ) / Real.log y)

noncomputable def richertWeight (t : ℕ) (y : ℝ) : ℝ := 1 - richertDebit t y

theorem richert_debit_nonneg {t : ℕ} {y : ℝ} (hy : 1 < y) : 0 ≤ richertDebit t y := by
  apply sum_nonneg
  intro r hr
  obtain ⟨hr, hlt⟩ := mem_filter.mp hr
  have hrPos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hr).pos
  exact sub_nonneg.mpr ((div_le_one (Real.log_pos hy)).mpr (Real.log_le_log hrPos hlt.le))

theorem richert_weight_le_one {t : ℕ} {y : ℝ} (hy : 1 < y) : richertWeight t y ≤ 1 :=
  sub_le_self _ (richert_debit_nonneg hy)

theorem richert_debit_ge_factor_count {t : ℕ} (ht : Squarefree t) {y : ℝ} (hy : 1 < y) :
    (t.primeFactorsList.length : ℝ) - Real.log (t : ℝ) / Real.log y ≤ richertDebit t y := by
  have hCard : t.primeFactors.card = t.primeFactorsList.length := by
    rw [← Nat.toFinset_factors]
    exact List.toFinset_card_of_nodup ht.nodup_primeFactorsList
  have hLog : (∑ r ∈ t.primeFactors, Real.log (r : ℝ)) = Real.log (t : ℝ) := by
    rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hr).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ht]
  calc
    _ = ∑ r ∈ t.primeFactors, (1 - Real.log (r : ℝ) / Real.log y) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hCard]
      have hDiv : (∑ r ∈ t.primeFactors, Real.log (r : ℝ) / Real.log y) =
          (∑ r ∈ t.primeFactors, Real.log (r : ℝ)) / Real.log y := by
        simp only [div_eq_mul_inv, sum_mul]
      rw [hDiv, hLog]
    _ ≤ _ := by
      rw [richertDebit, sum_filter]
      apply sum_le_sum
      intro r hr
      by_cases h : (r : ℝ) < y
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        have hLog := Real.log_le_log (zero_lt_one.trans hy) (le_of_not_gt h)
        exact sub_nonpos.mpr ((one_le_div (Real.log_pos hy)).mpr hLog)

/-- Squarefree values with positive Richert weight are genuine P3 values
at the selected cutoff. The power-rough condition is applied separately. -/
theorem richert_positive_le_three {X : ℝ} (hX : 1 < X) {t : ℕ} (ht : Squarefree t)
    (htX : (t : ℝ) ≤ X) (hWeight : 0 < richertWeight t (X ^ (17 / 50 : ℝ))) :
    t.primeFactorsList.length ≤ 3 := by
  let y := X ^ (17 / 50 : ℝ)
  have hY : 1 < y := Real.one_lt_rpow hX (by norm_num)
  have hLog : Real.log (t : ℝ) ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero)) htX
  have hQ : Real.log (t : ℝ) / Real.log y ≤ (50 / 17 : ℝ) := by
    apply (div_le_iff₀ (Real.log_pos hY)).mpr
    dsimp only [y]
    rw [Real.log_rpow (zero_lt_one.trans hX)]
    linarith only [hLog]
  have hDebit := richert_debit_ge_factor_count ht hY
  by_contra! hCount
  have hCountR : (4 : ℝ) ≤ t.primeFactorsList.length := by exact_mod_cast (show 4 ≤ t.primeFactorsList.length by omega)
  change 0 < 1 - richertDebit t y at hWeight
  linarith only [hCountR, hDebit, hQ, hWeight]

theorem normalized_parameter_margin :
    (3 / 17 : ℝ) <
      Real.log 3 - (Real.log (68 / 23) - (6 / 17 : ℝ) * Real.log (23 / 8)) := by
  have hA : Real.log (68 / 23 : ℝ) < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hB : (1 / 2 : ℝ) ≤ Real.log (23 / 8 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 23 / 8)
    norm_num at h
    linarith only [h]
  linarith only [hA, hB]

theorem upper_sieve_parameter_range {a : ℝ} (ha : 23 / 200 ≤ a) (hb : a ≤ 17 / 50) :
    (1 : ℝ) < (23 / 50 - a) / (23 / 200) ∧ (23 / 50 - a) / (23 / 200) ≤ 3 := by
  constructor <;> linarith only [ha, hb]

theorem combined_level_margin :
    ((8 * (256 + 2) : ℕ) : ℝ) * (1 / 500000) ≤ 1 / 200 ∧
      (1 / 200 : ℝ) + 23 / 50 < 19 / 40 := by norm_num

theorem low_block_relative_tail :
    Real.exp 168 / (2 : ℝ) ^ 512 ≤ 1 / 1000 := by
  have hExp : Real.exp 168 ≤ (4 : ℝ) ^ 168 := by
    rw [show (168 : ℝ) = (168 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith only [Real.exp_one_lt_d9]
  apply (div_le_div_of_nonneg_right hExp (by positivity)).trans
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 512) (by norm_num : (0 : ℝ) < 1000)).mpr
  rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  calc
    _ ≤ (2 : ℝ) ^ (2 * 168) * 2 ^ 10 :=
      mul_le_mul_of_nonneg_left (by norm_num : (1000 : ℝ) ≤ 2 ^ 10) (by positivity)
    _ = (2 : ℝ) ^ (2 * 168 + 10) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by decide)

theorem mixed_sieve_pointwise {i₀ i₁ l₀ l₁ u₀ u₁ : ℝ}
    (hl₀ : l₀ ≤ i₀) (hl₁ : l₁ ≤ i₁) (hi₀ : i₀ ≤ u₀) (hi₁ : i₁ ≤ u₁)
    (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) :
    l₀ * u₁ + u₀ * l₁ - u₀ * u₁ ≤ i₀ * i₁ := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi₀) (sub_nonneg.mpr hi₁),
    mul_le_mul_of_nonneg_right hl₀ hu₁, mul_le_mul_of_nonneg_left hl₁ hu₀]

#print axioms richert_debit_ge_factor_count
#print axioms richert_positive_le_three
#print axioms normalized_parameter_margin
#print axioms upper_sieve_parameter_range
#print axioms combined_level_margin
#print axioms low_block_relative_tail
#print axioms mixed_sieve_pointwise

end Chen39CofactorRichert
