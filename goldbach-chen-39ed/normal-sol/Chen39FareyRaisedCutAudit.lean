import Chen39ExplicitFareyGap140

/-! Fixed-wheel modulus and low-rank budgets at the widened cutoff. -/

namespace Chen39FareyRaisedCutAudit

open Filter Chen39ReverseFareyBrun Chen39CofactorP4Rank Chen39ExplicitFareyGap140
open scoped Topology

/-- One exponent gap absorbs the fixed reverse wheel. The high level
here includes every explicit prime label in the row. -/
theorem eventually_total_level_pow {d : ℕ} {κ D θ : ℝ}
    (hGap : κ * (d : ℝ) + D < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, (E : ℝ) ≤ (X : ℝ) ^ D →
      1050 * ⌊(X : ℝ) ^ κ⌋₊ ^ d * E ≤ ⌊(X : ℝ) ^ θ⌋₊ := by
  let e := κ * (d : ℝ)
  have hGap₀ : 0 < θ - (e + D) := sub_pos.mpr hGap
  have hGrowth := ((tendsto_rpow_atTop hGap₀).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1050 : ℝ)
  filter_upwards [hGrowth, eventually_ge_atTop (1 : ℕ)] with X hX hpos E hE
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let w := ⌊(X : ℝ) ^ κ⌋₊
  have hLow : ((w ^ d : ℕ) : ℝ) ≤ (X : ℝ) ^ e := by
    rw [Nat.cast_pow]
    calc
      _ ≤ ((X : ℝ) ^ κ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = _ := (Real.rpow_mul_natCast hX₀.le _ _).symm
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  change (1050 : ℝ) * ((w ^ d : ℕ) : ℝ) * (E : ℝ) ≤ _
  change (1050 : ℝ) ≤ (X : ℝ) ^ (θ - (e + D)) at hX
  calc
    _ ≤ ((X : ℝ) ^ (θ - (e + D)) * (X : ℝ) ^ e) * (X : ℝ) ^ D :=
      mul_le_mul (mul_le_mul hX hLow (Nat.cast_nonneg _) (by positivity)) hE (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀,
        show θ - (e + D) + e + D = θ by ring]

theorem eventually_total_level {K : ℕ} {κ D θ : ℝ}
    (hGap : κ * ((8 * (K + 2) : ℕ) : ℝ) + D < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, (E : ℝ) ≤ (X : ℝ) ^ D →
      1050 * fareyLevel K ⌊(X : ℝ) ^ κ⌋₊ * E ≤ ⌊(X : ℝ) ^ θ⌋₊ :=
  eventually_total_level_pow hGap

theorem widened_140_modulus :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, (E : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) →
      1050 * fareyLevel 140 ⌊(X : ℝ) ^ (1 / 1140000 : ℝ)⌋₊ * E ≤
        ⌊(X : ℝ) ^ (499999 / 1000000 : ℝ)⌋₊ :=
  eventually_total_level (by norm_num)

theorem widened_137_modulus :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, (E : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) →
      1050 * fareyLevel 137 ⌊(X : ℝ) ^ (1 / 1116000 : ℝ)⌋₊ * E ≤
        ⌊(X : ℝ) ^ (499999 / 1000000 : ℝ)⌋₊ :=
  eventually_total_level (by norm_num)

theorem mertens_rank_8_modulus :
    ∀ᶠ X : ℕ in atTop, ∀ E : ℕ, (E : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) →
      1050 * ⌊(X : ℝ) ^ (1 / 42500 : ℝ)⌋₊ ^ (42 : ℕ) * E ≤
        ⌊(X : ℝ) ^ (499999 / 1000000 : ℝ)⌋₊ :=
  eventually_total_level_pow (by norm_num)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 600 in
theorem rank_error_137_lt : lowRankError 137 < 64 / 200000000000 := by
  have hpow : (2 : ℝ) ^ (2 * 140 : ℕ) = (2 : ℝ) ^ (2 * 137 : ℕ) * 64 := by
    rw [show (2 * 140 : ℕ) = 2 * 137 + 6 from rfl, pow_add]
    norm_num only [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num]
  have he : lowRankError 137 = 64 * lowRankError 140 := by
    unfold lowRankError
    rw [hpow, ← div_div]
    ring
  rw [he]
  exact (mul_lt_mul_of_pos_left rank_error_140_lt (by norm_num)).trans_eq (by ring)

set_option maxRecDepth 4096 in
/-- Two-color low-sieve loss when the product of the normalized high
upper models is at most four and the sum of all other upper charges is at most two. -/
theorem rank_137_low_loss_lt :
    let e := lowRankError 137
    4 * (Real.exp e - 1 + e * Real.exp e) + 2 * (Real.exp e - 1) < 1 / 100000000 := by
  intro e
  have he : e < 64 / 200000000000 := rank_error_137_lt
  have he₀ : 0 ≤ e := by dsimp [e, lowRankError]; positivity
  have hExp₁ : Real.exp 1 ≤ 87 / 32 := by linarith only [Real.exp_one_lt_d9]
  have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [hsq, hExp₁, Real.exp_pos (1 / 2 : ℝ)]
  have hExp : Real.exp e ≤ 2 := (Real.exp_le_exp.mpr (by linarith only [he])).trans hExpHalf
  have hTangent := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos e).ne'] at hTangent
  have hProd := mul_le_mul_of_nonneg_left hExp he₀
  nlinarith only [hTangent, hProd, he]

#print axioms widened_140_modulus
#print axioms widened_137_modulus
#print axioms mertens_rank_8_modulus
#print axioms rank_error_137_lt
#print axioms rank_137_low_loss_lt

end Chen39FareyRaisedCutAudit
