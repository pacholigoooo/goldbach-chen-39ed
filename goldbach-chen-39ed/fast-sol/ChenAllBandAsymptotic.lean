import Chen39HighCommonDensity
import ChenPrimeBandHarmonics

namespace ChenAllBandAsymptotic

open Finset Filter ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open Chen39CofactorCommonDensity
open QuantRowsToJoint39FourMoment (rightRoots rightRoots_local)
open scoped Classical

open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity

noncomputable def bandLower (X : ℕ) (a : ℝ) : ℕ := max 2 ⌈(X : ℝ) ^ a⌉₊

noncomputable def bandUpper (X : ℕ) (b : ℝ) : ℕ := ⌊(X : ℝ) ^ b⌋₊

theorem prime_mem_band_iff {X r : ℕ} {a b : ℝ} (hr : r.Prime) :
    r ∈ ChenPrimeBandHarmonics.primeBand (bandLower X a) (bandUpper X b) ↔
      (X : ℝ) ^ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ b := by
  simp only [ChenPrimeBandHarmonics.primeBand, mem_filter, mem_Icc, bandLower, bandUpper,
    max_le_iff, Nat.ceil_le, Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) b),
    hr, and_true, hr.two_le, true_and]

theorem band_log_width {X : ℕ} {a b : ℝ} (hX : 0 < X) (hLU : bandLower X a ≤ bandUpper X b) :
    1 + Real.log (bandUpper X b : ℝ) - Real.log (bandLower X a : ℝ) ≤
      1 + (b - a) * Real.log (X : ℝ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hL : 2 ≤ bandLower X a := le_max_left _ _
  have hU : 0 < bandUpper X b := (by decide : 0 < 2).trans_le (hL.trans hLU)
  have hCastL : (X : ℝ) ^ a ≤ (bandLower X a : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hCastU : (bandUpper X b : ℝ) ≤ (X : ℝ) ^ b := Nat.floor_le (by positivity)
  have hLow := Real.log_le_log (Real.rpow_pos_of_pos hx _) hCastL
  have hHigh := Real.log_le_log (Nat.cast_pos.mpr hU) hCastU
  rw [Real.log_rpow hx] at hLow hHigh
  linarith only [hLow, hHigh]

theorem band_upper_le_sqrt {X n : ℕ} {b : ℝ} (hX : 1 ≤ X) (hn : X ≤ n) (hb : b ≤ 1 / 2) :
    bandUpper X b ≤ (n + 6).sqrt := by
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hU : (bandUpper X b : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) b)).trans (Real.rpow_le_rpow_of_exponent_le hx hb)
  have hSquare : (bandUpper X b : ℝ) ^ 2 ≤ (X : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU _
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
  have hnSquare : bandUpper X b ^ 2 ≤ n + 6 :=
    (show bandUpper X b ^ 2 ≤ X by exact_mod_cast hSquare).trans (by omega)
  exact Nat.le_sqrt.mpr (by simpa only [pow_two] using hnSquare)

private theorem density_punctured_eq (R : (p : ℕ) → Finset (ZMod p)) (w d : ℕ) :
    density (puncturedRoots R d) w = puncturedDensity R w d := by
  rw [density, puncturedDensity, prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases hd : p ∣ d <;> simp [puncturedRoots, localMass, hd]

private theorem punctured_twice_eq (R : (p : ℕ) → Finset (ZMod p)) (w r s : ℕ) :
    puncturedDensity (puncturedRoots R r) w s = puncturedDensity R w (r * s) := by
  unfold puncturedDensity
  rw [prod_filter, prod_filter]
  apply prod_congr rfl
  intro p hp
  have hP := Nat.prime_of_mem_primesLE hp
  by_cases hr : p ∣ r <;> by_cases hs : p ∣ s <;>
    simp [puncturedRoots, localMass, hP.dvd_mul, hr, hs]

/-- Two prime labels omit at most two local factors. The wheel already
handles all primes at most seven, so the total factor is at most five. -/
theorem retained_le_five_commonDensity (n w r s : ℕ) (hr : r.Prime) (hs : s = 1 ∨ s.Prime) :
    Chen39SmallCofactorRows.retained n w (r * s) ≤ 5 * commonDensity n w := by
  let R := rightRoots n
  have hV : 0 ≤ commonDensity n w := (commonDensity_bounds n w).1
  have hSmall (p : ℕ) (hp : p ≤ 7) : R p = ∅ := by
    simp [R, rightRoots, not_lt_of_ge hp]
  have hFirst := puncturedDensity_prime_le (R := R) (w := w) hr hSmall (rightRoots_local n)
  rcases hs with rfl | hs
  · rw [mul_one]
    change puncturedDensity R w r ≤ 5 * commonDensity n w
    exact hFirst.trans (mul_le_mul_of_nonneg_right (by norm_num) hV)
  · have hSmall' (p : ℕ) (hp : p ≤ 7) : puncturedRoots R r p = ∅ := by
      by_cases hd : p ∣ r <;> simp [puncturedRoots, hd, hSmall p hp]
    have hLoc (p : ℕ) (hp : p.Prime) :
        (puncturedRoots R r p).card ≤ 6 ∧ localMass (puncturedRoots R r) p ≤ 4 / 5 := by
      by_cases hd : p ∣ r
      · norm_num [puncturedRoots, localMass, hd]
      · simpa [puncturedRoots, localMass, hd] using rightRoots_local n p hp
    have hSecond := puncturedDensity_prime_le (R := puncturedRoots R r) (w := w) hs hSmall' hLoc
    rw [punctured_twice_eq, density_punctured_eq] at hSecond
    change puncturedDensity R w (r * s) ≤ 5 * commonDensity n w
    exact hSecond.trans ((mul_le_mul_of_nonneg_left hFirst (by norm_num)).trans
      (show (11 / 5 : ℝ) * ((11 / 5 : ℝ) * commonDensity n w) ≤ 5 * commonDensity n w by
        linarith only [hV]))

/-- Convert the finite band majorant to the common scale. The eventual
threshold is chosen before the target and the two interval endpoints. -/
theorem eventually_common_band_budget {α ε K₁ K₂ : ℝ} (hExp : 4129 * α < 1 / 2)
    (hε : 0 < ε) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∀ᶠ X : ℕ in atTop, ∀ n w U : ℕ, n ≤ 2 * X → 1 ≤ w → w ≤ X → (w : ℝ) ≤ (X : ℝ) ^ α →
      U ≤ (n + 6).sqrt → ∀ a b : ℝ, a ≤ b →
      let V := commonDensity n w
      let B := Real.log ((n + 8 : ℕ) : ℝ)
      K₁ * (n : ℝ) * V * B ^ 3 * (1 + (b - a) * Real.log (X : ℝ)) +
        K₂ * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4 ≤
        (3 * K₁ * (b - a) + ε) * (X : ℝ) * V * Real.log (X : ℝ) ^ 4 := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hNoise := Chen39HighCommonDensity.eventually_high_common_budget (θ := 0)
    (by norm_num) hExp (show 0 < 40 * (ε / 2) / K₂ by positivity)
  filter_upwards [hNoise, hLog.eventually_ge_atTop 1, hLog.eventually_ge_atTop (6 * K₁ / ε),
    Chen39CofactorCommonDensity.eventually_log_near_X]
    with X hNoiseX hLog₀ hLogε hNear n w U hn hw₀ hwX hw hU a b hab V B
  let x : ℝ := X
  let ℓ := Real.log x
  let E := (w : ℝ) ^ 4128
  change 1 ≤ ℓ at hLog₀
  change 6 * K₁ / ε ≤ ℓ at hLogε
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLog₀
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hB₀ : 0 ≤ B := Real.log_natCast_nonneg _
  have hB : B ^ 3 ≤ (3 / 2 : ℝ) * ℓ ^ 3 := by
    calc
      _ ≤ ((11 / 10 : ℝ) * ℓ) ^ 3 := pow_le_pow_left₀ hB₀ (hNear n hn) _
      _ = ((11 / 10 : ℝ) ^ 3) * ℓ ^ 3 := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hℓ.le _)
  have hnR : (n : ℝ) ≤ 2 * x := by change (n : ℝ) ≤ 2 * (X : ℝ); exact_mod_cast hn
  have hMain : K₁ * (n : ℝ) * V * B ^ 3 * (1 + (b - a) * ℓ) ≤
      (3 * K₁ * (b - a) + ε / 2) * x * V * ℓ ^ 4 := by
    have hCoef : 3 * K₁ * (1 + (b - a) * ℓ) ≤ (3 * K₁ * (b - a) + ε / 2) * ℓ := by
      have hBound := (div_le_iff₀ hε).mp hLogε
      linarith only [hBound]
    calc
      _ ≤ K₁ * (2 * x) * V * ((3 / 2 : ℝ) * ℓ ^ 3) * (1 + (b - a) * ℓ) := by gcongr
      _ = (3 * K₁ * (1 + (b - a) * ℓ)) * (x * V * ℓ ^ 3) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef (by positivity)).trans_eq (by ring)
  have hNoise₄₀ := hNoiseX n w hn hw₀ hwX hw 0 le_rfl (by
    change (0 : ℝ) ≤ 8 * 0 + 16 / ℓ
    positivity)
  have hRaw : 40 * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) ≤
      (40 * (ε / 2) / K₂) * x * V * ℓ ^ 4 := by
    simpa only [zero_mul, mul_zero, zero_add] using hNoise₄₀
  have hTail : K₂ * (U : ℝ) * (w : ℝ) * (V + E) * B ^ 4 ≤ ε / 2 * x * V * ℓ ^ 4 := by
    have hUR : (U : ℝ) ≤ ((n + 6).sqrt : ℝ) := Nat.cast_le.mpr hU
    calc
      _ ≤ K₂ * ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4 := by gcongr
      _ = (K₂ / 40) * (40 * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4)) := by ring
      _ ≤ (K₂ / 40) * ((40 * (ε / 2) / K₂) * x * V * ℓ ^ 4) :=
        mul_le_mul_of_nonneg_left hRaw (by positivity)
      _ = _ := by field_simp [hK₂.ne']
  apply (add_le_add hMain hTail).trans_eq
  change _ = (3 * K₁ * (b - a) + ε) * x * V * ℓ ^ 4
  ring

end ChenAllBandAsymptotic
