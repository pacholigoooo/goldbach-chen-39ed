import ChenEightDensity39
import Chen39FiveDilatedMoment
import Conjectures.Goldbach.ChenPrescribedProgressions

/-! The common seven-root density at the scale of the model and square loss. -/
namespace Chen39FiveDilatedDensity

open Filter ChenSquareSample ChenSquareSample.RoughModel Chen39FiveDilatedMoment
open scoped Topology Classical
open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

theorem eventually_density_log_seven :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ (T w : ℕ), w ≤ 3 * N →
      A / Real.log ((3 * N : ℕ) : ℝ) ^ 7 ≤ density (roots T) w := by
  obtain ⟨C, hC, hD⟩ := ChenEightDensity39.density_log_floor_of_radius 7
  refine ⟨C / 3 ^ 7, by positivity, ?_⟩
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ChenSquareSample.ChenMinor.tendsto_triple_nat)).eventually_ge_atTop 1
  filter_upwards [hLog, eventually_ge_atTop (2 : ℕ)] with N hLog hN T w hw
  let B := 3 * N
  let L := Real.log (B : ℝ)
  have hL : 1 ≤ L := hLog
  have hB : (2 : ℝ) ≤ B := Nat.cast_le.mpr (by dsimp only [B]; omega)
  have hBpos : (0 : ℝ) < B := by linarith only [hB]
  have hD' := hD (roots T) w (roots_local T)
  have hLogw : 0 ≤ Real.log ((w : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg w))
  have hLw : 1 + Real.log ((w : ℝ) + 1) ≤ 3 * L := by
    have hArg : (w : ℝ) + 1 ≤ 2 * (B : ℝ) := by
      have h : (w : ℝ) ≤ B := Nat.cast_le.mpr hw
      linarith only [h, hB]
    have hMono := Real.log_le_log (by positivity : 0 < (w : ℝ) + 1) hArg
    rw [Real.log_mul (by norm_num) hBpos.ne'] at hMono
    have hLog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hB
    dsimp only [L] at hL ⊢
    linarith only [hL, hMono, hLog2]
  apply le_trans _ hD'
  calc
    _ = C / (3 * L) ^ 7 := by rw [mul_pow, div_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hC.le (pow_pos (by linarith only [hLogw]) 7)
      exact pow_le_pow_left₀ (by linarith only [hLogw]) hLw 7

theorem eventually_square_density_seven {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ T w z : ℕ, w ≤ B → (B : ℝ) ^ (1 / 32 : ℝ) ≤ z →
      ((B / z : ℕ) : ℝ) ≤ ε * (B : ℝ) * density (roots T) w := by
  obtain ⟨c, hc, hLow⟩ := ChenEightDensity39.density_log_floor_of_radius 7
  have hLogs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hBudget := ChenPrescribedProgressions.log_power_le 7 (by norm_num : (0 : ℝ) < 1 / 32)
    (show 0 < ε * c / 3^7 by positivity)
  filter_upwards [hLogs, hBudget, eventually_ge_atTop (2 : ℕ)] with B hLB hBudget hB T w z hw hz
  change 1 ≤ Real.log (B : ℝ) at hLB
  have hLowV := hLow (roots T) w (roots_local T)
  have hw₂ : w + 1 ≤ B^2 := calc
    _ ≤ 2 * B := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right B hB
  have hLog := Real.log_le_log (by positivity : 0 < (w : ℝ) + 1)
    (show (w : ℝ) + 1 ≤ (B : ℝ)^2 by exact_mod_cast hw₂)
  rw [Real.log_pow, Nat.cast_ofNat] at hLog
  have hCov : 0 < 1 + Real.log ((w : ℝ) + 1) := by
    have h := Real.log_nonneg (show 1 ≤ (w : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) w])
    linarith only [h]
  have hB₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz₀ : 0 < (z : ℝ) := (Real.rpow_pos_of_pos hB₀ _).trans_le hz
  have hPow : (1 + Real.log ((w : ℝ) + 1))^7 ≤ ε * c * (z : ℝ) := calc
    _ ≤ (3 * Real.log (B : ℝ))^7 :=
      pow_le_pow_left₀ hCov.le (by linarith only [hLog, hLB]) _
    _ ≤ 3^7 * ((ε * c / 3^7) * (B : ℝ)^(1 / 32 : ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ = ε * c * (B : ℝ)^(1 / 32 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  have hCost : (1 : ℝ) ≤ ε * (z : ℝ) * density (roots T) w := calc
    _ ≤ (ε * c * (z : ℝ)) / (1 + Real.log ((w : ℝ) + 1))^7 :=
      (one_le_div (pow_pos hCov _)).mpr hPow
    _ = ε * (z : ℝ) * (c / (1 + Real.log ((w : ℝ) + 1))^7) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLowV (by positivity)
  apply (Nat.cast_div_le (α := ℝ) (m := B) (n := z)).trans
  apply (div_le_iff₀ hz₀).mpr
  calc
    (B : ℝ) = (B : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCost hB₀.le).trans_eq (by ring)

#print axioms eventually_density_log_seven
#print axioms eventually_square_density_seven

end Chen39FiveDilatedDensity
