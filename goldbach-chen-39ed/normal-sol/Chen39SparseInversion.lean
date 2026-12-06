import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Chen39SparseInversion

open Filter Asymptotics

private theorem eventually_log_pow_le (k : ℕ) {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ k ≤ a * L ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound ha
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with L hL hBound
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLog : 0 ≤ Real.log L := Real.log_nonneg hL
  simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hLog k),
    Real.norm_of_nonneg (Real.rpow_nonneg hL₀ s)] using hBound

private theorem at_log_scale (C θ c : ℝ) (hC : 0 < C) (hθ : 0 < θ) (hc : 0 < c)
    (hcOne : c ≤ 1) (hcSmall : (32 * C) * c ≤ θ) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 5 ≤ q →
      q ≤ c * L * Real.log L ^ (3 : ℕ) / (1 + Real.log (Real.log L)) ^ (2 : ℕ) →
      C * q * (1 + Real.log (Real.log q)) ^ (2 : ℕ) / (Real.log q) ^ (3 : ℕ) ≤ θ * L := by
  have hLogCube : ∀ᶠ L : ℝ in atTop, Real.log L ^ (3 : ℕ) ≤ L := by
    simpa only [Real.rpow_one, one_mul] using
      eventually_log_pow_le 3 (s := 1) (a := 1) zero_lt_one zero_lt_one
  have hLogSq := eventually_log_pow_le 2 (s := 1 / 2) (a := θ / (16 * C))
    (by norm_num) (div_pos hθ (by positivity))
  filter_upwards [eventually_ge_atTop (Real.exp 1), hLogCube, hLogSq] with L hL hCube hSq
  intro q hq hCutoff
  let V := Real.log L
  let W := Real.log V
  let U := 1 + Real.log (Real.log q)
  let T := L ^ (1 / 2 : ℝ)
  have hL₀ : 0 < L := (Real.exp_pos _).trans_le hL
  have hV₁ : 1 ≤ V := (Real.le_log_iff_exp_le hL₀).mpr hL
  have hV₀ : 0 < V := zero_lt_one.trans_le hV₁
  have hW₀ : 0 ≤ W := Real.log_nonneg hV₁
  have hW₁ : 1 ≤ 1 + W := by linarith
  have hDen₁ : 1 ≤ (1 + W) ^ (2 : ℕ) := one_le_pow₀ hW₁
  have hDen : 0 < (1 + W) ^ (2 : ℕ) := zero_lt_one.trans_le hDen₁
  have hT₀ : 0 < T := Real.rpow_pos_of_pos hL₀ _
  have hq₀ : 0 < q := by linarith
  have hqLog₁ : 1 ≤ Real.log q :=
    (Real.le_log_iff_exp_le hq₀).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hqLog₀ : 0 < Real.log q := zero_lt_one.trans_le hqLog₁
  have hU₀ : 0 ≤ U := by dsimp [U]; linarith only [Real.log_nonneg hqLog₁]
  have hcL : c * L ≤ L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcOne hL₀.le
  have hQL : q ≤ L ^ (2 : ℕ) := calc
    q ≤ c * L * V ^ (3 : ℕ) / (1 + W) ^ (2 : ℕ) := hCutoff
    _ ≤ c * L * V ^ (3 : ℕ) := div_le_self (by positivity) hDen₁
    _ ≤ L * L := mul_le_mul hcL hCube (pow_nonneg hV₀.le _) hL₀.le
    _ = L ^ (2 : ℕ) := by ring
  have hqLogUpper : Real.log q ≤ 2 * V := calc
    _ ≤ Real.log (L ^ (2 : ℕ)) := Real.log_le_log hq₀ hQL
    _ = _ := by rw [Real.log_pow]; rfl
  have hU : U ≤ 2 * (1 + W) := by
    have hLog := Real.log_le_log hqLog₀ hqLogUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hV₀.ne'] at hLog
    have hLogTwo : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    change Real.log (Real.log q) ≤ Real.log 2 + W at hLog
    dsimp [U]
    linarith only [hLog, hLogTwo, hW₀]
  change C * q * U ^ (2 : ℕ) / (Real.log q) ^ (3 : ℕ) ≤ θ * L
  apply (div_le_iff₀ (pow_pos hqLog₀ 3)).2
  by_cases hqT : q ≤ T
  · have hWV : W ≤ V := (Real.log_le_sub_one_of_pos hV₀).trans (by linarith)
    have hUV : U ≤ 4 * V := by linarith only [hU, hWV, hV₁]
    have hTmul : T * T = L := by
      dsimp [T]
      rw [← Real.rpow_add hL₀, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hCancel : (16 * C) * (θ / (16 * C)) = θ := by
      rw [mul_comm, div_mul_cancel₀ _ (by positivity : (16 * C : ℝ) ≠ 0)]
    calc
      C * q * U ^ (2 : ℕ) ≤ C * q * (4 * V) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU₀ hUV 2) (mul_nonneg hC.le hq₀.le)
      _ = (16 * C) * (q * V ^ (2 : ℕ)) := by ring
      _ ≤ (16 * C) * (T * V ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hqT (pow_nonneg hV₀.le 2)) (by positivity)
      _ ≤ (16 * C) * (T * (θ / (16 * C) * T)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSq hT₀.le) (by positivity)
      _ = ((16 * C) * (θ / (16 * C))) * (T * T) := by ring
      _ = θ * L := by rw [hCancel, hTmul]
      _ ≤ θ * L * Real.log q ^ (3 : ℕ) :=
        le_mul_of_one_le_right (mul_nonneg hθ.le hL₀.le) (one_le_pow₀ hqLog₁)
  · have hqLogLower : V / 2 ≤ Real.log q := calc
      _ = Real.log T := by dsimp [T, V]; rw [Real.log_rpow hL₀]; ring
      _ ≤ Real.log q := Real.log_le_log hT₀ (le_of_not_ge hqT)
    have hqMul : q * (1 + W) ^ (2 : ℕ) ≤ c * L * V ^ (3 : ℕ) :=
      (le_div_iff₀ hDen).mp hCutoff
    have hHalf : 0 ≤ V / 2 := by positivity
    calc
      C * q * U ^ (2 : ℕ) ≤ C * q * (2 * (1 + W)) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU₀ hU 2) (mul_nonneg hC.le hq₀.le)
      _ = (4 * C) * (q * (1 + W) ^ (2 : ℕ)) := by ring
      _ ≤ (4 * C) * (c * L * V ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hqMul (by positivity)
      _ = ((32 * C) * c) * L * (V / 2) ^ (3 : ℕ) := by ring
      _ ≤ θ * L * (V / 2) ^ (3 : ℕ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcSmall hL₀.le) (pow_nonneg hHalf 3)
      _ ≤ θ * L * Real.log q ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHalf hqLogLower 3) (mul_nonneg hθ.le hL₀.le)

/-- The reciprocal logarithmic threshold inverts uniformly over all candidate endpoints. -/
theorem sparse_inversion (C θ : ℝ) (hC : 0 < C) (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ, q % 6 = 5 →
      (q : ℝ) ≤ c * Real.log X * (Real.log (Real.log X)) ^ (3 : ℕ) /
        (1 + Real.log (Real.log (Real.log X))) ^ (2 : ℕ) →
      C * (q : ℝ) * (1 + Real.log (Real.log q)) ^ (2 : ℕ) /
        (Real.log q) ^ (3 : ℕ) ≤ θ * Real.log X := by
  let c := min (1 : ℝ) (θ / (32 * C))
  have hDiv : 0 < 32 * C := by positivity
  have hc : 0 < c := lt_min zero_lt_one (div_pos hθ hDiv)
  have hcOne : c ≤ 1 := min_le_left _ _
  have hcSmall : (32 * C) * c ≤ θ := by
    rw [mul_comm]
    exact (le_div_iff₀ hDiv).mp (min_le_right _ _)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hLog.eventually (at_log_scale C θ c hC hθ hc hcOne hcSmall))
  refine ⟨c, hc, X₀, fun X hX q hq hCutoff => ?_⟩
  have hqFive : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 5 ≤ q by omega)
  exact hX₀ X hX q hqFive hCutoff

#print axioms sparse_inversion

end Chen39SparseInversion
