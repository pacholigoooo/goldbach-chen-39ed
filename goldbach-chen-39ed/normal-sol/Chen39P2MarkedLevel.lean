import Chen39P2MarkedCapApplied

/-! Exact integer Rosser levels for the marked prime rows. -/

namespace Chen39P2MarkedLevel

open Chen39P2MarkedPrimeLimit Chen39P2MarkedCapApplied Filter
open scoped Topology

noncomputable section

local notation "a₀" => (91 / 1000 : ℝ)
local notation "d₀" => (497 / 1000 : ℝ)
local notation "b₀" => (1 / 3 : ℝ)

/-- Flooring the sieve level recovers the exact cutoff after the ceiling
of the real root, provided the real depth is at least one. -/
theorem ceil_root_floor_rpow {Z : ℕ} {s : ℝ} (hZ : 2 ≤ Z) (hs : 1 ≤ s) :
    ⌈((⌊(Z : ℝ) ^ s⌋₊ : ℕ) : ℝ) ^ (1 / s)⌉₊ = Z := by
  have hZ₂ : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZ₀ : 0 < (Z : ℝ) := by linarith
  have hPred₀ : 0 < (Z : ℝ) - 1 := by linarith
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hSplit {x : ℝ} (hx : 0 < x) : x ^ s = x * x ^ (s - 1) := by
    calc
      _ = x ^ (1 + (s - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  have hPow₁ : 1 ≤ ((Z : ℝ) - 1) ^ (s - 1) :=
    Real.one_le_rpow (by linarith) (sub_nonneg.mpr hs)
  have hPow₂ : ((Z : ℝ) - 1) ^ (s - 1) ≤ (Z : ℝ) ^ (s - 1) :=
    Real.rpow_le_rpow hPred₀.le (by linarith) (sub_nonneg.mpr hs)
  have hGap : ((Z : ℝ) - 1) ^ s + 1 ≤ (Z : ℝ) ^ s := by
    rw [hSplit hPred₀, hSplit hZ₀]
    calc
      _ ≤ ((Z : ℝ) - 1) * (Z : ℝ) ^ (s - 1) + (Z : ℝ) ^ (s - 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hPow₂ hPred₀.le) (hPow₁.trans hPow₂)
      _ = _ := by ring
  let D : ℕ := ⌊(Z : ℝ) ^ s⌋₊
  have hUpper : (D : ℝ) ≤ (Z : ℝ) ^ s := Nat.floor_le (by positivity)
  have hLower : ((Z : ℝ) - 1) ^ s < (D : ℝ) := by
    have h := Nat.lt_floor_add_one ((Z : ℝ) ^ s)
    change (Z : ℝ) ^ s < (D : ℝ) + 1 at h
    linarith only [hGap, h]
  have hsInv : 0 < 1 / s := one_div_pos.mpr hs₀
  have hlow : (Z : ℝ) - 1 < (D : ℝ) ^ (1 / s) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hPred₀.le _) hLower hsInv
    simpa only [one_div, Real.rpow_rpow_inv hPred₀.le hs₀.ne'] using h
  change ⌈(D : ℝ) ^ (1 / s)⌉₊ = Z
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    have h := Real.rpow_le_rpow (Nat.cast_nonneg D) hUpper hsInv.le
    simpa only [one_div, Real.rpow_rpow_inv hZ₀.le hs₀.ne'] using h
  · have h : Z - 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      apply Nat.lt_ceil.mpr
      rwa [Nat.cast_sub (by omega : 1 ≤ Z), Nat.cast_one]
    omega

set_option maxHeartbeats 1200000 in
/-- One fixed size threshold pays every marked row, with the exact ideal
depth and the physical level exponent enlarged from .497 to .498. -/
theorem eventually_marked_level_budget :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ a₀⌉₊
      ∀ p ∈ markedBand X a₀ b₀,
        let s := markDepth (Real.log (p : ℝ) / Real.log X)
        let D := ⌊(Z : ℝ) ^ s⌋₊
        3 / 2 ≤ s ∧ s ≤ 4 ∧ Z ≤ D ∧
          (p : ℝ) * (D : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) ∧
          ⌈(D : ℝ) ^ (1 / s)⌉₊ = Z := by
  let Z (X : ℕ) : ℕ := ⌈(X : ℝ) ^ a₀⌉₊
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hZ : Tendsto Z atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (show 0 < a₀ by norm_num)).comp hNat)
  have hBudget := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp hNat
  filter_upwards [hZ.eventually_ge_atTop 2, hBudget.eventually_ge_atTop (16 : ℝ),
    eventually_ge_atTop (2 : ℕ)] with X hZX hBudgetX hXnat
  dsimp only
  intro p hp
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans hX
  let h := Real.log (p : ℝ) / Real.log X
  let s := markDepth h
  let D : ℕ := ⌊(Z X : ℝ) ^ s⌋₊
  have hpCoord : h ∈ Set.Icc a₀ b₀ := marked_log_coordinate_mem hX hp
  have ha : 0 < a₀ := by norm_num
  have hsMin : 3 / 2 ≤ s := by
    apply le_min (by norm_num)
    exact (le_div_iff₀ ha).mpr (by linarith only [hpCoord.2])
  have hsMax : s ≤ 4 := min_le_left _ _
  have hsOne : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 3 / 2).trans hsMin
  have hExponent : a₀ * s + h ≤ d₀ := by
    have hRaw : s ≤ (d₀ - h) / a₀ := min_le_right _ _
    have hh := (le_div_iff₀ ha).mp hRaw
    linarith only [hh]
  have hZ₂ : (2 : ℝ) ≤ Z X := by exact_mod_cast hZX
  have hZ₁ : 1 ≤ (Z X : ℝ) := by linarith
  have hZcap : (Z X : ℝ) ≤ 2 * (X : ℝ) ^ a₀ := by
    have h₁ := Real.one_le_rpow hX.le ha.le
    have h₂ := Nat.ceil_lt_add_one (Real.rpow_nonneg hX₀.le a₀)
    change (Z X : ℝ) < (X : ℝ) ^ a₀ + 1 at h₂
    linarith only [h₁, h₂]
  have hZD : Z X ≤ D := by
    apply Nat.le_floor
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hZ₁ hsOne
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_markedBand.mp hp).1.pos
  have hpPow : (X : ℝ) ^ h = p := by
    rw [Real.rpow_def_of_pos hX₀, ← Real.exp_log hp₀]
    congr 1
    unfold h
    field_simp [(Real.log_pos hX).ne']
  have hFactor : (2 : ℝ) ^ s ≤ 16 := calc
    _ ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsMax
    _ = _ := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
  have hSize : (p : ℝ) * (D : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) := by
    calc
      _ ≤ (p : ℝ) * (Z X : ℝ) ^ s := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp₀.le
      _ ≤ (p : ℝ) * (2 * (X : ℝ) ^ a₀) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hZcap
          (zero_le_one.trans hsOne)) hp₀.le
      _ = (2 : ℝ) ^ s * (X : ℝ) ^ (a₀ * s + h) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
          ← Real.rpow_mul hX₀.le, Real.rpow_add hX₀, hpPow]
        ring
      _ ≤ 16 * (X : ℝ) ^ d₀ := mul_le_mul hFactor
        (Real.rpow_le_rpow_of_exponent_le hX.le hExponent) (by positivity) (by norm_num)
      _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ d₀ :=
        mul_le_mul_of_nonneg_right hBudgetX (by positivity)
      _ = _ := by rw [← Real.rpow_add hX₀]; norm_num
  exact ⟨hsMin, hsMax, hZD, hSize, ceil_root_floor_rpow hZX hsOne⟩

#print axioms ceil_root_floor_rpow
#print axioms eventually_marked_level_budget

end
end Chen39P2MarkedLevel
