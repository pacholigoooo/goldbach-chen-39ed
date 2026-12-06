import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

set_option autoImplicit false

namespace Chen39P2MarkerIntegerLevel

open Filter

noncomputable section

def markCut (X : ℕ) : ℕ :=
  ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊

def markUpper (X : ℕ) : ℕ :=
  ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊

def markDepth (X r : ℕ) : ℝ :=
  min 4 ((497 / 1000 - Real.log (r : ℝ) / Real.log (X : ℝ)) / (91 / 1000))

def markLevel (X r : ℕ) : ℕ :=
  ⌊(markCut X : ℝ) ^ markDepth X r⌋₊

theorem markCut_ge_two {X : ℕ} (hX : 1 < X) : 2 ≤ markCut X := by
  have hXreal : 1 < (X : ℝ) := by exact_mod_cast hX
  have hPow : 1 < (X : ℝ) ^ (91 / 1000 : ℝ) :=
    Real.one_lt_rpow hXreal (by norm_num)
  exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hPow)

theorem markDepth_bounds {X r : ℕ} (hX : 1 < X) (hr : 1 ≤ r)
    (hrY : r < markUpper X) : (3 / 2 : ℝ) ≤ markDepth X r ∧ markDepth X r ≤ 4 := by
  have hXreal : 1 < (X : ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  have hrpos : 0 < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hrPow : (r : ℝ) < (X : ℝ) ^ (1 / 3 : ℝ) := Nat.lt_ceil.mp hrY
  have hLog := Real.log_lt_log hrpos hrPow
  rw [Real.log_rpow hXpos] at hLog
  have hRatio : Real.log (r : ℝ) / Real.log (X : ℝ) < (1 / 3 : ℝ) :=
    (div_lt_iff₀ (Real.log_pos hXreal)).mpr hLog
  unfold markDepth
  refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
  apply (le_div_iff₀ (show (0 : ℝ) < 91 / 1000 by norm_num)).mpr
  linarith

/-- Taking the natural floor before inverting the power preserves this ceiling cutoff. -/
theorem floor_rpow_exact {Z : ℕ} {s : ℝ} (hZ : 2 ≤ Z) (hs : 1 ≤ s) :
    Z ≤ ⌊(Z : ℝ) ^ s⌋₊ ∧ ⌈(⌊(Z : ℝ) ^ s⌋₊ : ℝ) ^ (1 / s)⌉₊ = Z := by
  have hZreal : 2 ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hZpos : 0 < (Z : ℝ) := by linarith
  have hPrevPos : 0 < (Z : ℝ) - 1 := by linarith
  have hSpos : 0 < s := by linarith
  have hNext : (Z : ℝ) ≤ (Z : ℝ) ^ s := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (Z : ℝ) by linarith) hs)
  refine ⟨Nat.le_floor hNext, ?_⟩
  have hGap : ((Z : ℝ) - 1) ^ s + 1 ≤ (Z : ℝ) ^ s := by
    have hsSub : 0 ≤ s - 1 := sub_nonneg.mpr hs
    have hMono : ((Z : ℝ) - 1) ^ (s - 1) ≤ (Z : ℝ) ^ (s - 1) :=
      Real.rpow_le_rpow hPrevPos.le (by linarith) hsSub
    have hOne : 1 ≤ (Z : ℝ) ^ (s - 1) := Real.one_le_rpow (by linarith) hsSub
    have hSplit : s = (s - 1) + 1 := by ring
    calc
      ((Z : ℝ) - 1) ^ s + 1 = ((Z : ℝ) - 1) ^ (s - 1) * ((Z : ℝ) - 1) + 1 := by
        conv_lhs => rw [hSplit, Real.rpow_add_one hPrevPos.ne']
      _ ≤ (Z : ℝ) ^ (s - 1) * ((Z : ℝ) - 1) + 1 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hMono hPrevPos.le) _
      _ ≤ (Z : ℝ) ^ (s - 1) * (Z : ℝ) := by
        calc
          (Z : ℝ) ^ (s - 1) * ((Z : ℝ) - 1) + 1
              ≤ (Z : ℝ) ^ (s - 1) * ((Z : ℝ) - 1) + (Z : ℝ) ^ (s - 1) := by gcongr
          _ = _ := by ring
      _ = (Z : ℝ) ^ s := by
        rw [← Real.rpow_add_one hZpos.ne', sub_add_cancel]
  have hFloorLow : ((Z : ℝ) - 1) ^ s < (⌊(Z : ℝ) ^ s⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((Z : ℝ) ^ s)]
  have hFloorHigh : (⌊(Z : ℝ) ^ s⌋₊ : ℝ) ≤ (Z : ℝ) ^ s :=
    Nat.floor_le (Real.rpow_nonneg hZpos.le _)
  have hInvPos : 0 < 1 / s := one_div_pos.mpr hSpos
  have hCancel : s * (1 / s) = 1 := by field_simp
  have hLow : (Z : ℝ) - 1 < (⌊(Z : ℝ) ^ s⌋₊ : ℝ) ^ (1 / s) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hPrevPos.le _) hFloorLow hInvPos
    rwa [← Real.rpow_mul hPrevPos.le, hCancel, Real.rpow_one] at h
  have hHigh : (⌊(Z : ℝ) ^ s⌋₊ : ℝ) ^ (1 / s) ≤ (Z : ℝ) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hFloorHigh hInvPos.le
    rwa [← Real.rpow_mul hZpos.le, hCancel, Real.rpow_one] at h
  have hBelow : Z - 1 < ⌈(⌊(Z : ℝ) ^ s⌋₊ : ℝ) ^ (1 / s)⌉₊ := by
    apply Nat.lt_ceil.mpr
    rw [Nat.cast_sub (show 1 ≤ Z by omega), Nat.cast_one]
    exact hLow
  exact le_antisymm (Nat.ceil_le.mpr hHigh) (by omega)

theorem marked_modulus_le {X r : ℕ} (hX : 1 < X) (hr : 1 ≤ r)
    (hs : 0 ≤ markDepth X r) :
    (↑(r * markLevel X r) : ℝ) ≤ 16 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
  have hXreal : 1 < (X : ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  have hrpos : 0 < (r : ℝ) := by
    exact_mod_cast (show 0 < r by omega)
  have hLogPos : 0 < Real.log (X : ℝ) := Real.log_pos hXreal
  have hPowNonneg := Real.rpow_nonneg hXpos.le (91 / 1000 : ℝ)
  have hPowOne : 1 ≤ (X : ℝ) ^ (91 / 1000 : ℝ) :=
    Real.one_le_rpow hXreal.le (by norm_num)
  have hCut : (markCut X : ℝ) ≤ 2 * (X : ℝ) ^ (91 / 1000 : ℝ) := by
    change (⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊ : ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one hPowNonneg]
  have hFour : markDepth X r ≤ 4 := min_le_left _ _
  have hTwo : (2 : ℝ) ^ markDepth X r ≤ 16 := by
    calc
      (2 : ℝ) ^ markDepth X r ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hFour
      _ = 16 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
  have hLevel : (markLevel X r : ℝ) ≤
      16 * (X : ℝ) ^ ((91 / 1000) * markDepth X r) := by
    calc
      (markLevel X r : ℝ) ≤ (markCut X : ℝ) ^ markDepth X r :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (2 * (X : ℝ) ^ (91 / 1000 : ℝ)) ^ markDepth X r :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hCut hs
      _ = (2 : ℝ) ^ markDepth X r * (X : ℝ) ^ ((91 / 1000) * markDepth X r) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hPowNonneg, ← Real.rpow_mul hXpos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hXpos.le _)
  have hSBound : markDepth X r ≤
      (497 / 1000 - Real.log (r : ℝ) / Real.log (X : ℝ)) / (91 / 1000) :=
    min_le_right _ _
  have hExponent : Real.log (r : ℝ) / Real.log (X : ℝ) + (91 / 1000) * markDepth X r ≤
      (497 / 1000 : ℝ) := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 91 / 1000 by norm_num)).mp hSBound
    linarith
  have hRadius : (X : ℝ) ^ (Real.log (r : ℝ) / Real.log (X : ℝ)) = (r : ℝ) := by
    rw [Real.rpow_def_of_pos hXpos]
    have h : Real.log (X : ℝ) * (Real.log (r : ℝ) / Real.log (X : ℝ)) =
        Real.log (r : ℝ) := by field_simp
    rw [h, Real.exp_log hrpos]
  calc
    (↑(r * markLevel X r) : ℝ) = (r : ℝ) * (markLevel X r : ℝ) := Nat.cast_mul _ _
    _ ≤ (r : ℝ) * (16 * (X : ℝ) ^ ((91 / 1000) * markDepth X r)) :=
      mul_le_mul_of_nonneg_left hLevel hrpos.le
    _ = 16 * (X : ℝ) ^
        (Real.log (r : ℝ) / Real.log (X : ℝ) + (91 / 1000) * markDepth X r) := by
      rw [Real.rpow_add hXpos, hRadius]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXreal.le hExponent) (by norm_num)

theorem marked_integer_level (X r : ℕ) (hX : 1 < X)
    (hrZ : markCut X ≤ r) (hrY : r < markUpper X) :
    (3 / 2 : ℝ) ≤ markDepth X r ∧ markDepth X r ≤ 4 ∧
      markCut X ≤ markLevel X r ∧
      ⌈(markLevel X r : ℝ) ^ (1 / markDepth X r)⌉₊ = markCut X ∧
      (↑(r * markLevel X r) : ℝ) ≤ 16 * (X : ℝ) ^ (497 / 1000 : ℝ) := by
  have hZ := markCut_ge_two hX
  have hr : 1 ≤ r := by omega
  obtain ⟨hs, hsFour⟩ := markDepth_bounds hX hr hrY
  obtain ⟨hLevel, hRecover⟩ := floor_rpow_exact hZ (show 1 ≤ markDepth X r by linarith)
  exact ⟨hs, hsFour, hLevel, hRecover, marked_modulus_le hX hr (by linarith)⟩

theorem eventually_marked_level_ge (D₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, markCut X ≤ r → r < markUpper X →
      D₀ ≤ markLevel X r := by
  have hGrow := (tendsto_rpow_atTop (show (0 : ℝ) < 91 / 1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hGrow.eventually_ge_atTop (D₀ : ℝ)]
    with X hX hCut
  intro r hrZ hrY
  have hCutNat : D₀ ≤ markCut X := by
    have h : (D₀ : ℝ) ≤ (markCut X : ℝ) := hCut.trans (Nat.le_ceil _)
    exact_mod_cast h
  exact hCutNat.trans (marked_integer_level X r (by omega) hrZ hrY).2.2.1

theorem eventually_marked_modulus_le :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℕ, markCut X ≤ r → r < markUpper X →
      (↑(r * markLevel X r) : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) := by
  have hGrow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hGrow.eventually_ge_atTop 16] with X hX hSlack
  intro r hrZ hrY
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  calc
    (↑(r * markLevel X r) : ℝ) ≤ 16 * (X : ℝ) ^ (497 / 1000 : ℝ) :=
      (marked_integer_level X r (by omega) hrZ hrY).2.2.2.2
    _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (497 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hSlack (Real.rpow_nonneg hXpos.le _)
    _ = (X : ℝ) ^ (249 / 500 : ℝ) := by
      rw [← Real.rpow_add hXpos]
      norm_num

end

end Chen39P2MarkerIntegerLevel

#print axioms Chen39P2MarkerIntegerLevel.markCut_ge_two
#print axioms Chen39P2MarkerIntegerLevel.markDepth_bounds
#print axioms Chen39P2MarkerIntegerLevel.floor_rpow_exact
#print axioms Chen39P2MarkerIntegerLevel.marked_modulus_le
#print axioms Chen39P2MarkerIntegerLevel.marked_integer_level
#print axioms Chen39P2MarkerIntegerLevel.eventually_marked_level_ge
#print axioms Chen39P2MarkerIntegerLevel.eventually_marked_modulus_le
