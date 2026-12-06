import Chen39SwitchedPrimeMainTerm
import Chen39TripleSwitchSeven

/-! The reverse prime-product stock in the same unit as the forward prime window. -/

namespace Chen39P2SwitchMass

open Filter
open Chen39TripleSwitch (lowerShift upperShift endpoint_multiple modulus_phi_multiple)
open Chen39TripleBVStockChange (fullStock)
open scoped Topology

noncomputable def windowUnit (X : ℕ) : ℝ :=
  (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / ((210 : ℕ).totient * Real.log (X : ℝ))

theorem window_unit_reverse_exact {X : ℕ} (hX : 480 ≤ X) :
    (((upperShift X : ℕ) : ℝ) - ((lowerShift X : ℕ) : ℝ)) /
      ((1050 : ℕ).totient * Real.log (X : ℝ)) = windowUnit X := by
  let A := X / 6
  let B := 7 * X / 40
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hLU : lowerShift X ≤ upperShift X := (Chen39TripleSwitchBV.switch_endpoints hX).2.1
  have hEq : upperShift X - lowerShift X = 5 * (B - A) := endpoint_multiple hAB hA
  have hDiff : (upperShift X : ℝ) - (lowerShift X : ℝ) = 5 * ((B : ℝ) - (A : ℝ)) := by
    rw [← Nat.cast_sub hLU, hEq, Nat.cast_mul, Nat.cast_sub hAB]
    norm_num
  rw [hDiff, windowUnit, modulus_phi_multiple, Nat.cast_mul, Nat.cast_ofNat]
  dsimp only [B, A]
  ring

private theorem normalized_stock_le {X Z Y : ℕ} (hX : 50000 ≤ X)
    (hStock : fullStock X Z Y ≤ (548263 / 1000000 / 24) * (X : ℝ) / Real.log (X : ℝ)) :
    fullStock X Z Y / (1050 : ℕ).totient ≤ (11 / 20) * windowUnit X := by
  have hx : (50000 : ℝ) ≤ X := by exact_mod_cast hX
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hA : 6 * ((X / 6 : ℕ) : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (show 6 * (X / 6) ≤ X by omega)
  have hB : (7 : ℝ) * X ≤ 40 * (((7 * X / 40 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show 7 * X ≤ 40 * (7 * X / 40 + 1) by omega)
  have hNumeric : (548263 / 1000000 / 24 : ℝ) * X / 5 ≤
      (11 / 20) * (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) := by
    linarith only [hx, hA, hB]
  calc
    _ ≤ ((548263 / 1000000 / 24 : ℝ) * X / Real.log (X : ℝ)) / (1050 : ℕ).totient :=
      div_le_div_of_nonneg_right hStock (by positivity)
    _ = ((548263 / 1000000 / 24 : ℝ) * X / 5) /
        ((210 : ℕ).totient * Real.log (X : ℝ)) := by
      rw [modulus_phi_multiple, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ ((11 / 20) * (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ))) /
          ((210 : ℕ).totient * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_right hNumeric (mul_nonneg (by positivity) hLog.le)
    _ = _ := by unfold windowUnit; ring

theorem actual_stock_le_common_window :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      fullStock X Z Y / (1050 : ℕ).totient ≤ (11 / 20) * windowUnit X := by
  filter_upwards [Chen39SwitchedPrimeMainTerm.at_one_eleventh, eventually_ge_atTop (50000 : ℕ)]
    with X hStock hX
  exact normalized_stock_le hX hStock.1

#print axioms window_unit_reverse_exact
#print axioms actual_stock_le_common_window

end Chen39P2SwitchMass
