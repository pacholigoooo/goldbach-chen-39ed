import Chen39TripleBVApplication

/-! Logarithmic absorption for the high-conductor side of the reverse sieve. -/

namespace Chen39TripleBVHighBudget

open Finset Filter OAI.LargePrimeGaps
open Chen39TripleBVPrimitive Chen39TripleBVApplication
open scoped Topology Classical

/-- One dyadic conductor split works at both product endpoints and covers
the complete modulus budget of the reverse sieve. -/
theorem high_stock_budget_eventually (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ P Q : ℕ,
      (P : ℝ) ≤ 2 * Real.log (X : ℝ) ^ (A + 6) ∧ Q ≤ X ∧
      1050 * (X : ℝ) ^ (499 / 1000 : ℝ) ≤ (Q : ℝ) ∧
      ∀ Z Y U : ℕ, (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Y - 1 : ℕ) → U ≤ X →
        (∑ q ∈ Icc 1 Q, highStockAbs P U (pairedStock Z Y X * highPrimeStock Y X) q /
          (q.totient : ℝ)) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1
  have hPow := hNat.eventually
    (eventually_log_rpow_le_rpow (A + 6) (show 0 < (1 / 1000 : ℝ) by norm_num))
  have hTendScale := (tendsto_rpow_atTop (show 0 < (501 / 1000 : ℝ) by norm_num)).comp hNat
  have hScale := hTendScale.eventually_ge_atTop (2100 : ℝ)
  refine ⟨30000000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog, hPow, hScale] with X hX hLogX hPowX hScaleX
  let x : ℝ := X
  let ell := Real.log x
  let q₀ := 1050 * x ^ (499 / 1000 : ℝ)
  let r := dyadicExponent (ell ^ (A + 6))
  let s := dyadicExponent q₀
  let k := dyadicExponent (X + 1 : ℕ)
  let P : ℕ := 2 ^ r
  let Q : ℕ := 2 ^ s
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hx₁ : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hell : 1 ≤ ell := hLogX
  have hell₀ : 0 < ell := zero_lt_one.trans_le hell
  change ell ^ (A + 6) ≤ x ^ (1 / 1000 : ℝ) at hPowX
  change (2100 : ℝ) ≤ x ^ (501 / 1000 : ℝ) at hScaleX
  have hq₀ : 1 ≤ q₀ := by
    dsimp [q₀]
    have h := Real.one_le_rpow hx₁ (show 0 ≤ (499 / 1000 : ℝ) by norm_num)
    linarith
  have hP := dyadicUpper_bounds (Real.one_le_rpow hell (by linarith : 0 ≤ A + 6))
  have hQ := dyadicUpper_bounds hq₀
  have hQcap : (Q : ℝ) ≤ 2100 * x ^ (499 / 1000 : ℝ) := by
    exact hQ.2.trans_eq (by dsimp [q₀]; ring)
  have hQXr : (Q : ℝ) ≤ x := by
    calc
      _ ≤ 2100 * x ^ (499 / 1000 : ℝ) := hQcap
      _ ≤ x ^ (501 / 1000 : ℝ) * x ^ (499 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hScaleX (by positivity)
      _ = x := by
        rw [← Real.rpow_add hx, show (501 / 1000 + 499 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hQX : Q ≤ X := by
    change (Q : ℝ) ≤ (X : ℝ) at hQXr
    exact_mod_cast hQXr
  have hBudget : q₀ ≤ (Q : ℝ) := hQ.1.le
  have hrs : r ≤ s := by
    apply dyadicExponent_mono
    calc
      _ ≤ x ^ (1 / 1000 : ℝ) := hPowX
      _ ≤ x ^ (499 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
      _ ≤ _ := by dsimp [q₀]; have := Real.rpow_nonneg hx.le (499 / 1000 : ℝ); linarith
  have hsk : s ≤ k :=
    dyadicExponent_mono (hBudget.trans (hQXr.trans (by dsimp [x]; push_cast; linarith)))
  have hk := vaughanBinaryExponent_bounds hX hLogX
  refine ⟨P, Q, hP.2, hQX, hBudget, ?_⟩
  intro Z Y U hY hU
  have hU₀ : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
  have hUx : (U : ℝ) ≤ x := by
    change (U : ℝ) ≤ (X : ℝ)
    exact_mod_cast hU
  have hY₀ : 0 < Y := by
    have hY' := (Real.rpow_pos_of_pos hx (1 / 4 : ℝ)).trans_le hY
    have : 0 < Y - 1 := by exact_mod_cast hY'
    omega
  have hYeq : Y - 1 + 1 = Y := by omega
  have hRootY : x ^ (1 / 1000 : ℝ) ≤ Real.sqrt ((Y - 1 + 1 : ℕ) : ℝ) := by
    rw [hYeq]
    have hYle : ((Y - 1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.sub_le Y 1)
    have hSr := Real.sqrt_le_sqrt (hY.trans hYle)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le] at hSr
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)).trans hSr
  have hMiddle : (U : ℝ) / Real.sqrt ((Y - 1 + 1 : ℕ) : ℝ) ≤ x ^ (999 / 1000 : ℝ) := by
    have hp := Real.rpow_pos_of_pos hx (1 / 1000 : ℝ)
    calc
      _ ≤ x / x ^ (1 / 1000 : ℝ) := div_le_div_of_nonneg_left hU₀ hp hRootY |>.trans
        (div_le_div_of_nonneg_right hUx hp.le)
      _ = _ := by
        conv_lhs => enter [1]; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx, show (1 - 1 / 1000 : ℝ) = 999 / 1000 by norm_num]
  have hTail : (Q : ℝ) * Real.sqrt (U : ℝ) ≤ 2100 * x ^ (999 / 1000 : ℝ) := by
    calc
      _ ≤ (2100 * x ^ (499 / 1000 : ℝ)) * Real.sqrt x :=
        mul_le_mul hQcap (Real.sqrt_le_sqrt hUx) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hx,
          show (499 / 1000 + 1 / 2 : ℝ) = 999 / 1000 by norm_num]
  have hMain : ell ^ (5 : ℕ) * ((U : ℝ) / (P : ℝ)) ≤ x / ell ^ A := by
    have hp : 0 < (P : ℝ) := by dsimp [P]; positivity
    have hEllPow : 0 < ell ^ A := Real.rpow_pos_of_pos hell₀ _
    have hPpow : ell ^ (5 : ℕ) * ell ^ A ≤ (P : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hell₀]
      exact (Real.rpow_le_rpow_of_exponent_le hell (by push_cast; linarith)).trans hP.1.le
    rw [← mul_div_assoc]
    refine (div_le_div_iff₀ hp hEllPow).mpr ?_
    calc
      _ = (U : ℝ) * (ell ^ (5 : ℕ) * ell ^ A) := by ring
      _ ≤ x * (P : ℝ) := mul_le_mul hUx hPpow (by positivity) hx.le
  have hAbsorb : ell ^ (6 : ℕ) * x ^ (999 / 1000 : ℝ) ≤ x / ell ^ A := by
    have h := rpow_absorption (c := (6 : ℝ)) hx hell₀ hPowX
    rw [show (1 - 1 / 1000 : ℝ) = 999 / 1000 by norm_num,
      show (6 - (A + 6) : ℝ) = -A by ring, Real.rpow_neg hell₀.le, ← div_eq_mul_inv] at h
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    simpa only [mul_comm] using h
  have hOuter : (harmonic Q : ℝ) ^ 2 *
      (((s - r : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1008 * ell ^ (5 : ℕ) := by
    have hH := pow_le_pow_left₀ (harmonic_real_nonneg Q) (harmonic_le_twice_log hQX hell) 2
    have hn : ((s - r : ℕ) : ℝ) ≤ 6 * ell :=
      (by exact_mod_cast (Nat.sub_le s r).trans hsk : ((s - r : ℕ) : ℝ) ≤ k).trans hk.2
    have hkPlus : (k : ℝ) + 1 ≤ 7 * ell := by linarith only [hk.2, hell]
    calc
      _ ≤ (2 * ell) ^ 2 * ((6 * ell) * ((6 * ell) * (7 * ell))) :=
        mul_le_mul hH (mul_le_mul hn (mul_le_mul hk.2 hkPlus (by positivity)
          (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hInner : 4 * (U : ℝ) / (P : ℝ) +
      16 * Real.sqrt (conductorHarmonicBound Q) * (U : ℝ) /
        Real.sqrt ((Y - 1 + 1 : ℕ) : ℝ) +
      4 * (Q : ℝ) * conductorHarmonicBound Q * Real.sqrt (U : ℝ) ≤
      4 * ((U : ℝ) / (P : ℝ)) + 25232 * (ell * x ^ (999 / 1000 : ℝ)) := by
    have hHM := sqrt_conductorHarmonicBound_le hQX hell
    have hHT := conductorHarmonicBound_le hQX hell
    have hM := mul_le_mul hHM hMiddle (by positivity) (by positivity)
    have hT := mul_le_mul hHT hTail (by positivity) (by positivity)
    change _ ≤ 2 * ell * x ^ (999 / 1000 : ℝ) at hM
    change _ ≤ 3 * ell * (2100 * x ^ (999 / 1000 : ℝ)) at hT
    calc
      _ = 4 * ((U : ℝ) / (P : ℝ)) +
          16 * (Real.sqrt (conductorHarmonicBound Q) *
            ((U : ℝ) / Real.sqrt ((Y - 1 + 1 : ℕ) : ℝ))) +
          4 * (conductorHarmonicBound Q * ((Q : ℝ) * Real.sqrt (U : ℝ))) := by ring
      _ ≤ 4 * ((U : ℝ) / (P : ℝ)) +
          16 * (2 * ell * x ^ (999 / 1000 : ℝ)) +
          4 * (3 * ell * (2100 * x ^ (999 / 1000 : ℝ))) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (by norm_num)))
          (mul_le_mul_of_nonneg_left hT (by norm_num))
      _ = _ := by ring
  have hHigh := switch_high_conductor_dyadic_bound r (s-r) Z Y X U (Y-1) k
    ((Nat.add_le_add_right hU 1).trans hk.1) (by omega : Y - 1 < Y)
  change _ ≤ _ at hHigh
  simp only [Nat.add_sub_of_le hrs] at hHigh
  refine hHigh.trans ?_
  calc
    _ ≤ (1008 * ell ^ (5 : ℕ)) *
        (4 * ((U : ℝ) / (P : ℝ)) + 25232 * (ell * x ^ (999 / 1000 : ℝ))) := by
      have hNonneg := (conductorHarmonicBound_pos Q).le
      convert mul_le_mul hOuter hInner (by positivity) (by positivity) using 1
      change (harmonic Q : ℝ) ^ 2 * _ = _
      ring
    _ = 1008 * (4 * (ell ^ (5 : ℕ) * ((U : ℝ) / (P : ℝ))) +
        25232 * (ell ^ (6 : ℕ) * x ^ (999 / 1000 : ℝ))) := by ring
    _ ≤ _ := by
      have hNonneg : 0 ≤ x / ell ^ A := by positivity
      change _ ≤ 30000000 * x / ell ^ A
      rw [mul_div_assoc]
      linarith only [hMain, hAbsorb, hNonneg]

#print axioms high_stock_budget_eventually

end Chen39TripleBVHighBudget
