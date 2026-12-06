import Chen39CofactorPrimeSieve
import ChenSeventeenProgressions

namespace Chen39CofactorLeft

open Finset Filter
open Chen39CofactorPrimeSieve ChenSeventeenProgressions Chen39NextPositive ChenSquareSample
open scoped Classical Topology

/-- Targets obtained by translating the admissible right half of a Chen block
by the fixed right summand \(5u-8\). -/
noncomputable def shiftedLeftHits (X a u : ℕ) : Finset ℕ :=
  (rightClassChens (X / 2) 30 a).image (fun p => p + rightOf u)

theorem mem_shiftedLeftHits {X a u n : ℕ} (hX : 480 ≤ X) (hU : u ∈ cofactorWindow X)
    (hUPrime : u.Prime) (hUmod : u % 30 = 11) (ha : a = 17 ∨ a = 29)
    (hn : n ∈ shiftedLeftHits X a u) :
    n ∈ ChenPowerRows.window X ∧ n % 30 = (a + 17) % 30 ∧
      (n % 5 = 1 ∨ n % 5 = 4) ∧
      ∃ p, p + rightOf u = n ∧ IsChen p ∧
        p ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
        rightOf u ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
        ((rightOf u + 8) / 5).Prime ∧ (rightOf u + 8).primeFactorsList.length = 2 := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
  obtain ⟨hpI, hpChen, hpClass⟩ := mem_filter.mp hp
  obtain ⟨hpL, hpU⟩ := mem_Icc.mp hpI
  obtain ⟨huL, huU⟩ := mem_Ioc.mp hU
  have hqClass : rightOf u % 30 = 17 := by
    dsimp only [rightOf]
    omega
  have hnClass : (p + rightOf u) % 30 = (a + 17) % 30 := by
    rw [Nat.add_mod, hpClass, hqClass]
  have hn6 : (p + rightOf u) % 6 = 4 := by
    rw [← Nat.mod_mod_of_dvd (p + rightOf u) (by decide : 6 ∣ 30), hnClass]
    rcases ha with rfl | rfl <;> decide
  have hn5 : (p + rightOf u) % 5 = 1 ∨ (p + rightOf u) % 5 = 4 := by
    rw [← Nat.mod_mod_of_dvd (p + rightOf u) (by decide : 5 ∣ 30), hnClass]
    rcases ha with rfl | rfl <;> decide
  have hWin : p + rightOf u ∈ ChenPowerRows.window X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hn6⟩
    all_goals dsimp only [rightOf]; omega
  have huListed : u ∈ primeCofactors X (p + rightOf u) ∅ :=
    mem_filter.mpr ⟨hU, hUPrime, hUmod, by simp⟩
  obtain ⟨_, hqPhys, hpPhys, _, hPrime, hP2, _⟩ :=
    mem_primeCofactors_physical hX hWin hn5 huListed
  have hSubtract : p + rightOf u - rightOf u = p := by omega
  rw [hSubtract] at hpPhys
  exact ⟨hWin, hnClass, hn5, p, rfl, hpChen, hpPhys, hqPhys, hPrime, hP2⟩

/-- The same right summand can be used for both hard rows, once it has been
chosen in the cofactor interval. The counting bound requires no condition on u. -/
theorem shifted_left_hits_log_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ, a = 17 ∨ a = 29 → ∀ u : ℕ,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((shiftedLeftHits X a u).card : ℝ) := by
  obtain ⟨c17, hc17, N17, h17⟩ :=
    right_chens_log_two (d := 30) (a := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c29, hc29, N29, h29⟩ :=
    right_chens_log_two (d := 30) (a := 29)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  let C := min c17 c29
  have hC : 0 < C := lt_min hc17 hc29
  refine ⟨C / 75, by positivity, ?_⟩
  have hHalf : Tendsto (fun X : ℕ => X / 2) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro K
    filter_upwards [eventually_ge_atTop (2 * K)] with X hX
    omega
  have hHalfLog : ∀ᶠ X : ℕ in atTop, 1 ≤ Real.log ((X / 2 : ℕ) : ℝ) :=
    eventually_ge_atTop (1 : ℝ) |>
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hHalf)).eventually
  filter_upwards [hHalf.eventually (eventually_ge_atTop (max N17 N29)), hHalfLog,
    eventually_ge_atTop (6 : ℕ)] with X hHalfSize hLog hX a ha u
  let Y := X / 2
  change max N17 N29 ≤ Y at hHalfSize
  change 1 ≤ Real.log (Y : ℝ) at hLog
  have hYPos : 0 < Y := by dsimp [Y]; omega
  have hXY : (X : ℝ) ≤ 3 * (Y : ℝ) := by
    exact_mod_cast (show X ≤ 3 * Y by dsimp [Y]; omega)
  have hYX : (Y : ℝ) ≤ X := by
    exact_mod_cast (show Y ≤ X by dsimp [Y]; omega)
  have hLogMon := Real.log_le_log (Nat.cast_pos.mpr hYPos) hYX
  have hLogX : 0 < Real.log (X : ℝ) := by linarith
  have hScaleY : scaleLog Y ≤ 5 * Real.log (Y : ℝ) := by
    have hYReal : 0 < (Y : ℝ) := Nat.cast_pos.mpr hYPos
    have hYOne : (1 : ℝ) ≤ Y := by exact_mod_cast hYPos
    have hArg := Real.log_le_log (show 0 < 3 * (Y : ℝ) + 1 by positivity)
      (show 3 * (Y : ℝ) + 1 ≤ 4 * (Y : ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hYReal.ne'] at hArg
    unfold scaleLog
    push_cast
    linarith only [hArg, hLog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hScale : scaleLog Y ≤ 5 * Real.log (X : ℝ) := hScaleY.trans (by linarith)
  have hScalePos := scale_log_pos Y
  have hScaleSq : scaleLog Y ^ 2 ≤ (5 * Real.log (X : ℝ)) ^ 2 := by
    gcongr
  have hCount : C * (Y : ℝ) / scaleLog Y ^ 2 ≤ ((rightClassChens Y 30 a).card : ℝ) := by
    rcases ha with rfl | rfl
    · apply le_trans _ (h17 Y ((le_max_left _ _).trans hHalfSize))
      gcongr
      exact min_le_left _ _
    · apply le_trans _ (h29 Y ((le_max_right _ _).trans hHalfSize))
      gcongr
      exact min_le_right _ _
  have hImage : (shiftedLeftHits X a u).card = (rightClassChens Y 30 a).card := by
    exact card_image_of_injective _ fun _ _ h => Nat.add_right_cancel h
  rw [hImage]
  refine le_trans ?_ hCount
  calc
    (C / 75) * (X : ℝ) / Real.log (X : ℝ) ^ 2 =
        C * ((X : ℝ) / 3) / (5 * Real.log (X : ℝ)) ^ 2 := by
          field_simp
          ring
    _ ≤ C * (Y : ℝ) / (5 * Real.log (X : ℝ)) ^ 2 := by
      gcongr
      linarith
    _ ≤ C * (Y : ℝ) / scaleLog Y ^ 2 := by
      have hNum : 0 ≤ C * (Y : ℝ) := by positivity
      have hDen : 0 < scaleLog Y ^ 2 := by positivity
      exact div_le_div_of_nonneg_left hNum hDen hScaleSq

/-- Both hard rows contain a two-logarithm supply with a genuine left Chen
summand and a single right summand satisfying \(q+8=5u\) for a genuine prime u. -/
theorem eventually_chens_with_prime_cofactor :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, 480 ≤ X ∧
      ∃ u ∈ cofactorWindow X, u.Prime ∧ u % 30 = 11 ∧
        ∀ a : ℕ, a = 17 ∨ a = 29 →
          c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((shiftedLeftHits X a u).card : ℝ) := by
  obtain ⟨c, hc, hCount⟩ := shifted_left_hits_log_sq
  refine ⟨c, hc, ?_⟩
  have hLog : ∀ᶠ X : ℕ in atTop, 30 ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 30)
  filter_upwards [hCount, eventually_prime_cofactor_crt_lower (A := 1) one_pos, hLog,
    eventually_ge_atTop (480 : ℕ)] with X hCountX hPrimes hLogX hX
  have hBound := hPrimes 0 ∅ (by simp)
  simp only [prod_empty, mul_one, Nat.cast_ofNat, Real.rpow_one] at hBound
  have hCard : 0 < ((primeCofactors X 0 ∅).card : ℝ) := by
    have hLogPos : 0 < Real.log (X : ℝ) := by linarith
    have hPos : 0 < (X : ℝ) / (480 * 30 * Real.log (X : ℝ)) := by positivity
    exact hPos.trans_le (hBound hLogX)
  obtain ⟨u, hu⟩ := card_pos.mp (Nat.cast_pos.mp hCard)
  obtain ⟨hU, hUPrime, hUMod, _⟩ := mem_filter.mp hu
  exact ⟨hX, u, hU, hUPrime, hUMod, fun a ha => hCountX a ha u⟩

#print axioms mem_shiftedLeftHits
#print axioms shifted_left_hits_log_sq
#print axioms eventually_chens_with_prime_cofactor

end Chen39CofactorLeft
