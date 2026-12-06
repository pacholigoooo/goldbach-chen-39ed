import ChenCommonRoughLeft
import ChenTrimmedShiftMoments

namespace ChenRoughLeftTail

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.WindowModel ChenSquareSample.RoughModel
open ChenSquareSample.ChenMinor Chen39NextPositive ChenCommonRoughLeft ChenTrimmedShiftMoments
open scoped Classical Topology

open private Chen39NextPositive.twinRoots Chen39NextPositive.twin_roots_admissible
  Chen39NextPositive.twin_density_le Chen39NextPositive.primes_eq from Chen39NextPositiveSieve

private theorem upper_strip_sieve {X H w : ℕ} {α : ℝ} {P : Finset ℕ}
    (hw : 2 ≤ w) (hCut : (w : ℝ) ≤ (X : ℝ) ^ α) (hP : P ⊆ rightRoughChens X α) :
    (((P.filter fun p => ¬p + H ≤ 2 * X).card : ℝ)) ≤
      4 * ((H : ℝ) + 1) * density Chen39NextPositive.twinRoots w + (w : ℝ) ^ 2080 := by
  have hSub : (P.filter fun p => ¬p + H ≤ 2 * X) ⊆
      sifted Chen39NextPositive.twinRoots w (2 * X - H) (2 * X) := by
    intro p hp
    obtain ⟨hpP, hpTail⟩ := mem_filter.mp hp
    obtain ⟨hWindow, _, _, hRough⟩ := mem_rightRoughChens.mp (hP hpP)
    have hpHi := (mem_Icc.mp hWindow).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpHi⟩, ?_⟩
    intro ℓ hℓ hBad
    rw [Chen39NextPositive.primes_eq] at hℓ
    obtain ⟨hℓw, hPrime⟩ := Nat.mem_primesLE.mp hℓ
    have hPr := hRough ℓ hPrime ((Nat.cast_le.mpr hℓw).trans hCut)
    simp only [Chen39NextPositive.twinRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with h | h
    · exact hPr.1 ((ZMod.natCast_eq_zero_iff p ℓ).mp h)
    · apply hPr.2 ((ZMod.natCast_eq_zero_iff (p + 2) ℓ).mp ?_)
      push_cast
      linear_combination h
  have hBrun : ((sifted Chen39NextPositive.twinRoots w (2 * X - H) (2 * X)).card : ℝ) ≤
      4 * (((2 * X - (2 * X - H) + 1 : ℕ) : ℝ)) * density Chen39NextPositive.twinRoots w + (w : ℝ) ^ 2080 := by
    simpa only [Nat.cast_pow, Chen39NextPositive.primes_eq, density, ← pow_mul,
      show 8 * (128 + 2) * 2 = 2080 by decide] using
      (interval_upper Chen39NextPositive.twinRoots hw (lo := 2 * X - H) (hi := 2 * X)
        (Nat.sub_le ..) Chen39NextPositive.twin_roots_admissible)
  have hSize : ((2 * X - (2 * X - H) + 1 : ℕ) : ℝ) ≤ (H : ℝ) + 1 := by
    exact_mod_cast (show 2 * X - (2 * X - H) + 1 ≤ H + 1 by omega)
  have hDensity : 0 ≤ density Chen39NextPositive.twinRoots w := prod_nonneg fun ℓ hℓ => by
    linarith only [(Chen39NextPositive.twin_roots_admissible ℓ (Nat.prime_of_mem_primesLE hℓ)).2]
  have hScale : 4 * (((2 * X - (2 * X - H) + 1 : ℕ) : ℝ)) * density Chen39NextPositive.twinRoots w ≤
      4 * ((H : ℝ) + 1) * density Chen39NextPositive.twinRoots w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by norm_num)) hDensity
  calc
    _ ≤ ((sifted Chen39NextPositive.twinRoots w (2 * X - H) (2 * X)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hSub)
    _ ≤ _ := hBrun
    _ ≤ _ := add_le_add hScale le_rfl

/-- The number lost from any upper strip is controlled by its own length at
the two-form sieve scale. The eventual threshold is uniform in the cap. -/
theorem eventually_upper_strip_card_le {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ (H : ℕ) (P : Finset ℕ),
      P ⊆ rightRoughChens X α →
      (((P.filter fun p => ¬p + H ≤ 2 * X).card : ℝ)) ≤
        B * ((H : ℝ) + 1) / Real.log (X : ℝ) ^ 2 + (X : ℝ) ^ (1 / 2 : ℝ) := by
  let β : ℝ := min α (1 / 131072)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβa : β ≤ α := min_le_left ..
  have hβb : β ≤ 1 / 131072 := min_le_right ..
  refine ⟨8 / β ^ 2, by positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPower := (tendsto_rpow_atTop hβ).comp hCast
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 2, hLog.eventually_ge_atTop 1]
    with X hOne hPow hLogX H P hP
  let w := ⌊(X : ℝ) ^ β⌋₊
  have hXOne : (1 : ℝ) ≤ X := by exact_mod_cast hOne
  have hXPos := zero_lt_one.trans_le hXOne
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLogX
  have hw : 2 ≤ w := Nat.le_floor (by simpa using hPow)
  have hFloor : (w : ℝ) ≤ (X : ℝ) ^ β := Nat.floor_le (by positivity)
  have hCut := hFloor.trans (Real.rpow_le_rpow_of_exponent_le hXOne hβa)
  have hLogw : β * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hXPos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hXPos _) (Nat.lt_floor_add_one _).le
  have hDensity : density Chen39NextPositive.twinRoots w ≤ 2 / (β * Real.log (X : ℝ)) ^ 2 :=
    (Chen39NextPositive.twin_density_le w hw).trans (div_le_div_of_nonneg_left (by norm_num)
      (sq_pos_of_pos (mul_pos hβ hLogPos)) (pow_le_pow_left₀ (mul_pos hβ hLogPos).le hLogw 2))
  have hErr : (w : ℝ) ^ 2080 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hFloor _).trans ?_
    rw [← Real.rpow_mul_natCast hXPos.le]
    apply Real.rpow_le_rpow_of_exponent_le hXOne
    have hb := mul_le_mul_of_nonneg_right hβb (show (0 : ℝ) ≤ 2080 by norm_num)
    norm_num at hb ⊢
    linarith only [hb]
  calc
    _ ≤ 4 * ((H : ℝ) + 1) * density Chen39NextPositive.twinRoots w + (w : ℝ) ^ 2080 :=
      upper_strip_sieve hw hCut hP
    _ ≤ 4 * ((H : ℝ) + 1) * (2 / (β * Real.log (X : ℝ)) ^ 2) + (X : ℝ) ^ (1 / 2 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hDensity (by positivity)) hErr
    _ = _ := by field_simp [hβ.ne', hLogPos.ne']; ring

/-- One fixed genuine support retains its logarithm-square lower bound even
after truncating all shifts by one cap of sufficiently small linear size. -/
theorem eventually_trimmed_genuine_support_log_sq :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ a θ : ℝ, 0 < a ∧ 0 < θ ∧ ∀ᶠ X : ℕ in atTop,
      rightBlockSupport X k ⊆ rightRoughChens X (rankAlpha k) ∧ ∀ H : ℕ, (H : ℝ) ≤ θ * X →
        a * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((trimmedLeft X H (rightBlockSupport X k)).card : ℝ) := by
  obtain ⟨k, hk, c, hc, X₀, hSupport⟩ := right_genuine_block_log_sq
  obtain ⟨B, hB, hTail⟩ := eventually_upper_strip_card_le hk
  let θ : ℝ := c / (8 * B)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  refine ⟨k, hk, c / 2, θ, half_pos hc, hθ, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hErr := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < c / 4 by positivity)
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hCast.eventually_ge_atTop (1 / θ), hCast.eventually hErr, hTail] with X hX hOne hLogX hBig hSmall hStrip
  obtain ⟨hSet, hMass⟩ := hSupport X hX
  refine ⟨hSet, ?_⟩
  intro H hH
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLogX
  have hθX : 1 ≤ θ * (X : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp hBig
  have hCap : (H : ℝ) + 1 ≤ 2 * (θ * X) := by linarith only [hH, hθX]
  have hEdge : B * ((H : ℝ) + 1) / Real.log (X : ℝ) ^ 2 ≤ (c / 4) * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hCap hB.le).trans_eq ?_) (sq_nonneg _)
    dsimp only [θ]
    field_simp [hB.ne']
    ring
  change ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ (c / 4) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hSmall
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hXPos.le _)] at hSmall
  have hRoot : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (c / 4) * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hLogPos)).mpr
    calc
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * ((c / 4) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = (c / 4) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hXPos]; norm_num
  have hRemoved := (hStrip H (rightBlockSupport X k) hSet).trans (add_le_add hEdge hRoot)
  have hSplit : ((trimmedLeft X H (rightBlockSupport X k)).card : ℝ) +
      (((rightBlockSupport X k).filter (fun p => ¬p + H ≤ 2 * X)).card : ℝ) = ((rightBlockSupport X k).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := rightBlockSupport X k) (fun p => p + H ≤ 2 * X)
  rw [mul_div_assoc] at hMass ⊢
  rw [mul_div_assoc] at hRemoved
  linarith only [hMass, hRemoved, hSplit]

end ChenRoughLeftTail
