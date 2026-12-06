import ChenForcedFiveRootUpper
import ChenSquareTailLittleO

namespace ChenForcedFiveCapacity

open Finset Filter ChenForcedFiveRootUpper ChenQuadBrunOverlap ChenSquareSample.WindowModel
open ChenSquareSample.RoughModel ChenSquareTailLittleO

open private ChenQuadLocalLoss.log2_envelope ChenQuadLocalLoss.logFactor ChenQuadLocalLoss.logFactor_pos
  from ChenQuadLocalLoss
open private ChenSquareTailLittleO.eventually_target_penalty from ChenSquareTailLittleO

private theorem eventually_fifth_collision {C : ℝ} (hC : 0 < C)
    (hDiv : ∀ D : ℕ, 0 < D → primeProduct D.primeFactors ≤
      C * (1 + Real.log ((Nat.log 2 D : ℝ) + 2))) :
    ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X,
      primeProduct (fifthCollision n).primeFactors ≤ 2 * (C * ChenQuadLocalLoss.logFactor) * logLogFactor X := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (40 : ℕ), hLog.eventually_ge_atTop 1] with X hX hLogX n hn
  change 1 ≤ Real.log (X : ℝ) at hLogX
  let H := 2 * X + 10
  let D := fifthCollision n
  have hD : 0 < D := by dsimp [D, fifthCollision]; positivity
  have ht : 0 < H + 2 := by omega
  have h₈ : n + 8 ≤ H + 2 := by dsimp [H]; omega
  have h₁₀ : n + 10 ≤ H + 2 := by dsimp [H]; omega
  have hSize : D ≤ (10 * (H + 2)) ^ 3 := by
    calc
      _ ≤ 30 * (H + 2) * (H + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 30 h₈) h₁₀
      _ = 30 * (H + 2) ^ 2 := by ring
      _ ≤ 10 ^ 3 * (H + 2) ^ 3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
      _ = _ := by ring
  let T : ℝ := 10 * ((H : ℝ) + 2)
  have hT : 3 ≤ T := by dsimp [T]; linarith only [Nat.cast_nonneg (α := ℝ) H]
  have hTPos : 0 < T := by linarith
  have hIn : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTPos).mpr (Real.exp_one_lt_three.le.trans hT)
  have hX40 : (40 : ℝ) ≤ X := Nat.cast_le.mpr hX
  have hTLarge : T ≤ (X : ℝ) ^ 2 := by
    dsimp [T, H]
    push_cast
    nlinarith only [hX40, mul_nonneg (show 0 ≤ (X : ℝ) - 40 by linarith) (Nat.cast_nonneg (α := ℝ) X)]
  have hLogLe := Real.log_le_log hTPos hTLarge
  rw [Real.log_pow, Nat.cast_ofNat] at hLogLe
  have hLogLog := Real.log_le_log (zero_lt_one.trans_le hIn) hLogLe
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans_le hLogX).ne'] at hLogLog
  have hCompare : 1 + Real.log (Real.log T) ≤ 2 * logLogFactor X := by
    unfold logLogFactor
    linarith only [hLogLog, Real.log_two_lt_d9, Real.log_nonneg hLogX]
  have hFactor := ChenQuadLocalLoss.logFactor_pos
  calc
    _ ≤ C * (1 + Real.log ((Nat.log 2 D : ℝ) + 2)) := hDiv D hD
    _ ≤ C * (ChenQuadLocalLoss.logFactor * (1 + Real.log (Real.log T))) :=
      mul_le_mul_of_nonneg_left (ChenQuadLocalLoss.log2_envelope hD hSize) hC.le
    _ ≤ C * (ChenQuadLocalLoss.logFactor * (2 * logLogFactor X)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCompare hFactor.le) hC.le
    _ = _ := by ring

/-- A fifth logarithm for the genuine prime cofactor, uniformly in the target.
The fixed power cutoff can be taken smaller than the four-anchor roughness. -/
theorem eventually_cofactor_card_le {κ : ℝ} (hκ : 0 < κ) (hκsmall : κ ≤ 1 / 16384) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X, n % 6 = 4 →
      ((cofactorPrimeSlice n ⌊(X : ℝ) ^ κ⌋₊).card : ℝ) ≤
        K * (X : ℝ) * logLogFactor X ^ 3 / Real.log (X : ℝ) ^ 5 + (X : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨A, hA, hQuad⟩ := ChenSquareTailLittleO.eventually_target_penalty
  obtain ⟨C, hC, hDiv⟩ := ChenQuadLocalLoss.divisor_prime_product_log2
  let F := ChenQuadLocalLoss.logFactor
  have hF : 0 < F := ChenQuadLocalLoss.logFactor_pos
  let K := 24576 * A * C * F / κ ^ 5
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hPow := (tendsto_rpow_atTop hκ).comp hCast
  filter_upwards [eventually_ge_atTop (2 : ℕ), hPow.eventually_ge_atTop 2, hLog.eventually_ge_atTop 1,
    hQuad, eventually_fifth_collision hC hDiv] with X hX hPowX hLogX hQuadX hFifthX n hNX hn
  let w := ⌊(X : ℝ) ^ κ⌋₊
  let G := logLogFactor X
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  change (2 : ℝ) ≤ (X : ℝ) ^ κ at hPowX
  change 1 ≤ Real.log (X : ℝ) at hLogX
  have hL : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLogX
  have hG : 0 < G := by dsimp [G, logLogFactor]; linarith only [Real.log_nonneg hLogX]
  have hW : 2 ≤ w := Nat.le_floor hPowX
  have hLogW : κ * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx κ) (Nat.lt_floor_add_one ((X : ℝ) ^ κ)).le
    rwa [Real.log_rpow hx] at h
  have hSize : (n : ℝ) + 1 ≤ 3 * (X : ℝ) := by exact_mod_cast (show n + 1 ≤ 3 * X by omega)
  have hQuadBound := hQuadX n hNX hn
  have hFifthBound := hFifthX n hNX
  have hQuad₀ := zero_le_one.trans (one_le_quadPenalty (n + 2))
  have hFifth₀ : 0 ≤ primeProduct (fifthCollision n).primeFactors :=
    zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  have hWErr : (w : ℝ) ^ 4128 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ κ) ^ 4128 := pow_le_pow_left₀ (Nat.cast_nonneg w) (Nat.floor_le (by positivity)) _
      _ = (X : ℝ) ^ (κ * (4128 : ℝ)) := by rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hκsmall])
  have hNumer : 4096 * ((n : ℝ) + 1) * quadPenalty (n + 2) * primeProduct (fifthCollision n).primeFactors ≤
      4096 * (3 * (X : ℝ)) * (A * G ^ 2) * (2 * (C * F) * G) := by gcongr
  refine (cofactor_prime_slice_card_le hn hW).trans ?_
  calc
    _ ≤ 4096 * (3 * (X : ℝ)) * (A * G ^ 2) * (2 * (C * F) * G) / (κ * Real.log (X : ℝ)) ^ 5 +
        (X : ℝ) ^ (1 / 2 : ℝ) := add_le_add
      ((div_le_div_of_nonneg_right hNumer (pow_nonneg ((mul_pos hκ hL).trans_le hLogW).le _)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hκ hL) _)
          (pow_le_pow_left₀ (mul_pos hκ hL).le hLogW _))) hWErr
    _ = _ := by dsimp only [K]; ring

end ChenForcedFiveCapacity
