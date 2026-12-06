import Chen39LinearSieveAudit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The fixed-depth consequence of the community's general Suzuki lower
density theorem, including a uniform explicit lower coefficient for
depths in \((2,4]\).
-/

namespace Chen39LinearSieveAudit

open Filter Finset
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical

/-- For fixed sieve depth and accuracy, the threshold is independent of
the finite sieve instance and of its adaptive finite depth. -/
theorem fixed_rosser_lower_at_depth {K s ε : ℝ} (hK : 2 ≤ K) (hs : 2 ≤ s) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      (suzukiContinuousLowerFactor s - ε) * suzukiVProduct S (z : ℝ) ≤
        lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  have hSource : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, hAll⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hSource
  obtain ⟨_, _, C, _, _, hC, hAll⟩ := hAll C₁ le_rfl
  obtain ⟨Dσ, _, hSigma⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  obtain ⟨DE, hError⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith)
    (by linarith) ε hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hLocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have hErr := (hError (D : ℝ) hDE depth).2
  have hMain := hAll S K hK hLocal D hD₂ s hs (hSigma (D : ℝ) hDσ) hz
  change (suzukiContinuousLowerFactor s - ε) * suzukiVProduct S z ≤
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z)
  rw [mul_comm (suzukiContinuousLowerFactor s - ε)]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hErr.le _) (suzukiVProduct_pos S z).le).trans hMain

theorem suzuki_lower_first_interval_expression {s : ℝ} (h₂ : 2 ≤ s) (h₄ : s ≤ 4) :
    suzukiContinuousLowerFactor s =
      suzukiLowerSieveAmplitude * Real.log (s - 1) / s := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
    jr1965Section13HatSourceContract h₂ h₄, suzukiLowerSieveFactorFirstInterval_eq_log h₂ h₄]

/-- The first interval needs only positivity of the amplitude. Its exact
normalization by Euler's constant is unnecessary for this bound. -/
theorem linear_le_suzuki_lower_first_interval {s : ℝ} (h₂ : 2 ≤ s) (h₄ : s ≤ 4) :
    (s - 2) / 4 ≤ suzukiContinuousLowerFactor s := by
  have hAmplitude : 3 ≤ suzukiLowerSieveAmplitude := by
    unfold suzukiLowerSieveAmplitude
    have hTail : 0 ≤ ∑' k : ℕ, suzukiLayer 1 2 (2 * k + 1) 3 :=
      tsum_nonneg suzuki_oddLayer_at_three_nonneg
    linarith
  have hSub : 0 < s - 1 := by linarith
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hSub)
  rw [Real.log_inv] at hLog
  have hFraction : (s - 2) / (s - 1) = 1 - (s - 1)⁻¹ := by
    field_simp
    ring
  have hLogLower : (s - 2) / 3 ≤ Real.log (s - 1) := calc
    _ ≤ (s - 2) / (s - 1) :=
      div_le_div_of_nonneg_left (by linarith) hSub (by linarith)
    _ ≤ _ := by rw [hFraction]; linarith
  rw [suzuki_lower_first_interval_expression h₂ h₄]
  have hS : 0 < s := by linarith
  apply (le_div_iff₀ hS).mpr
  calc
    (s - 2) / 4 * s ≤ (s - 2) / 4 * 4 := by gcongr
    _ = 3 * ((s - 2) / 3) := by ring
    _ ≤ 3 * Real.log (s - 1) := mul_le_mul_of_nonneg_left hLogLower (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hAmplitude (Real.log_nonneg (by linarith))

/-- For every fixed \(2<s\le4\) the lower comparison is positive, with
the threshold still uniform over dimension-one instances. -/
theorem fixed_rosser_lower_first_interval {K s : ℝ} (hK : 2 ≤ K)
    (h₂ : 2 < s) (h₄ : s ≤ 4) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      ((s - 2) / 8) * suzukiVProduct S (z : ℝ) ≤
        lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  obtain ⟨D₀, hD₀⟩ :=
    fixed_rosser_lower_at_depth hK h₂.le (show 0 < (s - 2) / 8 by positivity)
  refine ⟨D₀, ?_⟩
  intro D hD S hLocal hZ z
  have hMargin : (s - 2) / 8 ≤ suzukiContinuousLowerFactor s - (s - 2) / 8 := by
    linarith only [linear_le_suzuki_lower_first_interval h₂.le h₄]
  exact (mul_le_mul_of_nonneg_right hMargin (suzukiVProduct_pos S z).le).trans
    (hD₀ D hD S hLocal hZ)

/-- If every prime factor lies at or above z, a cutoff with \(z^5>X\)
certifies \(P_4\), counting prime factors with multiplicity. -/
theorem omega_le_four_of_rough {t X z : ℕ} (ht : 0 < t) (hX : t ≤ X)
    (hz : 0 < z) (hzX : X < z ^ 5)
    (hRough : ∀ p ∈ t.primeFactorsList, z ≤ p) : t.primeFactorsList.length ≤ 4 := by
  have hProd : z ^ t.primeFactorsList.length ≤ t := by
    have h := List.pow_length_le_prod t.primeFactorsList z hRough
    rwa [Nat.prod_primeFactorsList ht.ne'] at h
  by_contra! hBad
  have hPower : z ^ 5 ≤ z ^ t.primeFactorsList.length :=
    Nat.pow_le_pow_right hz (by omega)
  exact (hPower.trans (hProd.trans hX)).not_gt hzX

#print axioms fixed_rosser_lower_at_depth
#print axioms linear_le_suzuki_lower_first_interval
#print axioms fixed_rosser_lower_first_interval
#print axioms omega_le_four_of_rough

/-- For every modulus coprime to 10 the affine form \(5u-2\) has exactly
one reduced class of solutions. This is the local input for \(\nu(d)=1/\varphi(d)\). -/
theorem affine_cofactor_reduced_class {d : ℕ} (hd : 0 < d) (hCoprime : Nat.Coprime 10 d) :
    ∃ a < d, a.Coprime d ∧ ∀ u : ℕ, 1 ≤ u → (d ∣ 5 * u - 2 ↔ u ≡ a [MOD d]) := by
  have hTwo : Nat.Coprime 2 d := hCoprime.coprime_dvd_left (by decide)
  have hFive : Nat.Coprime 5 d := hCoprime.coprime_dvd_left (by decide)
  let _ : NeZero d := ⟨hd.ne'⟩
  let k := ZMod.unitOfCoprime 5 hFive
  let v := k⁻¹ * ZMod.unitOfCoprime 2 hTwo
  let a := (v : ZMod d).val
  have hK : (k : ZMod d) = 5 := ZMod.coe_unitOfCoprime 5 hFive
  have hV : k * v = ZMod.unitOfCoprime 2 hTwo := by
    dsimp only [v]
    group
  have hRoot : (5 : ZMod d) * (a : ZMod d) = 2 := by
    dsimp only [a]
    rw [ZMod.natCast_zmod_val, ← hK, ← Units.val_mul, hV]
    exact ZMod.coe_unitOfCoprime 2 hTwo
  refine ⟨a, ZMod.val_lt _, ZMod.val_coe_unit_coprime v, ?_⟩
  intro u hu
  rw [← ZMod.natCast_eq_zero_iff (5 * u - 2) d,
    Nat.cast_sub (by omega : 2 ≤ 5 * u), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, sub_eq_zero,
    ← ZMod.natCast_eq_natCast_iff, ← hRoot, ← hK]
  exact k.mul_right_inj

#print axioms affine_cofactor_reduced_class

/-- The arbitrary fixed-depth lower bound on the cofactor band, with the
actual absolute progression remainders at the supplied level. -/
theorem cofactor_band_lower_first_interval {s : ℝ} (hs₂ : 2 < s) (hs₄ : s ≤ 4) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∀ (y : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ) (M : ℝ)
        (hWeights : ∀ n, 0 ≤ weights n), 0 ≤ M →
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      let P := bandProduct y z
      let S := cofactorSieve y z U weights M hWeights
      (((s - 2) / 8) * M) * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S -
        (∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d|) ≤
        ∑ u ∈ U, if Nat.Coprime P (5 * u - 2) then weights u else 0 := by
  obtain ⟨K, hK, hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀, hLower⟩ := fixed_rosser_lower_first_interval hK hs₂ hs₄
  refine ⟨max D₀ 2, ?_⟩
  intro D hD y U weights M hWeights hM z P S
  have hD₂ : 2 ≤ D := (le_max_right _ _).trans hD
  have hDreal : (1 : ℝ) < (D : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hs : 0 < s := by linarith
  have hz : 2 ≤ z := by
    apply Nat.lt_ceil.mpr
    exact_mod_cast Real.one_lt_rpow hDreal (one_div_pos.mpr hs)
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    calc
      _ ≤ (D : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hDreal.le
          ((div_le_one hs).mpr (by linarith))
      _ = _ := Real.rpow_one _
  have hCut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  obtain ⟨hSum, hProd, hCert⟩ := suzukiDensityProduct_lowerRosserWeight_exact_bridge
    S D z hCut (fun p hp => (hCut p hp).trans_le hzD)
  have hSLocal : HasDimensionOneLocalProductBound S K :=
    hLocal y z (U.image (fun u => 5 * u - 2))
      (fun t => weights ((t + 2) / 5)) M (fun t => hWeights ((t + 2) / 5))
  have h := hLower D ((le_max_left _ _).trans hD) S hSLocal hz
  change ((s - 2) / 8) * suzukiVProduct S z ≤
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at h
  rw [hProd, ← hSum] at h
  have hFinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D _ hCert
    (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes D)
  have hErr : lowerErrSum S D (lowerRosserWeight S.prodPrimes D) ≤
      ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| := by
    exact sum_le_sum fun d _ =>
      mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one _ _ _)
  rw [← cofactor_sieve_siftedSum y z U weights M hWeights]
  refine le_trans (sub_le_sub ?_ hErr) hFinite
  change (((s - 2) / 8) * M) * _ ≤ M * S.mainSum (lowerRosserWeight S.prodPrimes D)
  simpa only [mul_assoc, mul_comm ((s - 2) / 8) M] using mul_le_mul_of_nonneg_left h hM

#print axioms cofactor_band_lower_first_interval

/-- A successful finite band point has no prime factor below the upper
cutoff once all primes at the lower cutoff were already removed. -/
theorem all_prime_factors_ge_of_band_coprime {t y z : ℕ}
    (hLow : ∀ p : ℕ, p.Prime → p ≤ max 2 y → ¬ p ∣ t)
    (hBand : (bandProduct y z).Coprime t) :
    ∀ p ∈ t.primeFactorsList, z ≤ p := by
  intro p hp
  have hpPrime := Nat.prime_of_mem_primeFactorsList hp
  have hpDvd := Nat.dvd_of_mem_primeFactorsList hp
  by_contra! hpz
  have hpY : max 2 y < p := lt_of_not_ge fun h => hLow p hpPrime h hpDvd
  have hpBand := mem_bandPrimes.mpr ⟨hpPrime, hpY, hpz⟩
  have hpProd : p ∣ bandProduct y z := Finset.dvd_prod_of_mem _ hpBand
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpPrime, hpProd, hpDvd⟩) hBand

/-- The explicit positive Richert margin when only the \(s=4\) lower
and \(s=2\) upper analytic main terms are used. -/
theorem richert_fixed_four_two_margin :
    0 < Real.log 3 - (Real.log (68 / 23) - (6 / 17) * Real.log (23 / 8)) -
        (15 / 34) * Real.log 2 - 1 / 100 - 2 / 250 := by
  have hThree : Real.log (68 / 23 : ℝ) < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hExp : Real.exp 1 < (23 / 8 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hLog := Real.log_lt_log (Real.exp_pos 1) hExp
  rw [Real.log_exp] at hLog
  have hTwo : Real.log 2 < (3 / 4 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  linarith only [hThree, hLog, hTwo]

#print axioms all_prime_factors_ge_of_band_coprime
#print axioms richert_fixed_four_two_margin

/-- An explicit integer base for the fixed \(11/5\) application. -/
noncomputable def fourFactorBase (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (21 / 500 : ℝ)⌋₊

theorem fourFactorBase_tendsto : Tendsto fourFactorBase atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have h := ((tendsto_rpow_atTop (show 0 < (21 / 500 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (k : ℝ)
  filter_upwards [h] with X hX
  exact Nat.le_floor hX

theorem eventually_four_factor_radii :
    ∀ᶠ X : ℕ in atTop,
      let base := fourFactorBase X
      2 ≤ base ∧ ((base ^ 11 : ℕ) : ℝ) ≤ (X : ℝ) ^ (231 / 500 : ℝ) ∧
        X < (base ^ 5) ^ 5 := by
  have hGrowth := ((tendsto_rpow_atTop (show 0 < (1 / 1000 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 : ℝ)
  filter_upwards [fourFactorBase_tendsto.eventually (eventually_ge_atTop 2),
    hGrowth, eventually_ge_atTop (2 : ℕ)] with X hBase hDelta hX base
  change 2 ≤ base at hBase
  have hXReal : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXNonneg : 0 ≤ (X : ℝ) := by positivity
  have hSmall : 0 ≤ (X : ℝ) ^ (41 / 1000 : ℝ) := by positivity
  have hSmallOne : 1 ≤ (X : ℝ) ^ (41 / 1000 : ℝ) :=
    (Real.one_lt_rpow hXReal (by norm_num)).le
  have hGap : 2 * (X : ℝ) ^ (41 / 1000 : ℝ) ≤ (X : ℝ) ^ (21 / 500 : ℝ) := calc
    _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (41 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hDelta hSmall
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  have hFloorLower : (X : ℝ) ^ (41 / 1000 : ℝ) ≤ (base : ℝ) := by
    have hFloor := Nat.lt_floor_add_one ((X : ℝ) ^ (21 / 500 : ℝ))
    change (X : ℝ) ^ (21 / 500 : ℝ) < (base : ℝ) + 1 at hFloor
    linarith
  have hFloorUpper : (base : ℝ) ≤ (X : ℝ) ^ (21 / 500 : ℝ) := Nat.floor_le (by positivity)
  have hUpper : ((base ^ 11 : ℕ) : ℝ) ≤ (X : ℝ) ^ (231 / 500 : ℝ) := calc
    _ = (base : ℝ) ^ 11 := Nat.cast_pow _ _
    _ ≤ ((X : ℝ) ^ (21 / 500 : ℝ)) ^ 11 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hFloorUpper _
    _ = _ := by rw [← Real.rpow_mul_natCast hXNonneg]; norm_num
  have hLower : (X : ℝ) ^ (41 / 40 : ℝ) ≤ ((base ^ 25 : ℕ) : ℝ) := calc
    _ = ((X : ℝ) ^ (41 / 1000 : ℝ)) ^ 25 := by
      rw [← Real.rpow_mul_natCast hXNonneg]
      norm_num
    _ ≤ (base : ℝ) ^ 25 := pow_le_pow_left₀ hSmall hFloorLower _
    _ = _ := (Nat.cast_pow _ _).symm
  have hStrict := Real.rpow_lt_rpow_of_exponent_lt hXReal (by norm_num : (1 : ℝ) < 41 / 40)
  rw [Real.rpow_one] at hStrict
  have hFinal : X < base ^ 25 := by exact_mod_cast hStrict.trans_le hLower
  exact ⟨hBase, hUpper, by simpa only [← pow_mul] using hFinal⟩

#print axioms eventually_four_factor_radii

/-- A band divisor stays inside the full primorial used by the BV budget. -/
theorem bandProduct_dvd_primorial (y z : ℕ) :
    bandProduct y z ∣ z.primesLE.prod id :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

theorem bandProduct_coprime_wheel {y z : ℕ} (hY : 7 ≤ y) :
    (bandProduct y z).Coprime 210 := by
  rw [bandProduct, Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hpPrime, hpY, _⟩ := mem_bandPrimes.mp hp
  apply hpPrime.coprime_iff_not_dvd.mpr
  have hpSeven : 7 < p := hY.trans_lt ((le_max_right _ _).trans_lt hpY)
  have hAvoid (k : ℕ) (hPos : 0 < k) (hLe : k ≤ 7) : ¬ p ∣ k :=
    Nat.not_dvd_of_pos_of_lt hPos (hLe.trans_lt hpSeven)
  rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by decide]
  simp only [hpPrime.dvd_mul, hAvoid 2 (by decide) (by decide),
    hAvoid 3 (by decide) (by decide), hAvoid 5 (by decide) (by decide),
    hAvoid 7 (by decide) (by decide), or_self, not_false_eq_true]

#print axioms bandProduct_coprime_wheel

end Chen39LinearSieveAudit
