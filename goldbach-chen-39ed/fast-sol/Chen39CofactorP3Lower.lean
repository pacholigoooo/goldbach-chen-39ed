import Chen39LinearSieveAuditNear
import Chen39CofactorP3Radii
import Chen39LinearSieveAuditOfficialSlice

namespace Chen39CofactorP3Lower

open Finset Chen39CofactorP3Radii Chen39LinearSieveAudit Chen39CofactorP4Hybrid
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical
noncomputable section

def amplitude : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem amplitude_pos : 0 < amplitude := by unfold amplitude; positivity

theorem lower_at_three : suzukiContinuousLowerFactor 3 = amplitude * (Real.log 2 / 3) := by
  rw [suzuki_lower_first_interval_expression (by norm_num) (by norm_num),
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract]
  unfold amplitude
  norm_num
  ring

theorem three_rounding (B : ℕ) : ⌈(lowerLevel B : ℝ) ^ (1 / 3 : ℝ)⌉₊ = lowerCut B := by
  unfold lowerLevel lowerCut
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg B),
    show ((48 : ℕ) : ℝ) * (1 / 3 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

def lowerRemainder (y B : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ d ∈ (bandProduct y (lowerCut B)).divisors.filter (fun d => d < lowerLevel B),
    |(∑ u ∈ A, if d ∣ 5 * u - 2 then w u else 0) - M / (d.totient : ℝ)|

theorem cofactor_band_lower_at_three {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (M : ℝ),
      (∀ u, 0 ≤ w u) → 0 ≤ M →
      (amplitude * (Real.log 2 / 3) - ε) * M * bandDensity y (lowerCut B) -
        lowerRemainder y B A w M ≤
      ∑ u ∈ A, if Nat.Coprime (bandProduct y (lowerCut B)) (5 * u - 2) then w u else 0 := by
  obtain ⟨K, hK, hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀, hD₀⟩ := fixed_rosser_lower_at_depth hK (show (2 : ℝ) ≤ 3 by norm_num) hε
  refine ⟨max 2 D₀, ?_⟩
  intro B hB y A w M hw hM
  let z := lowerCut B
  let D := lowerLevel B
  let S := cofactorSieve y z A w M hw
  have hB₂ : 2 ≤ B := (le_max_left _ _).trans hB
  have hBpow (k : ℕ) (hk : 1 ≤ k) : B ≤ B ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < B) hk
  have hD : D₀ ≤ D := ((le_max_right _ _).trans hB).trans (hBpow 48 (by decide))
  have hz : 2 ≤ z := hB₂.trans (hBpow 16 (by decide))
  have hzD : z ≤ D := Nat.pow_le_pow_right (by omega : 0 < B) (by decide)
  have hCut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hSLocal : HasDimensionOneLocalProductBound S K :=
    hLocal y z (A.image (fun u => 5 * u - 2))
      (fun t => w ((t + 2) / 5)) M (fun t => hw ((t + 2) / 5))
  have hL := hD₀ D hD S hSLocal (by rw [show D = lowerLevel B from rfl, three_rounding]; exact hz)
  change (suzukiContinuousLowerFactor 3 - ε) * suzukiVProduct S ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊) at hL
  rw [show D = lowerLevel B from rfl, three_rounding, lower_at_three] at hL
  have hV : suzukiVProduct S (z : ℝ) = bandDensity y z := by
    rw [suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hCut p hp)]
    change (∏ p ∈ (bandProduct y z).primeFactors, (1 - GoldbachRoughFifth.progressionDensity p)) = _
    rw [bandProduct_primeFactors, bandDensity]
  have hMain := mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hCut
  change (amplitude * (Real.log 2 / 3) - ε) * suzukiVProduct S z ≤
    lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) at hL
  rw [hV, ← hMain] at hL
  let W := lowerRosserWeight S.prodPrimes D
  have hCert := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
    (fun p hp => (hCut p hp).trans_le hzD)
  have hFinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D W hCert
    (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes D)
  rw [← cofactor_sieve_siftedSum y z A w M hw]
  apply le_trans _ hFinite
  apply sub_le_sub
  · change _ ≤ M * S.mainSum W
    exact (by ring : (amplitude * (Real.log 2 / 3) - ε) * M * bandDensity y z =
      M * ((amplitude * (Real.log 2 / 3) - ε) * bandDensity y z)).trans_le (mul_le_mul_of_nonneg_left hL hM)
  · change (∑ d ∈ (bandProduct y z).divisors.filter (fun d => d < D), |W d| * |S.rem d|) ≤ lowerRemainder y B A w M
    apply sum_le_sum
    intro d _
    rw [← cofactor_sieve_remainder y z A w M hw d]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one ..)

#print axioms cofactor_band_lower_at_three

end
end Chen39CofactorP3Lower
