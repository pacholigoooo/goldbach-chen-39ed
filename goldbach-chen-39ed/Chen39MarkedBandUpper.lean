import Chen39CofactorP4Hybrid
import Chen39LinearSieveAuditOfficialSlice

/-! Fixed upper sieve at depth two and lower sieve at depth three for
the integer cofactor 5u-2. Both bounds allow an arbitrary nonnegative
weight, for example the prime weight times the low-prime presieve. -/

namespace Chen39MarkedBandUpper

open Finset MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Chen39LinearSieveAudit Chen39CofactorP4Hybrid
open scoped Classical
noncomputable section

def error (y z D : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) :=
  ∑ d ∈ (bandProduct y z).divisors.filter (fun d => d<D),
    |(∑ u ∈ U, if d ∣ 5*u-2 then a u else 0) - M/(d.totient:ℝ)|

private theorem exact_root (z k : ℕ) (hk : 0<k) :
    ⌈((z^k:ℕ):ℝ)^(1/(k:ℝ))⌉₊ = z := by
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg z),
    mul_one_div_cancel (by exact_mod_cast hk.ne' : (k:ℝ)≠0),Real.rpow_one,Nat.ceil_natCast]

private theorem product_eq (y z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) (ha : ∀ u,0≤a u) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (cofactorSieve y z U a M ha) = bandDensity y z := by
  change (∏ p ∈ (bandProduct y z).primeFactors, (1-GoldbachRoughFifth.progressionDensity p)) = _
  rw [bandProduct_primeFactors,bandDensity]

theorem cofactor_upper_two {ε : ℝ} (hε : 0<ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (y : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), (∀ u,0≤a u) → 0≤M →
      (∑ u ∈ U, if Nat.Coprime (bandProduct y z) (5*u-2) then a u else 0) ≤
        M*((Real.exp Real.eulerMascheroniConstant + ε)*bandDensity y z) + error y z (z^2) U a M := by
  obtain ⟨K,hK,hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀,hUpper⟩ := CentralUpperSieve.upper_at_two hK hε
  refine ⟨max 2 D₀,?_⟩
  intro z hz y U a M ha hM
  let S := cofactorSieve y z U a M ha
  have hz₂ : 2≤z := (le_max_left ..).trans hz
  have hzD : z≤z^2 := by nlinarith
  have hCut (p : ℕ) (hp : p∈S.prodPrimes.primeFactors) : p<z := by
    change p∈(bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hRoot : ⌈((z^2:ℕ):ℝ)^(1/2:ℝ)⌉₊ = z := exact_root z 2 (by decide)
  have hU := hUpper (z^2) (((le_max_right ..).trans hz).trans hzD) S (hLocal y z _ _ M _)
    (by simpa only [hRoot] using hz₂) (fun p hp => by simpa only [hRoot] using hCut p hp)
  change S.mainSum (upperRosserWeight S.prodPrimes (z^2)) ≤
    (Real.exp Real.eulerMascheroniConstant+ε)*suzukiVProduct S (⌈((z^2:ℕ):ℝ)^(1/2:ℝ)⌉₊:ℕ) at hU
  rw [hRoot,suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hCut p hp),
    product_eq] at hU
  have hCert : IsUpperRosserCertificate S.prodPrimes (z^2) := upperRosserWeight_certificate
    S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero (by omega) (fun p hp => (hCut p hp).trans_le hzD)
  have hF := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S:=S) (z^2) hCert
  have hRem : upperErrSum S (z^2) (upperRosserWeight S.prodPrimes (z^2)) ≤ error y z (z^2) U a M := by
    apply sum_le_sum
    intro d _
    rw [← cofactor_sieve_remainder y z U a M ha d]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one ..)
  rw [← cofactor_sieve_siftedSum y z U a M ha]
  exact hF.trans (add_le_add (mul_le_mul_of_nonneg_left hU hM) hRem)

theorem cofactor_lower_three {ε : ℝ} (hε : 0<ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (y : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), (∀ u,0≤a u) → 0≤M →
      M*((2*Real.exp Real.eulerMascheroniConstant*Real.log 2/3 - ε)*bandDensity y z) -
        error y z (z^3) U a M ≤
          ∑ u ∈ U, if Nat.Coprime (bandProduct y z) (5*u-2) then a u else 0 := by
  obtain ⟨K,hK,hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀,hLower⟩ := fixed_rosser_lower_at_depth hK (s:=3) (by norm_num) hε
  refine ⟨max 2 D₀,?_⟩
  intro z hz y U a M ha hM
  let S := cofactorSieve y z U a M ha
  have hz₂ : 2≤z := (le_max_left ..).trans hz
  have hzD : z≤z^3 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<z) (by decide : 1≤3)
  have hCut (p : ℕ) (hp : p∈S.prodPrimes.primeFactors) : p<z := by
    change p∈(bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hRoot : ⌈((z^3:ℕ):ℝ)^(1/3:ℝ)⌉₊ = z := exact_root z 3 (by decide)
  have hL := hLower (z^3) (((le_max_right ..).trans hz).trans hzD) S (hLocal y z _ _ M _) (by simpa only [hRoot] using hz₂)
  change (suzukiContinuousLowerFactor 3-ε)*suzukiVProduct S (⌈((z^3:ℕ):ℝ)^(1/3:ℝ)⌉₊:ℕ) ≤
    lowerRosserSetDensitySum S.nu (z^3) (suzukiSupportedBelow S (⌈((z^3:ℕ):ℝ)^(1/3:ℝ)⌉₊:ℕ)) at hL
  rw [hRoot,← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S (z^3) hCut,
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hCut p hp),
    product_eq,suzuki_lower_first_interval_expression (by norm_num) (by norm_num),
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract,
    show (3:ℝ)-1=2 by norm_num] at hL
  have hCert := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero
    (D:=z^3) (fun p hp => (hCut p hp).trans_le hzD)
  have hF := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) (z^3) _ hCert (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes (z^3))
  have hRem : lowerErrSum S (z^3) (lowerRosserWeight S.prodPrimes (z^3)) ≤ error y z (z^3) U a M := by
    apply sum_le_sum
    intro d _
    rw [← cofactor_sieve_remainder y z U a M ha d]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one ..)
  rw [← cofactor_sieve_siftedSum y z U a M ha]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hL hM) hRem).trans hF

#print axioms cofactor_upper_two
#print axioms cofactor_lower_three

end
end Chen39MarkedBandUpper
