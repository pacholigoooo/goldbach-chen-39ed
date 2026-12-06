import Chen39P2ForwardSieveMain
import Chen39PrimeQForwardMarked

/-! The same one-dimensional main-term bounds applied directly to q+6. -/

set_option autoImplicit false

namespace Chen39PrimeQForwardSieve

open Finset MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Chen39LinearSieveAudit Chen39CofactorP4Hybrid Chen39PrimeQForwardMarked
open Chen39RosserFourBound
open scoped Classical

noncomputable section

open private Chen39MarkedBandUpper.exact_root from Chen39MarkedBandUpper

def shiftedSieve (w z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) (ha : ∀ q, 0 ≤ a q) :
    BoundingSieve :=
  bandSieve w z (U.image (· + 6)) (fun t => a (t - 6)) M (fun t => ha (t - 6))

theorem shifted_sieve_multSum (w z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ)
    (M : ℝ) (ha : ∀ q, 0 ≤ a q) (d : ℕ) :
    (shiftedSieve w z U a M ha).multSum d = ∑ q ∈ U, if d ∣ q+6 then a q else 0 := by
  change (∑ t ∈ U.image (·+6), if d ∣ t then a (t-6) else 0) = _
  rw [sum_image (fun q _ r _ h => by omega)]
  simp only [Nat.add_sub_cancel]

theorem shifted_sieve_siftedSum (w z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ)
    (M : ℝ) (ha : ∀ q, 0 ≤ a q) :
    (shiftedSieve w z U a M ha).siftedSum =
      ∑ q ∈ U, if Nat.Coprime (bandProduct w z) (q+6) then a q else 0 := by
  change (∑ t ∈ U.image (·+6), if Nat.Coprime (bandProduct w z) t then a (t-6) else 0) = _
  rw [sum_image (fun q _ r _ h => by omega)]
  simp only [Nat.add_sub_cancel]

theorem shifted_sieve_remainder (w z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ)
    (M : ℝ) (ha : ∀ q, 0 ≤ a q) (d : ℕ) :
    (shiftedSieve w z U a M ha).rem d =
      (∑ q ∈ U, if d ∣ q+6 then a q else 0) - M / (d.totient : ℝ) := by
  rw [BoundingSieve.rem, shifted_sieve_multSum]
  change _ - ((d.totient : ℝ))⁻¹ * M = _
  rw [div_eq_mul_inv, mul_comm]

private theorem product_eq (w z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) (ha : ∀ q, 0 ≤ a q) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (shiftedSieve w z U a M ha) =
      bandDensity w z := by
  change (∏ p ∈ (bandProduct w z).primeFactors, (1 - GoldbachRoughFifth.progressionDensity p)) = _
  rw [bandProduct_primeFactors, bandDensity]

def survivors (w z : ℕ) (U : Finset ℕ) (small : ℕ → Prop) : Finset ℕ :=
  U.filter (fun q => small q ∧ Nat.Coprime (bandProduct w z) (q+6))

private theorem sifted_upper_le_survivors_add_gap (w z : ℕ) (U : Finset ℕ)
    (a upper : ℕ → ℝ) (small : ℕ → Prop) (ha : ∀ q ∈ U, 0 ≤ a q)
    (hu : ∀ q ∈ U, smallIndicator small q ≤ upper q) :
    (∑ q ∈ U, if Nat.Coprime (bandProduct w z) (q+6) then a q * upper q else 0) ≤
      (∑ q ∈ survivors w z U small, a q) + smallGap U a upper small := by
  rw [survivors, sum_filter, smallGap, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have h := mul_nonneg (ha q hq) (sub_nonneg.mpr (hu q hq))
  by_cases hC : Nat.Coprime (bandProduct w z) (q+6)
  · rw [ite_eq_left hC]
    by_cases hS : small q
    · rw [ite_eq_left ⟨hS, hC⟩, smallIndicator, ite_eq_left hS]
      apply le_of_eq
      ring
    · rw [ite_eq_right (fun h => hS h.1), smallIndicator, ite_eq_right hS, sub_zero, zero_add]
  · rw [ite_eq_right hC, ite_eq_right (fun h => hC h.2), zero_add]
    exact h


/-- The actual affine shifted sieve at every large-block depth used by
the marked rows, including depths strictly below two. -/
theorem shifted_upper_by_depth {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (s : ℝ), 3 / 2 ≤ s → s ≤ 4 →
      ∀ (y z : ℕ), 2 ≤ z → z ≤ D → z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      ∀ (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ), (∀ u, 0 ≤ a u) → 0 ≤ M →
      (∑ u ∈ U, if Nat.Coprime (bandProduct y z) (u + 6) then a u else 0) ≤
        M * ((suzukiContinuousUpperFactor s + ε) * bandDensity y z) + bandError y z D U a M := by
  obtain ⟨K, hK, hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀, hUpper⟩ := uniform_upper hK hε
  refine ⟨max 2 D₀, ?_⟩
  intro D hD s hs₁ hs₄ y z hz hzD hRoot U a M ha hM
  let S := shiftedSieve y z U a M ha
  have hCut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hU := hUpper D ((le_max_right ..).trans hD) S (hLocal y z _ _ M _)
    s hs₁ hs₄ (hRoot ▸ hz) (fun p hp => hRoot ▸ hCut p hp)
  change S.mainSum (upperRosserWeight S.prodPrimes D) ≤
    (suzukiContinuousUpperFactor s + ε) *
      suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) at hU
  rw [← hRoot, suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (fun p hp => by exact_mod_cast hCut p hp), product_eq] at hU
  have hCert : IsUpperRosserCertificate S.prodPrimes D := upperRosserWeight_certificate
    S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero ((le_max_left ..).trans hD)
    (fun p hp => (hCut p hp).trans_le hzD)
  have hF := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := S) D hCert
  have hRem : upperErrSum S D (upperRosserWeight S.prodPrimes D) ≤ bandError y z D U a M := by
    apply sum_le_sum
    intro d _
    rw [← shifted_sieve_remainder y z U a M ha d]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one ..)
  rw [← shifted_sieve_siftedSum y z U a M ha]
  exact hF.trans (add_le_add (mul_le_mul_of_nonneg_left hU hM) hRem)

/-- Baseline lower sieve at level z⁴, with the same normalization as
the uniform upper sieve. -/
theorem shifted_lower_four {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (y : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ),
      (∀ u, 0 ≤ a u) → 0 ≤ M →
      M * ((suzukiLowerSieveAmplitude * (1098 / 4000) - ε) * bandDensity y z) -
        bandError y z (z ^ 4) U a M ≤
      ∑ u ∈ U, if Nat.Coprime (bandProduct y z) (u + 6) then a u else 0 := by
  obtain ⟨K, hK, hLocal⟩ := band_sieve_dimension_one
  obtain ⟨D₀, hLower⟩ := fixed_rosser_lower_at_depth hK (s := 4) (by norm_num) hε
  refine ⟨max 2 D₀, ?_⟩
  intro z hz y U a M ha hM
  let S := shiftedSieve y z U a M ha
  have hz₂ : 2 ≤ z := (le_max_left ..).trans hz
  have hzD : z ≤ z ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 1 ≤ 4)
  have hCut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < z := by
    change p ∈ (bandProduct y z).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hRoot : ⌈((z ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌉₊ = z :=
    Chen39MarkedBandUpper.exact_root z 4 (by decide)
  have hL := hLower (z ^ 4) (((le_max_right ..).trans hz).trans hzD) S (hLocal y z _ _ M _)
    (by simpa only [hRoot] using hz₂)
  change (suzukiContinuousLowerFactor 4 - ε) *
    suzukiVProduct S (⌈((z ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌉₊ : ℕ) ≤
      lowerRosserSetDensitySum S.nu (z ^ 4)
        (suzukiSupportedBelow S (⌈((z ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ)⌉₊)) at hL
  rw [hRoot, ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S (z ^ 4) hCut,
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hCut p hp),
    product_eq] at hL
  have hCoef : (suzukiLowerSieveAmplitude * (1098 / 4000) - ε) * bandDensity y z ≤
      S.mainSum (lowerRosserWeight S.prodPrimes (z ^ 4)) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right source_lower_at_four ε)
      (Chen39CofactorP3Mertens.bandDensity_pos y z).le).trans hL
  have hCert := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero
    (D := z ^ 4) (fun p hp => (hCut p hp).trans_le hzD)
  have hF := mainSum_sub_lowerErrSum_le_siftedSum (S := S) (z ^ 4) _ hCert
    (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes (z ^ 4))
  have hRem : lowerErrSum S (z ^ 4) (lowerRosserWeight S.prodPrimes (z ^ 4)) ≤
      bandError y z (z ^ 4) U a M := by
    apply sum_le_sum
    intro d _
    rw [← shifted_sieve_remainder y z U a M ha d]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one ..)
  rw [← shifted_sieve_siftedSum y z U a M ha]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hCoef hM) hRem).trans hF

/-- A nonnegative small-prime upper weight suffices for the baseline lower
bound. The excess is charged on the full forward window. -/
theorem shifted_hybrid_lower_four {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀ : ℕ, ∀ z ≥ z₀, ∀ (y : ℕ) (U : Finset ℕ) (a upper : ℕ → ℝ)
      (small : ℕ → Prop) (M : ℝ), (∀ u, 0 ≤ a u) →
      (∀ u, smallIndicator small u ≤ upper u) → 0 ≤ M →
      M * ((suzukiLowerSieveAmplitude * (1098 / 4000) - ε) * bandDensity y z) -
        bandError y z (z ^ 4) U (fun u => a u * upper u) M - smallGap U a upper small ≤
      ∑ u ∈ survivors y z U small, a u := by
  obtain ⟨z₀, hLower⟩ := shifted_lower_four hε
  refine ⟨z₀, ?_⟩
  intro z hz y U a upper small M ha hUpper hM
  have hWeight (u : ℕ) : 0 ≤ a u * upper u := by
    refine mul_nonneg (ha u) ((show 0 ≤ smallIndicator small u from ?_).trans (hUpper u))
    unfold smallIndicator
    split_ifs <;> norm_num
  have hLo := hLower z hz y U (fun u => a u * upper u) M hWeight hM
  have hGap := sifted_upper_le_survivors_add_gap y z U a upper small
    (fun u _ => ha u) (fun u _ => hUpper u)
  linarith only [hLo, hGap]


end

end Chen39PrimeQForwardSieve

#print axioms Chen39PrimeQForwardSieve.shifted_hybrid_lower_four
#print axioms Chen39PrimeQForwardSieve.shifted_upper_by_depth
