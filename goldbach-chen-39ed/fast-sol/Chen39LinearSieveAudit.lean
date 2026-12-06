import Conjectures.Goldbach.RoughFifthMass

/-!
The dimension-one Rosser sieve on a prime band for the cofactor argument
\(t=5u-2\). The nonnegative weights are arbitrary, so this interface can
retain a finite lower-prime presieve without changing the larger-prime density.
-/

namespace Chen39LinearSieveAudit

open Finset
open GoldbachRoughFifth
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple
open scoped Classical

/-- The active prime band has a strict upper endpoint and excludes 2. -/
def bandPrimes (y z : ℕ) : Finset ℕ :=
  z.primesLE.filter (fun p => max 2 y < p ∧ p < z)

def bandProduct (y z : ℕ) : ℕ := ∏ p ∈ bandPrimes y z, p

theorem mem_bandPrimes {y z p : ℕ} :
    p ∈ bandPrimes y z ↔ p.Prime ∧ max 2 y < p ∧ p < z := by
  rw [bandPrimes, mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.2.le, h.1⟩, h.2⟩⟩

theorem bandProduct_primeFactors (y z : ℕ) :
    (bandProduct y z).primeFactors = bandPrimes y z :=
  Nat.primeFactors_prod fun _ hp => (mem_bandPrimes.mp hp).1

theorem bandProduct_squarefree (y z : ℕ) : Squarefree (bandProduct y z) := by
  unfold bandProduct
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_bandPrimes.mp hp).1 (mem_bandPrimes.mp hq).1).mpr hpq)
  · exact fun _ hp => (mem_bandPrimes.mp hp).1.squarefree

noncomputable def bandSieve (y z : ℕ) (support : Finset ℕ) (weights : ℕ → ℝ)
    (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n) : BoundingSieve where
  support := support
  prodPrimes := bandProduct y z
  prodPrimes_squarefree := bandProduct_squarefree y z
  weights := weights
  weights_nonneg := hWeights
  totalMass := M
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hpd := by
    have hBand : p ∈ bandPrimes y z := by
      rw [← bandProduct_primeFactors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, (bandProduct_squarefree y z).ne_zero⟩
    have hTwo : (2 : ℝ) < p := by
      exact_mod_cast ((le_max_left 2 y).trans_lt (mem_bandPrimes.mp hBand).2.1)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

theorem band_sieve_dimension_one :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (y z : ℕ) (A : Finset ℕ) (weights : ℕ → ℝ)
      (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n),
      HasDimensionOneLocalProductBound (bandSieve y z A weights M hWeights) K := by
  obtain ⟨J, _, hProduct⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left _ _, ?_⟩
  intro y z A weights M hWeights a b ha hab
  let P := (bandPrimes y z).filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  have hPrime (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(mem_bandPrimes.mp (mem_filter.mp hp).1).1,
      (le_max_left 2 y).trans_lt (mem_bandPrimes.mp (mem_filter.mp hp).1).2.1⟩
  have haLog := Real.log_pos (show (1 : ℝ) < a by linarith)
  have hbLog := Real.log_nonneg (show (1 : ℝ) ≤ b by linarith)
  change (∏ p ∈ (bandProduct y z).primeFactors.filter _, (1 - progressionDensity p)⁻¹) ≤ _
  rw [bandProduct_primeFactors]
  change (∏ p ∈ P, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (hPrime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hProduct P hPrime a b ha hab (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

noncomputable def cofactorSieve (y z : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ)
    (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n) : BoundingSieve :=
  bandSieve y z (U.image (fun u => 5 * u - 2)) (fun t => weights ((t + 2) / 5))
    M (fun t => hWeights ((t + 2) / 5))

theorem cofactor_sieve_multSum (y z : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ)
    (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n) (d : ℕ) :
    (cofactorSieve y z U weights M hWeights).multSum d =
      ∑ u ∈ U, if d ∣ (5 * u - 2) then weights u else 0 := by
  change (∑ t ∈ U.image (fun u => 5 * u - 2), if d ∣ t then weights ((t + 2) / 5) else 0) = _
  rw [sum_image (fun u _ v _ huv => by omega)]
  apply sum_congr rfl
  intro u _
  rw [show (5 * u - 2 + 2) / 5 = u by omega]

theorem cofactor_sieve_siftedSum (y z : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ)
    (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n) :
    (cofactorSieve y z U weights M hWeights).siftedSum =
      ∑ u ∈ U, if Nat.Coprime (bandProduct y z) (5 * u - 2) then weights u else 0 := by
  change (∑ t ∈ U.image (fun u => 5 * u - 2),
    if Nat.Coprime (bandProduct y z) t then weights ((t + 2) / 5) else 0) = _
  rw [sum_image (fun u _ v _ huv => by omega)]
  apply sum_congr rfl
  intro u _
  rw [show (5 * u - 2 + 2) / 5 = u by omega]

theorem cofactor_sieve_remainder (y z : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ)
    (M : ℝ) (hWeights : ∀ n, 0 ≤ weights n) (d : ℕ) :
    (cofactorSieve y z U weights M hWeights).rem d =
      (∑ u ∈ U, if d ∣ (5 * u - 2) then weights u else 0) - M / (d.totient : ℝ) := by
  rw [BoundingSieve.rem, cofactor_sieve_multSum]
  change _ - ((d.totient : ℝ))⁻¹ * M = _
  rw [div_eq_mul_inv, mul_comm]

/-- The exact integer radii at sieve depth \(11/5\). -/
theorem eleventh_fifth_rounding (base : ℕ) :
    ⌈((base ^ 11 : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ = base ^ 5 := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg base),
    show ((11 : ℕ) : ℝ) * (1 / (11 / 5 : ℝ)) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← Nat.cast_pow, Nat.ceil_natCast]

theorem band_rosser_weight_properties (base y : ℕ) (hBase : 2 ≤ base) :
    let z := base ^ 5
    let D := base ^ 11
    let P := bandProduct y z
    IsLowerRosserCertificate P D ∧ HasLowerLevelSupport P D (lowerRosserWeight P D) ∧
      ∀ d : ℕ, |lowerRosserWeight P D d| ≤ 1 := by
  intro z D P
  have hDepth : z ≤ D := Nat.pow_le_pow_right (by omega : 0 < base) (by decide : 5 ≤ 11)
  have hP : Squarefree P := bandProduct_squarefree y z
  have hPrimeLevel (p : ℕ) (hp : p ∈ P.primeFactors) : p < D := by
    dsimp only [P] at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2.trans_le hDepth
  exact ⟨lowerRosserWeight_certificate hP hP.ne_zero hPrimeLevel,
    lowerRosserWeight_hasLowerLevelSupport _ _, abs_lowerRosserWeight_le_one _ _⟩

/-- An unconditional lower weight at level \(base^{11}\) for the strict
large-prime band below \(base^5\). The remainder is the actual remainder
of the supplied weight and total mass. -/
theorem band_sieve_lower_at_eleven_fifths :
    ∃ c : ℝ, 0 < c ∧ ∃ base₀ : ℕ, ∀ base ≥ base₀,
      ∀ (y : ℕ) (A : Finset ℕ) (weights : ℕ → ℝ) (M : ℝ)
        (hWeights : ∀ n, 0 ≤ weights n), 0 ≤ M →
      let S := bandSieve y (base ^ 5) A weights M hWeights
      let D := base ^ 11
      c * M * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S -
        (∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d|) ≤ S.siftedSum := by
  obtain ⟨K, hK, hLocal⟩ := band_sieve_dimension_one
  obtain ⟨c, hc, D₀, hMain⟩ := RoughFifthSieve.fixedLowerDensity hK
  refine ⟨c, hc, max 2 D₀, ?_⟩
  intro base hBase y A weights M hWeights hM S D
  have hBase₂ : 2 ≤ base := (le_max_left _ _).trans hBase
  have hBasePow (k : ℕ) (hk : 1 ≤ k) : base ≤ base ^ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < base) hk
  have hLarge : D₀ ≤ D :=
    ((le_max_right _ _).trans hBase).trans (hBasePow 11 (by decide))
  have hz : 2 ≤ base ^ 5 := hBase₂.trans (hBasePow 5 (by decide))
  have hCut (p : ℕ) (hp : p ∈ S.prodPrimes.primeFactors) : p < base ^ 5 := by
    change p ∈ (bandProduct y (base ^ 5)).primeFactors at hp
    rw [bandProduct_primeFactors] at hp
    exact (mem_bandPrimes.mp hp).2.2
  have hLower := hMain D hLarge S (hLocal y (base ^ 5) A weights M hWeights)
    (by dsimp only [D]; rw [eleventh_fifth_rounding]; exact hz)
  dsimp only at hLower
  change c * suzukiVProduct S (⌈((base ^ 11 : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ : ℕ) ≤
    lowerRosserSetDensitySum S.nu D
      (suzukiSupportedBelow S (⌈((base ^ 11 : ℕ) : ℝ) ^ (1 / (11 / 5 : ℝ))⌉₊ : ℕ))
    at hLower
  rw [eleventh_fifth_rounding,
    ← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S D hCut,
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hCut p hp)]
    at hLower
  obtain ⟨hCert, hSupp, hCoeff⟩ := band_rosser_weight_properties base y hBase₂
  have hFinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D _ hCert hSupp
  have hError : lowerErrSum S D (lowerRosserWeight S.prodPrimes D) ≤
     ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d < D), |S.rem d| := by
    exact sum_le_sum (fun d _ => mul_le_of_le_one_left (abs_nonneg _) (hCoeff d))
  refine le_trans (sub_le_sub ?_ hError) hFinite
  change c * M * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S ≤
    M * S.mainSum (lowerRosserWeight S.prodPrimes D)
  simpa only [mul_assoc, mul_comm c M] using mul_le_mul_of_nonneg_left hLower hM

/-- The cofactor form of the finite Rosser lower bound. It can be used with
the genuine prime weight multiplied by any nonnegative small-prime weight. -/
theorem cofactor_band_lower_at_eleven_fifths :
    ∃ c : ℝ, 0 < c ∧ ∃ base₀ : ℕ, ∀ base ≥ base₀,
      ∀ (y : ℕ) (U : Finset ℕ) (weights : ℕ → ℝ) (M : ℝ)
        (hWeights : ∀ n, 0 ≤ weights n), 0 ≤ M →
      let z := base ^ 5
      let P := bandProduct y z
      let D := base ^ 11
      let S := cofactorSieve y z U weights M hWeights
      c * M * AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S -
        (∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d|) ≤
        ∑ u ∈ U, if Nat.Coprime P (5 * u - 2) then weights u else 0 := by
  obtain ⟨c, hc, base₀, hMain⟩ := band_sieve_lower_at_eleven_fifths
  refine ⟨c, hc, base₀, ?_⟩
  intro base hBase y U weights M hWeights hM z P D S
  rw [← cofactor_sieve_siftedSum y z U weights M hWeights]
  exact hMain base hBase y (U.image (fun u => 5 * u - 2))
    (fun t => weights ((t + 2) / 5)) M (fun t => hWeights ((t + 2) / 5)) hM

#print axioms RoughFifthSieve.fixedLowerDensity
#print axioms band_sieve_dimension_one
#print axioms cofactor_sieve_remainder
#print axioms band_rosser_weight_properties
#print axioms cofactor_band_lower_at_eleven_fifths

end Chen39LinearSieveAudit
