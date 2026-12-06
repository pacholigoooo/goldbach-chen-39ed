import Chen39LinearSieveAuditNear
import Chen39CofactorDensityScale

/-! A two-block Rosser lower bound and extraction of a fourth-almost-prime
shift on the same genuine prime cofactor. -/

namespace Chen39CofactorP4Hybrid

open Finset Filter Chen39LinearSieveAudit GoldbachRoughFifth
open scoped Classical Topology

noncomputable section

def smallIndicator (small : ℕ → Prop) (u : ℕ) : ℝ :=
  if small u then 1 else 0

def bandDensity (y z : ℕ) : ℝ :=
  ∏ p ∈ bandPrimes y z, (1 - progressionDensity p)

def bandRemainder (y base : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ d ∈ (bandProduct y (base ^ 5)).divisors.filter (fun d => d < base ^ 11),
    |(∑ u ∈ U, if d ∣ 5 * u - 2 then a u else 0) - M / (d.totient : ℝ)|

def smallGap (U : Finset ℕ) (a upper : ℕ → ℝ) (small : ℕ → Prop) : ℝ :=
  ∑ u ∈ U, a u * (upper u - smallIndicator small u)

def survivors (y z : ℕ) (U : Finset ℕ) (small : ℕ → Prop) : Finset ℕ :=
  U.filter (fun u => small u ∧ Nat.Coprime (bandProduct y z) (5 * u - 2))

def primeP4Cofactors (z : ℕ) (U : Finset ℕ) (small : ℕ → Prop) : Finset ℕ :=
  U.filter fun u => u.Prime ∧ small u ∧ (5 * u - 2).primeFactorsList.length ≤ 4 ∧
    ∀ p ∈ (5 * u - 2).primeFactorsList, z ≤ p

theorem bandDensity_eq {y z : ℕ} (hy : 2 ≤ y) :
    bandDensity y z = Chen39CofactorDensityScale.linearTail y (z - 1) := by
  have hPrimes : bandPrimes y z = (z - 1).primesLE \ y.primesLE := by
    ext p
    constructor
    · intro hp
      obtain ⟨hPrime, hL, hU⟩ := mem_bandPrimes.mp hp
      exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hPrime⟩,
        fun h => ((le_max_right 2 y).trans_lt hL).not_ge (Nat.mem_primesLE.mp h).1⟩
    · intro hp
      obtain ⟨hZ, hY⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hU, hPrime⟩ := Nat.mem_primesLE.mp hZ
      have hL : y < p := lt_of_not_ge (fun h => hY (Nat.mem_primesLE.mpr ⟨h, hPrime⟩))
      have hPos := hPrime.pos
      exact mem_bandPrimes.mpr ⟨hPrime, by rwa [max_eq_right hy], by omega⟩
  rw [bandDensity, Chen39CofactorDensityScale.linearTail, hPrimes]
  apply prod_congr rfl
  intro p hp
  rw [progressionDensity_prime (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)]

private theorem cofactor_product_eq (y z : ℕ) (U : Finset ℕ) (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ u, 0 ≤ a u) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (cofactorSieve y z U a M ha) =
      bandDensity y z := by
  change (∏ p ∈ (bandProduct y z).primeFactors, (1 - progressionDensity p)) = _
  rw [bandProduct_primeFactors, bandDensity]

/-- The nonnegative upper weight may be sifted first. Its full weighted
excess pays for replacing it by the exact low-prime condition. -/
theorem sifted_upper_le_survivors_add_gap (y z : ℕ) (U : Finset ℕ)
    (a upper : ℕ → ℝ) (small : ℕ → Prop)
    (ha : ∀ u ∈ U, 0 ≤ a u) (hUpper : ∀ u ∈ U, smallIndicator small u ≤ upper u) :
    (∑ u ∈ U, if Nat.Coprime (bandProduct y z) (5 * u - 2) then a u * upper u else 0) ≤
      (∑ u ∈ survivors y z U small, a u) + smallGap U a upper small := by
  rw [survivors, smallGap, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  by_cases hBand : Nat.Coprime (bandProduct y z) (5 * u - 2)
  · rw [ite_eq_left hBand]
    by_cases hSmall : small u
    · rw [ite_eq_left ⟨hSmall, hBand⟩, smallIndicator, ite_eq_left hSmall]
      apply le_of_eq
      ring
    · rw [ite_eq_right (fun h => hSmall h.1), smallIndicator, ite_eq_right hSmall, sub_zero, zero_add]
  · have hGap := mul_nonneg (ha u hu) (sub_nonneg.mpr (hUpper u hu))
    rw [ite_eq_right hBand, ite_eq_right (fun h => hBand h.2), zero_add]
    exact hGap

/-- A finite hybrid lower bound in terms of the actual progression
remainders of the upper-weighted prime sequence. -/
theorem cofactor_hybrid_lower_at_eleven_fifths :
    ∃ c : ℝ, 0 < c ∧ ∃ base₀ : ℕ, ∀ base ≥ base₀, ∀ (y : ℕ) (U : Finset ℕ)
      (a upper : ℕ → ℝ) (small : ℕ → Prop) (M : ℝ),
      (∀ u, 0 ≤ a u) → (∀ u, smallIndicator small u ≤ upper u) → 0 ≤ M →
      c * M * bandDensity y (base ^ 5) -
          bandRemainder y base U (fun u => a u * upper u) M - smallGap U a upper small ≤
        ∑ u ∈ survivors y (base ^ 5) U small, a u := by
  obtain ⟨c, hc, base₀, hLinear⟩ := cofactor_band_lower_at_eleven_fifths
  refine ⟨c, hc, base₀, ?_⟩
  intro base hBase y U a upper small M ha hUpper hM
  have hNonneg (u : ℕ) : 0 ≤ a u * upper u := by
    apply mul_nonneg (ha u)
    apply le_trans _ (hUpper u)
    unfold smallIndicator
    split_ifs <;> norm_num
  have hLower := hLinear base hBase y U (fun u => a u * upper u) M hNonneg hM
  dsimp only at hLower
  rw [cofactor_product_eq] at hLower
  simp_rw [cofactor_sieve_remainder] at hLower
  change c * M * bandDensity y (base ^ 5) - bandRemainder y base U (fun u => a u * upper u) M ≤
    ∑ u ∈ U, if Nat.Coprime (bandProduct y (base ^ 5)) (5 * u - 2) then a u * upper u else 0 at hLower
  have hTransfer := sifted_upper_le_survivors_add_gap y (base ^ 5) U a upper small
    (fun u _ => ha u) (fun u _ => hUpper u)
  linarith only [hLower, hTransfer]

/-- Primes equal to the strict upper cutoff are allowed and meet the same
factor-size lower bound. -/
theorem rough_of_small_and_band {t y z : ℕ} (hy : 2 ≤ y)
    (hSmall : ∀ p ∈ y.primesLE, ¬ p ∣ t)
    (hBand : Nat.Coprime (bandProduct y z) t) :
    ∀ p ∈ t.primeFactorsList, z ≤ p := by
  intro p hp
  have hPrime := Nat.prime_of_mem_primeFactorsList hp
  have hDiv := Nat.dvd_of_mem_primeFactorsList hp
  have hLarge : y < p := lt_of_not_ge (fun h => hSmall p (Nat.mem_primesLE.mpr ⟨h, hPrime⟩) hDiv)
  by_contra! hSmallCut
  have hMem : p ∈ bandPrimes y z :=
    mem_bandPrimes.mpr ⟨hPrime, by simpa only [max_eq_right hy] using hLarge, hSmallCut⟩
  have hP : p ∣ bandProduct y z := Finset.dvd_prod_of_mem id hMem
  exact hPrime.ne_one (Nat.eq_one_of_dvd_coprimes hBand hP hDiv)

theorem cofactor_p4_of_small_and_band {X y z u : ℕ} (hy : 2 ≤ y) (hzX : X < z ^ 5)
    (ht : 0 < 5 * u - 2) (htX : 5 * u - 2 ≤ X)
    (hSmall : ∀ p ∈ y.primesLE, ¬ p ∣ 5 * u - 2)
    (hBand : Nat.Coprime (bandProduct y z) (5 * u - 2)) :
    (5 * u - 2).primeFactorsList.length ≤ 4 ∧
      ∀ p ∈ (5 * u - 2).primeFactorsList, z ≤ p := by
  have hRough := rough_of_small_and_band hy hSmall hBand
  exact ⟨omega_le_four_of_rough ht htX (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hzX)
    hzX hRough, hRough⟩

theorem survivors_weight_le_p4_card {X y z : ℕ} (U : Finset ℕ) (small : ℕ → Prop)
    (a : ℕ → ℝ) {cap : ℝ} (hy : 2 ≤ y) (hzX : X < z ^ 5) (hCap : 0 ≤ cap)
    (ha : ∀ u ∈ U, a u ≤ cap)
    (hTrue : ∀ u ∈ U, a u ≠ 0 → u.Prime)
    (hPhys : ∀ u ∈ U, 0 < 5 * u - 2 ∧ 5 * u - 2 ≤ X)
    (hSmall : ∀ u ∈ U, small u → ∀ p ∈ y.primesLE, ¬ p ∣ 5 * u - 2) :
    (∑ u ∈ survivors y z U small, a u) ≤ cap * ((primeP4Cofactors z U small).card : ℝ) := by
  calc
    _ ≤ ∑ _u ∈ primeP4Cofactors z U small, cap := by
      rw [survivors, primeP4Cofactors, sum_filter, sum_filter]
      apply sum_le_sum
      intro u hu
      by_cases hGood : small u ∧ Nat.Coprime (bandProduct y z) (5 * u - 2)
      · rw [ite_eq_left hGood]
        by_cases hNonzero : a u = 0
        · rw [hNonzero]
          split_ifs <;> first | exact hCap | exact le_rfl
        · obtain ⟨ht, htX⟩ := hPhys u hu
          obtain ⟨hP4, hRough⟩ := cofactor_p4_of_small_and_band hy hzX ht htX
            (hSmall u hu hGood.1) hGood.2
          rw [ite_eq_left ⟨hTrue u hu hNonzero, hGood.1, hP4, hRough⟩]
          exact ha u hu
      · rw [ite_eq_right hGood]
        split_ifs <;> first | exact hCap | exact le_rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- A positive margin gives genuine prime cofactors whose same shifted
value has at most four prime factors, counted with multiplicity. -/
theorem cofactor_p4_lower_at_eleven_fifths :
    ∃ c : ℝ, 0 < c ∧ ∃ base₀ : ℕ, ∀ base ≥ base₀, ∀ (X y : ℕ) (U : Finset ℕ)
      (a upper : ℕ → ℝ) (small : ℕ → Prop) (M cap : ℝ),
      2 ≤ y → X < (base ^ 5) ^ 5 → 0 ≤ M → 0 ≤ cap →
      (∀ u, 0 ≤ a u) → (∀ u, smallIndicator small u ≤ upper u) →
      (∀ u ∈ U, a u ≤ cap) → (∀ u ∈ U, a u ≠ 0 → u.Prime) →
      (∀ u ∈ U, 0 < 5 * u - 2 ∧ 5 * u - 2 ≤ X) →
      (∀ u ∈ U, small u → ∀ p ∈ y.primesLE, ¬ p ∣ 5 * u - 2) →
      c * M * bandDensity y (base ^ 5) -
          bandRemainder y base U (fun u => a u * upper u) M - smallGap U a upper small ≤
        cap * ((primeP4Cofactors (base ^ 5) U small).card : ℝ) := by
  obtain ⟨c, hc, base₀, h⟩ := cofactor_hybrid_lower_at_eleven_fifths
  refine ⟨c, hc, base₀, ?_⟩
  intro base hBase X y U a upper small M cap hy hzX hM hCap ha hUpper hBound hTrue hPhys hSmall
  exact (h base hBase y U a upper small M ha hUpper hM).trans
    (survivors_weight_le_p4_card U small a hy hzX hCap hBound hTrue hPhys hSmall)

def hybridBase (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (89 / 2200 : ℝ)⌋₊

def lowExponent (K : ℕ) : ℝ := 1 / (400 * (8 * ((K : ℝ) + 2)))

def lowCut (X K : ℕ) : ℕ := ⌊(X : ℝ) ^ lowExponent K⌋₊

theorem lowExponent_pos (K : ℕ) : 0 < lowExponent K := by
  unfold lowExponent
  positivity

theorem lowExponent_budget (K : ℕ) : (↑(8 * (K + 2) : ℕ) : ℝ) * lowExponent K = 1 / 400 := by
  unfold lowExponent
  push_cast
  have hPos : (0 : ℝ) < 8 * ((K : ℝ) + 2) := by positivity
  field_simp [hPos.ne']

theorem hybridBase_tendsto : Tendsto hybridBase atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have h := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 89 / 2200)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (k : ℝ)
  filter_upwards [h] with X hX
  exact Nat.le_floor hX

/-- The fixed factor 210, the whole low block, and the band level fit
within a single 9/20 budget for every fixed low rank. -/
theorem eventually_hybrid_radii (K : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      let base := hybridBase X
      let y := lowCut X K
      2 ≤ base ∧ 7 ≤ y ∧ y < base ^ 5 ∧ X < (base ^ 5) ^ 5 ∧
        ((base ^ 11 : ℕ) : ℝ) ≤ (X : ℝ) ^ (89 / 200 : ℝ) ∧
        210 * y ^ (8 * (K + 2)) * base ^ 11 ≤ ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊ := by
  let cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLow := ((tendsto_rpow_atTop (lowExponent_pos K)).comp cast).eventually_ge_atTop (7 : ℝ)
  have hBaseGap := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 19800)).comp cast).eventually_ge_atTop 2
  have hExtra := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).comp cast).eventually_ge_atTop 210
  filter_upwards [hybridBase_tendsto.eventually (eventually_ge_atTop 2), hLow, hBaseGap, hExtra,
    eventually_ge_atTop (2 : ℕ)] with X hBase hLow hBaseGap hExtra hX base y
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx₀ : (0 : ℝ) < X := zero_lt_one.trans hx
  have hFloorY : (y : ℝ) ≤ (X : ℝ) ^ lowExponent K := Nat.floor_le (by positivity)
  have hy : 7 ≤ y := Nat.le_floor hLow
  have hBaseLower : (X : ℝ) ^ (4 / 99 : ℝ) ≤ (base : ℝ) := by
    have hB : 2 * (X : ℝ) ^ (4 / 99 : ℝ) ≤ (X : ℝ) ^ (89 / 2200 : ℝ) := calc
      _ ≤ (X : ℝ) ^ (1 / 19800 : ℝ) * (X : ℝ) ^ (4 / 99 : ℝ) :=
        mul_le_mul_of_nonneg_right hBaseGap (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
    have hOne := (Real.one_lt_rpow hx (by norm_num : (0 : ℝ) < 4 / 99)).le
    have hFloor := Nat.lt_floor_add_one ((X : ℝ) ^ (89 / 2200 : ℝ))
    change (X : ℝ) ^ (89 / 2200 : ℝ) < (base : ℝ) + 1 at hFloor
    linarith only [hB, hOne, hFloor]
  have hκ : lowExponent K < 4 / 99 := by
    unfold lowExponent
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  have hyBase : y < base := Nat.cast_lt.mp (hFloorY.trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hκ).trans_le hBaseLower))
  have hBasePow : base ≤ base ^ 5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < base) (by decide : 1 ≤ 5)
  have hRadius : X < (base ^ 5) ^ 5 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [← pow_mul, Nat.cast_pow]
    calc
      (X : ℝ) < (X : ℝ) ^ (100 / 99 : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (1 : ℝ) < 100 / 99)
      _ = ((X : ℝ) ^ (4 / 99 : ℝ)) ^ 25 := by rw [← Real.rpow_mul_natCast hx₀.le]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hBaseLower _
  have hBaseUpper : (base : ℝ) ≤ (X : ℝ) ^ (89 / 2200 : ℝ) := Nat.floor_le (by positivity)
  have hD : ((base ^ 11 : ℕ) : ℝ) ≤ (X : ℝ) ^ (89 / 200 : ℝ) := calc
    _ = (base : ℝ) ^ 11 := Nat.cast_pow _ _
    _ ≤ ((X : ℝ) ^ (89 / 2200 : ℝ)) ^ 11 := pow_le_pow_left₀ (Nat.cast_nonneg base) hBaseUpper _
    _ = _ := by rw [← Real.rpow_mul_natCast hx₀.le]; norm_num
  have hE : ((y ^ (8 * (K + 2)) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 400 : ℝ) := calc
    _ = (y : ℝ) ^ (8 * (K + 2)) := Nat.cast_pow _ _
    _ ≤ ((X : ℝ) ^ lowExponent K) ^ (8 * (K + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg y) hFloorY _
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx₀.le, mul_comm (lowExponent K), lowExponent_budget K]
  refine ⟨hBase, hy, hyBase.trans_le hBasePow, hRadius, hD, ?_⟩
  apply Nat.le_floor
  push_cast
  simp only [Nat.cast_pow] at hE hD
  calc
    _ ≤ 210 * (X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (89 / 200 : ℝ) := by gcongr
    _ ≤ (X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (89 / 200 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hExtra (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]; norm_num

#print axioms bandDensity_eq
#print axioms cofactor_hybrid_lower_at_eleven_fifths
#print axioms cofactor_p4_of_small_and_band
#print axioms cofactor_p4_lower_at_eleven_fifths
#print axioms eventually_hybrid_radii

end

end Chen39CofactorP4Hybrid
