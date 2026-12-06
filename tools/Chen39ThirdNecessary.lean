import Chen39ThirdChenUpper
import Chen39ThirdTwinUpper
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

namespace Chen39Third

open Finset Filter Sol39ChenObstruction
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open scoped Classical Topology

/-- The public uniform Euler-product bound gives the reciprocal-prime
bound after taking logarithms. -/
theorem reciprocal_prime_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ,
      (∑ r ∈ N.primesLE, 1 / (r : ℝ)) ≤
        Real.log (K * (1 + Real.log ((N : ℝ) + 1))) := by
  obtain ⟨K, hK, hUpper⟩ := ChenSquareSample.RoughModel.prime_product_band
  refine ⟨K, hK, ?_⟩
  intro N
  have hP (r : ℕ) (hr : r ∈ N.primesLE) : 1 < (r : ℝ) :=
    Nat.cast_lt.mpr (Nat.prime_of_mem_primesLE hr).one_lt
  have hPos (r : ℕ) (hr : r ∈ N.primesLE) : 0 < 1 + 1 / ((r : ℝ) - 1) :=
    add_pos zero_lt_one (div_pos one_pos (sub_pos.mpr (hP r hr)))
  have hLoc (r : ℕ) (hr : r ∈ N.primesLE) :
      1 / (r : ℝ) ≤ Real.log (1 + 1 / ((r : ℝ) - 1)) := by
    have hr₁ := hP r hr
    have hr₀ : 0 < (r : ℝ) := zero_lt_one.trans hr₁
    have hDiff := sub_pos.mpr hr₁
    have hg : 0 < 1 - 1 / (r : ℝ) := sub_pos.mpr ((div_lt_one hr₀).mpr hr₁)
    have he : 1 + 1 / ((r : ℝ) - 1) = (1 - 1 / (r : ℝ))⁻¹ := by
      field_simp [hr₀.ne', hDiff.ne', hg.ne']
      ring
    rw [he, Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos hg]
  have hN : ChenSquareSample.WindowModel.primeProduct N.primesLE ≤
      K * (1 + Real.log ((N : ℝ) + 1)) := by
    simpa using hUpper N 0 (Nat.zero_le N)
  have hLog := Real.log_le_log (Finset.prod_pos hPos) hN
  change Real.log (∏ r ∈ N.primesLE, (1 + 1 / ((r : ℝ) - 1))) ≤ _ at hLog
  rw [Real.log_prod (fun r hr => (hPos r hr).ne')] at hLog
  exact (sum_le_sum hLoc).trans hLog

private theorem twin_card_le_tail (N L : ℕ) :
    (TwinPrimesLE N).card ≤ L + (UpperTwinTail L (N + 2)).card := by
  let f := fun p : ℕ => p + 2
  have h := card_le_card_of_injOn (s := TwinPrimesLE N)
    (t := Icc 1 L ∪ UpperTwinTail L (N + 2)) f ?_ ?_
  · exact h.trans ((card_union_le _ _).trans (by rw [Nat.card_Icc]; simp))
  · intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hpN, hPrime⟩ := Nat.mem_primesLE.mp hp
    by_cases hSmall : p + 2 ≤ L
    · exact mem_union_left _ (mem_Icc.mpr ⟨by dsimp [f]; omega, hSmall⟩)
    · apply mem_union_right _
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
        hp', by dsimp [f]; simpa using hPrime⟩
  · intro p _ q _ he
    dsimp [f] at he
    omega

private theorem smaller_factors_reciprocal {X : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hRecip : ∀ N : ℕ, (∑ r ∈ N.primesLE, 1 / (r : ℝ)) ≤
      Real.log (K * (1 + Real.log ((N : ℝ) + 1))))
    (hX : 3 ≤ X) (hLog : 1 ≤ Real.log (X : ℝ)) :
    (∑ r ∈ SmallerFactorPrimes (2 * X), 1 / (r : ℝ)) ≤
      (Real.log K + Real.log 3 + 1) * (1 + Real.log (Real.log (X : ℝ))) := by
  have hSub : SmallerFactorPrimes (2 * X) ⊆ (2 * X + 2).primesLE := by
    intro r hr
    obtain ⟨hrRoot, hrP⟩ := Nat.mem_primesLE.mp (mem_filter.mp hr).1
    exact Nat.mem_primesLE.mpr ⟨hrRoot.trans (Nat.sqrt_le_self _), hrP⟩
  have hSum := sum_le_sum_of_subset_of_nonneg hSub (fun r _ _ =>
    one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) r))
  have hG : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog
  have hLogN : Real.log (((2 * X + 2 : ℕ) : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
    calc
      _ ≤ Real.log ((X : ℝ) ^ 2) := by
        apply Real.log_le_log (by positivity)
        have hXR : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        have hp : 0 ≤ ((X : ℝ) - 3) * ((X : ℝ) + 1) :=
          mul_nonneg (sub_nonneg.mpr hXR) (by positivity)
        push_cast
        nlinarith only [hp, hXR]
      _ = _ := by rw [Real.log_pow]; norm_num
  have hPos : 0 < 1 + Real.log (((2 * X + 2 : ℕ) : ℝ) + 1) :=
    add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by
      linarith only [Nat.cast_nonneg (α := ℝ) (2 * X + 2)]))
  have hArg : 1 + Real.log (((2 * X + 2 : ℕ) : ℝ) + 1) ≤ 3 * Real.log (X : ℝ) := by
    linarith only [hLogN, hLog]
  have hLogArg := Real.log_le_log hPos hArg
  rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hG.ne'] at hLogArg
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  have hRec := hRecip (2 * X + 2)
  rw [Real.log_mul hKPos.ne' hPos.ne'] at hRec
  calc
    _ ≤ _ := hSum.trans hRec
    _ ≤ Real.log K + Real.log 3 + Real.log (Real.log (X : ℝ)) := by linarith only [hLogArg]
    _ ≤ _ := by
      have hV : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hLog
      have hC : 0 ≤ (Real.log K + Real.log 3) * Real.log (Real.log (X : ℝ)) :=
        mul_nonneg (add_nonneg (Real.log_nonneg hK) (Real.log_nonneg (by norm_num))) hV
      nlinarith only [hC]

private theorem scale_square {X L : ℕ} (hL : 2 ≤ L)
    (hErr : ((((L ^ 8 : ℕ) : ℝ) ^ 2) *
      (1 + Real.log (L ^ 8 : ℕ)) ^ 4 + 2 * (L : ℝ)) * (Real.log (X : ℝ)) ^ 2 ≤ 18 * X) :
    (1 + (L : ℝ) + (L : ℝ) ^ 2) * (Real.log (X : ℝ)) ^ 2 ≤ 54 * X := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := le_self_pow₀ hL1 (by decide)
  have hPow : (L : ℝ) ^ 2 ≤ ((L ^ 8 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_self_pow₀ hL1 (by decide)) 2
  have hlog : 0 ≤ Real.log (L ^ 8 : ℕ) := Real.log_nonneg
    (by exact_mod_cast (Nat.one_le_pow 8 L (by omega)))
  have hW : (1 : ℝ) ≤ (1 + Real.log (L ^ 8 : ℕ)) ^ 4 :=
    one_le_pow₀ (by linarith only [hlog])
  have hProd : ((L ^ 8 : ℕ) : ℝ) ^ 2 ≤
      ((L ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (L ^ 8 : ℕ)) ^ 4 :=
    le_mul_of_one_le_right (sq_nonneg _) hW
  have hBig : (L : ℝ) ^ 2 ≤
      ((L ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (L ^ 8 : ℕ)) ^ 4 + 2 * (L : ℝ) :=
    hPow.trans (hProd.trans (le_add_of_nonneg_right (by positivity)))
  have hBound := (mul_le_mul_of_nonneg_right hBig (sq_nonneg (Real.log (X : ℝ)))).trans hErr
  have hScale : 1 + (L : ℝ) + (L : ℝ) ^ 2 ≤ 3 * (L : ℝ) ^ 2 :=
    by linarith only [hL1, hL2]
  have hScaled := mul_le_mul_of_nonneg_right hScale (sq_nonneg (Real.log (X : ℝ)))
  linarith only [hBound, hScaled]

/-- The ordinary twin-prime upper sieve and the uniform odd-cofactor
sieve together bound the cumulative number of actual Chen primes. -/
theorem chen_capacity_estimate : ChenCapacityEstimate := by
  obtain ⟨C, hC, hCof⟩ := chen_card_le_cofactor_sieve
  obtain ⟨K, hK, hRec⟩ := reciprocal_prime_bound
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp upper_twin_dyadic
  let H := max 3 H₀
  let R := Real.log K + Real.log 3 + 1
  let A := 54 + 8 * 4114 * 4096 + 8 * C * 4096 * R
  have hR : 0 < R := by
    dsimp [R]
    linarith only [Real.log_nonneg hK, Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)]
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  have hLogEvent := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [CentralSelberg.scales2, eventually_ge_atTop (3 : ℕ),
    hLogEvent.eventually_ge_atTop (max 1 (32 * Real.log ((H : ℝ) + 1) + 1))]
    with X hScales hX hXLarge
  change max 1 (32 * Real.log ((H : ℝ) + 1) + 1) ≤ Real.log (X : ℝ) at hXLarge
  obtain ⟨L, hL2, _, hSc, hErr⟩ := hScales
  let U := Real.log (X : ℝ)
  let W := Real.log (L : ℝ)
  let V := 1 + Real.log U
  have hU : 1 ≤ U := (le_max_left _ _).trans hXLarge
  have hV : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hU]
  have hL : H ≤ L := by
    by_contra! h
    have hLogL := Real.log_le_log (by positivity : 0 < (L : ℝ) + 1)
      (by exact_mod_cast (Nat.add_le_add_right h.le 1) : (L : ℝ) + 1 ≤ (H : ℝ) + 1)
    have hXLower := (le_max_right 1 (32 * Real.log ((H : ℝ) + 1) + 1)).trans hXLarge
    linarith only [hLogL, hXLower, hSc]
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hW : 0 < W := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hW2 : 0 < W ^ 2 := pow_pos hW _
  have hLSq : (L : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by
    have hℓ : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have hProd : 0 ≤ ((L : ℝ) - 2) * (L : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hℓ) (Nat.cast_nonneg L)
    nlinarith only [hℓ, hProd]
  have hLogSq := Real.log_le_log (by positivity : 0 < (L : ℝ) + 1) hLSq
  rw [Real.log_pow] at hLogSq
  norm_num at hLogSq
  have hRatio : U ^ 2 / W ^ 2 ≤ 4096 := by
    have hUle : U ≤ 64 * W := by dsimp [U, W]; linarith only [hSc, hLogSq]
    apply (div_le_iff₀ hW2).mpr
    exact (pow_le_pow_left₀ (by linarith only [hU] : 0 ≤ U) hUle 2).trans_eq (by ring)
  have hYZ (Y : ℕ) (hYL : L ≤ Y) :
      ((UpperTwinTail Y (2 * Y)).card : ℝ) ≤ (4114 / W ^ 2) * (Y : ℝ) := by
    have hY : H₀ ≤ Y := (le_max_right _ _).trans (hL.trans hYL)
    have hLog := Real.log_le_log (by positivity : 0 < (L : ℝ)) (by exact_mod_cast hYL : (L : ℝ) ≤ Y)
    have hYPos : 0 < Real.log (Y : ℝ) := hW.trans_le hLog
    have hPow := pow_le_pow_left₀ hW.le hLog 2
    calc
      _ ≤ 4114 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 :=
        (le_div_iff₀ (pow_pos hYPos 2)).mpr (hH₀ Y hY)
      _ ≤ 4114 * (Y : ℝ) / W ^ 2 := div_le_div_of_nonneg_left (by positivity) hW2 hPow
      _ = _ := by ring
  have hTwinTail := cumulative_tail_of_dyadic (fun p => p.Prime ∧ (p - 2).Prime)
    (show 1 ≤ L by omega) (div_nonneg (by norm_num : (0 : ℝ) ≤ 4114) hW2.le) hYZ (2 * X + 2)
  have hTwin : ((TwinPrimesLE (2 * X)).card : ℝ) ≤
      (L : ℝ) + 2 * (4114 / W ^ 2) * ((2 * X + 2 : ℕ) : ℝ) :=
    (by exact_mod_cast twin_card_le_tail (2 * X) L :
      ((TwinPrimesLE (2 * X)).card : ℝ) ≤ (L : ℝ) + ((UpperTwinTail L (2 * X + 2)).card : ℝ)).trans
      (add_le_add le_rfl hTwinTail)
  let S := ∑ r ∈ SmallerFactorPrimes (2 * X), 1 / (r : ℝ)
  have hS : S ≤ R * V := smaller_factors_reciprocal hK hRec hX hU
  have hS0 : 0 ≤ S := sum_nonneg (fun r _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hSize : 2 * (X : ℝ) + 2 ≤ 4 * (X : ℝ) := by linarith only [hX1]
  have hTwinCharge : (2 * (4114 / W ^ 2) * (2 * (X : ℝ) + 2)) * U ^ 2 ≤
      (8 * 4114 * 4096) * (X : ℝ) := by
    calc
      _ = (2 * 4114 * (2 * (X : ℝ) + 2)) * (U ^ 2 / W ^ 2) := by ring
      _ ≤ (2 * 4114 * (4 * (X : ℝ))) * 4096 := by
        apply mul_le_mul _ hRatio (div_nonneg (sq_nonneg _) hW2.le) (by positivity)
        linarith only [hSize]
      _ = _ := by ring
  have hCofCharge : (2 * C * (2 * (X : ℝ) + 2) / W ^ 2 * S) * U ^ 2 ≤
      (8 * C * 4096 * R) * (X : ℝ) * V := by
    have hMain : (2 * C * (2 * (X : ℝ) + 2)) * (U ^ 2 / W ^ 2) ≤
        (2 * C * (4 * (X : ℝ))) * 4096 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hSize (by positivity))
        hRatio (div_nonneg (sq_nonneg _) hW2.le) (by positivity)
    calc
      _ = ((2 * C * (2 * (X : ℝ) + 2)) * (U ^ 2 / W ^ 2)) * S := by ring
      _ ≤ ((2 * C * (4 * (X : ℝ))) * 4096) * (R * V) :=
        mul_le_mul hMain hS hS0 (by positivity)
      _ = _ := by ring
  have hChen := hCof (2 * X) L hL3
  push_cast at hChen hTwin
  change _ ≤ 1 + _ + _ + (2 * C * (2 * (X : ℝ) + 2) / W ^ 2) * S at hChen
  have hChen' := hChen.trans (add_le_add (add_le_add (add_le_add le_rfl hTwin) le_rfl) le_rfl)
  have hScaled := mul_le_mul_of_nonneg_right hChen' (sq_nonneg U)
  have hSmall := scale_square hL2 hErr
  have hResult : ((ChenPrimesLE (2 * X)).card : ℝ) * U ^ 2 ≤
      (54 + 8 * 4114 * 4096) * (X : ℝ) + (8 * C * 4096 * R) * (X : ℝ) * V := by
    linarith only [hScaled, hSmall, hTwinCharge, hCofCharge]
  calc
    _ ≤ _ := hResult
    _ ≤ A * (X : ℝ) * V := by
      have hMult := le_mul_of_one_le_right (by positivity :
        0 ≤ (54 + 8 * 4114 * 4096) * (X : ℝ)) hV
      dsimp only [A]
      linarith only [hMult]

/-- The frozen 39ed assertion alone would force at least log² X / loglog X
distinct lifted right endpoints up to 2X for every sufficiently large X. -/
theorem frozen_lifted_log_sq_over_loglog (hFrozen : FrozenClaim) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, (Real.log (X : ℝ)) ^ 2 ≤
      K * (1 + Real.log (Real.log (X : ℝ))) * ((LiftedUpTo (2 * X)).card : ℝ) := by
  obtain ⟨C, hC, X₀, h⟩ := frozen_lifted_count_from_chen_capacity hFrozen chen_capacity_estimate
  exact ⟨480 * C, by positivity, X₀, h⟩

end Chen39Third
