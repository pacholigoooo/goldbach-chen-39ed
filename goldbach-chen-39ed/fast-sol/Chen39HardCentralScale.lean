import Chen39MiddleCofactor
import Chen39HardPrimeWeight

namespace Chen39HardCentralScale

open Finset Filter Sol39Chen Chen39CofactorLowerTail Chen39SmallCofactorEstimate
open Chen39MiddleCofactor Chen39HardPrimeWeight Chen39CofactorCommonDensity
open ChenNearRightProductSquarefree ChenHighBandAsymptotic
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve
open private Chen39HardPrimeWeight.retained_five_eq from Chen39HardPrimeWeight
open private ChenSquareTailLittleO.eventually_log_pow_le_rpow from ChenSquareTailLittleO

private theorem prime_or_two_of_rightWeight_ne_zero {q : ℕ} (hs : Squarefree (q + 6))
    (hw : rightWeight q ≠ 0) : (q + 6).Prime ∨ (q + 6).primeFactorsList.length = 2 := by
  have hPos : 0 < lambdaTwo (q + 6) :=
    lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (left_ne_zero_of_mul hw).symm
  have hTwo := Chen39SymmetricSquareSieve.lambdaTwo_support hs hPos
  have hLen : 0 < (q + 6).primeFactorsList.length :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
  by_cases hEq : (q + 6).primeFactorsList.length = 1
  · exact .inl (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hEq)
  · exact .inr (by omega)

theorem mass_eq_prime_add_composite (S : Finset ℕ) (Y : ℕ)
    (hs : ∀ q ∈ S, Squarefree (q + 6)) :
    (∑ q ∈ S, rightWeight q) =
      hardPrimeWeight S + (smallCompositeWeight S Y + largeCompositeWeight S Y) := by
  unfold hardPrimeWeight smallCompositeWeight largeCompositeWeight
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  change rightWeight q =
    (if (q + 6).Prime then rightWeight q else 0) +
      ((if (q + 6).primeFactorsList.length = 2 ∧ (q + 6).minFac ≤ Y then rightWeight q else 0) +
        (if (q + 6).primeFactorsList.length = 2 ∧ Y < (q + 6).minFac then rightWeight q else 0))
  by_cases hp : (q + 6).Prime
  · have hLen : (q + 6).primeFactorsList.length ≠ 2 := by simp [Nat.primeFactorsList_prime hp]
    simp [hp, hLen]
  · by_cases hLen : (q + 6).primeFactorsList.length = 2
    · by_cases hLe : (q + 6).minFac ≤ Y
      · simp [hp, hLen, hLe, not_lt.mpr hLe]
      · simp [hp, hLen, hLe, lt_of_not_ge hLe]
    · have hZero : rightWeight q = 0 :=
        by_contra fun hNZ => (prime_or_two_of_rightWeight_ne_zero (hs q hq) hNZ).elim hp hLen
      simp [hp, hLen, hZero]

/-- The exact mass in the original statement splits into its genuine prime
part and the two retained ends, on every target. -/
theorem centralRemainder_eq_prime_add_ends {X z n : ℕ} {β α : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hξ : α ≤ min (β / 2) (1 / 8192)) :
    let S := productSquarefreeAnchored X z n β
    let Y := subpowerCut X
    centralRemainder X z n β = hardPrimeWeight S + endWeight S Y (highCut X Y) := by
  intro S Y
  have hs (q : ℕ) (hq : q ∈ S) : Squarefree (q + 6) :=
    (Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ hq).shift_squarefree.1
  unfold centralRemainder
  change (∑ q ∈ S, rightWeight q) - middleWeight S Y (highCut X Y) = _
  rw [mass_eq_prime_add_composite S Y hs, split_composite S Y (highCut X Y), ← add_assoc,
    add_sub_cancel_right]

/-- Exact removal of the endpoints leaves the prime contribution with the
original genuine Chen anchors and both right squarefree conditions. -/
theorem centralRemainder_sub_ends_eq_prime {X z n : ℕ} {β α : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hξ : α ≤ min (β / 2) (1 / 8192)) :
    let S := productSquarefreeAnchored X z n β
    let Y := subpowerCut X
    centralRemainder X z n β - endWeight S Y (highCut X Y) = hardPrimeWeight S := by
  intro S Y
  rw [centralRemainder_eq_prime_add_ends hX hβ hξ, add_sub_cancel_right]

theorem prime_weight_eq_zero_of_failure {X z n : ℕ} {β α : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hξ : α ≤ min (β / 2) (1 / 8192))
    (hf : ¬ HasRepresentation n) :
    hardPrimeWeight (productSquarefreeAnchored X z n β) = 0 := by
  let S := productSquarefreeAnchored X z n β
  have hS (q : ℕ) (hq : q ∈ S) := Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ hq
  have hFull := failure_mass_eq (Y := 0) (hfail := hf)
    (hS := fun q hq => ⟨(hS q hq).le_target, (hS q hq).genuine.1, (hS q hq).genuine.2,
      (hS q hq).shift_squarefree⟩)
  rw [mass_eq_prime_add_composite S 0 (fun q hq => (hS q hq).shift_squarefree.1)] at hFull
  linarith only [hFull]

private theorem common_log_cube_small {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
      let w := ⌊(X : ℝ) ^ α⌋₊
      K * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 3 ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  obtain ⟨C, hC, hDensity⟩ := ChenSixDensityUpper39.retained_power_upper hα
  let d := ε / (K * C)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hLL := Real.tendsto_log_atTop.comp hLog
  have hDecay := ChenSquareTailLittleO.eventually_log_pow_le_rpow hLog 6 (by norm_num : (0 : ℝ) < 1)
    (show 0 < d / (2 : ℝ) ^ 6 by positivity)
  filter_upwards [eventually_ge_atTop (210 : ℕ), hLog.eventually_ge_atTop 1,
    hLL.eventually_ge_atTop 1, hDecay] with X hX hL₁ hLL₁ hDec n hLo hHi w
  let x : ℝ := X
  let L := Real.log x
  let G := 1 + Real.log L
  let V := commonDensity n w
  change 1 ≤ L at hL₁
  change 1 ≤ Real.log L at hLL₁
  change Real.log L ^ 6 ≤ d / (2 : ℝ) ^ 6 * L ^ (1 : ℝ) at hDec
  rw [Real.rpow_one] at hDec
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hV : V ≤ C * G ^ 6 / L ^ 6 := by
    have h := hDensity X n hX hLo hHi 5 1 (by decide) (.inl rfl)
    change Chen39SmallCofactorRows.retained n w (5 * 1) ≤ C * G ^ 6 / L ^ 6 at h
    simpa only [mul_one, Chen39HardPrimeWeight.retained_five_eq] using h
  have hGpow : G ^ 6 ≤ d * L := by
    have hG₀ : 0 ≤ G := by dsimp only [G]; linarith only [hLL₁]
    have hG₂ : G ≤ 2 * Real.log L := by dsimp only [G]; linarith only [hLL₁]
    calc
      _ ≤ (2 * Real.log L) ^ 6 := pow_le_pow_left₀ hG₀ hG₂ _
      _ = (2 : ℝ) ^ 6 * Real.log L ^ 6 := mul_pow ..
      _ ≤ (2 : ℝ) ^ 6 * (d / (2 : ℝ) ^ 6 * L) := mul_le_mul_of_nonneg_left hDec (by norm_num)
      _ = _ := by ring
  have hCoeff : K * C * G ^ 6 ≤ ε * L := by
    refine (mul_le_mul_of_nonneg_left hGpow (mul_nonneg hK.le hC.le)).trans_eq ?_
    have hKC : K * C ≠ 0 := mul_ne_zero hK.ne' hC.ne'
    dsimp only [d]
    field_simp [hKC]
  change K * x * V * L ^ 3 ≤ ε * x / L ^ 2
  calc
    _ ≤ K * x * (C * G ^ 6 / L ^ 6) * L ^ 3 := by gcongr
    _ = (K * C * G ^ 6) * (x / L ^ 3) := by field_simp [hL.ne']
    _ ≤ (ε * L) * (x / L ^ 3) := mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = _ := by field_simp [hL.ne']

/-- The literal frozen central remainder is small at its proposed lower-tail
threshold on every target in either hard class, uniformly in the row cutoff. -/
theorem eventually_hard_central_small {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 →
      ∀ z : ℕ, centralRemainder X z n β ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  let α : ℝ := min (β / 2) (1 / 16384)
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  have hα₀ : α ≤ (1 / 16384 : ℝ) := min_le_right ..
  have hξ : α ≤ min (β / 2) (1 / 8192) :=
    le_min (min_le_left ..) (hα₀.trans (by norm_num))
  have hExp : 4129 * α < 1 / 2 := by linarith only [hα₀]
  have hExp' : 4128 * α < 1 := by linarith only [hα₀]
  have hK : 0 < 24 * Real.log (5 : ℝ) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  filter_upwards [eventually_physical_hard_prime_weight_le hβ hα hξ hExp',
    common_log_cube_small hα hK (half_pos hε),
    Chen39BothEndDebits.eventually_physical_both_ends hβ hα hξ hExp (half_pos hε),
    eventually_subpower_cut hα, eventually_ge_atTop (120 : ℕ)]
    with X hPrime hScale hEnd hY hX n hn hn5 z
  let S := productSquarefreeAnchored X z n β
  let Y := subpowerCut X
  let U := highCut X Y
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hLX : X ≤ n := by omega
  have hSuccess : hardPrimeWeight S ≤ ε / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
    (hPrime n hn hn5 z S (Subset.rfl)).trans (hScale n hLX hHi)
  have hDebit : endWeight S Y U ≤ ε / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
    hEnd n hLX hHi z Y hY.1 hY.2.1 hY.2.2
  rw [centralRemainder_eq_prime_add_ends hX hβ hξ]
  exact (add_le_add hSuccess hDebit).trans_eq (by ring)

#print axioms centralRemainder_sub_ends_eq_prime
#print axioms prime_weight_eq_zero_of_failure
#print axioms eventually_hard_central_small

end Chen39HardCentralScale
