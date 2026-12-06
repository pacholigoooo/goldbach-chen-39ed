import Chen39FiveAdjustedWeight
import Chen39ForcedFiveBand

namespace Chen39AdjustedFactorLabels

open ArithmeticFunction Finset Chen39FiveAdjustedWeight Chen39SmallCofactorCandidates
open Chen39SmallCofactorRows ChenAllBandLabels Chen39CofactorCommonDensity
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped Classical

open private Chen39FiveAdjustedWeight.second_nonneg from Chen39FiveAdjustedWeight
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.log_mono_nat from Chen39SymmetricSquareSieve
open private Chen39BothEndDebits.lambda_two_eq from Chen39BothEndDebits

/-- The first weight counts the composite debit, with the corrected second weight. -/
noncomputable def compositeTerm (q : ℕ) : ℝ := lambdaTwo (q + 6) * secondWeight (q + 8)

theorem compositeTerm_nonneg (q : ℕ) : 0 ≤ compositeTerm q :=
  mul_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (Chen39FiveAdjustedWeight.second_nonneg _)

/-- The divided cofactor is a large prime on the nonzero corrected support.
The fixed second label is valid for every target with this branch. -/
theorem five_second_cofactor {X n q w : ℕ} (h : CandidateData X n q w)
    (hw : 5 ≤ w) (hFive : 5 ∣ q + 8) (hNZ : secondWeight (q + 8) ≠ 0) :
    ((q + 8) / 5).Prime ∧ w < (q + 8) / 5 ∧ allCoFactorTag w (q + 8) = 5 := by
  let t := q + 8
  let u := t / 5
  have ht : 5 * u = t := Nat.mul_div_cancel' hFive
  have hs : Squarefree u := h.shift_squarefree.2.squarefree_of_dvd (Nat.div_dvd_of_dvd hFive)
  rw [secondWeight, ite_eq_left hFive] at hNZ
  have hu := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨hs, vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hNZ)⟩
  have hSize : w ^ 2 < t := h.square_cut.trans (by dsimp only [t]; omega)
  have huW : w < u := by
    by_contra! huw
    have hBound := Nat.mul_le_mul hw huw
    rw [ht, ← pow_two] at hBound
    exact hSize.not_ge hBound
  let s := t.minFac
  have hsP : s.Prime := Nat.minFac_prime (by dsimp only [t]; omega)
  have hs5 : s ≤ 5 := Nat.minFac_le_of_dvd (by decide) hFive
  have hDiv : s ∣ 5 * u := ht.symm ▸ Nat.minFac_dvd t
  have hTag : s = 5 := by
    rcases hsP.dvd_mul.mp hDiv with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hsP (by decide)).mp h
    · have hEq := (Nat.prime_dvd_prime_iff_eq hsP hu).mp h
      omega
  exact ⟨hu, huW, by unfold allCoFactorTag; change (if s ≤ w then s else 1) = 5; rw [hTag, ite_eq_left hw]⟩

theorem five_pointwise {X n q w : ℕ} (h : CandidateData X n q w) (hw : 5 ≤ w)
    (hFive : 5 ∣ q + 8) (hTwo : (q + 6).primeFactorsList.length = 2) (hNZ : compositeTerm q ≠ 0) :
    let r := (q + 6).minFac
    r ∈ (n + 6).sqrt.primesLE ∧ r.Coprime 5 ∧ q ∈ tagRow n w r 5 ∧
      compositeTerm q ≤ 2 * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 * Real.log (r : ℝ) := by
  let r := (q + 6).minFac
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  have hSecond : secondWeight (q + 8) ≠ 0 := right_ne_zero_of_mul hNZ
  obtain ⟨hu, _, hTag⟩ := five_second_cofactor h hw hFive hSecond
  have hOldPos : 0 < lambdaTwo (q + 8) := by
    rw [← Chen39BothEndDebits.lambda_two_eq,
      ChenForcedFiveLambdaTwo.lambdaTwo_right_of_forced_five
        (by have := h.mod_six; omega) hFive h.shift_squarefree.2, vonMangoldt_apply_prime hu]
    exact mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (Real.log_pos (by exact_mod_cast hu.one_lt))
  rcases all_cofactor_of_candidate h hTwo with hZero | ⟨hr, _, hCop, hRow, _⟩
  · exact (hOldPos.ne' hZero).elim
  · change r.Coprime (allCoFactorTag w (q + 8)) at hCop
    change q ∈ tagRow n w r (allCoFactorTag w (q + 8)) at hRow
    rw [hTag] at hCop hRow
    refine ⟨hr, hCop, hRow, ?_⟩
    have hB : 0 ≤ B := Real.log_natCast_nonneg _
    have hq : q + 8 ≤ n + 8 := Nat.add_le_add_right h.le_target 8
    have hRight : secondWeight (q + 8) ≤ B ^ 2 := by
      rw [secondWeight, ite_eq_left hFive, vonMangoldt_apply_prime hu, sq]
      exact mul_le_mul (Chen39SymmetricSquareSieve.log_mono_nat hq)
        (Chen39SymmetricSquareSieve.log_mono_nat ((Nat.div_le_self (q + 8) 5).trans hq))
        (Real.log_natCast_nonneg _) hB
    obtain ⟨v, hv, hProd, _, _⟩ := minFac_complement_above_cutoff
      (by omega : 1 < q + 6) h.square_cut hTwo
    have hDiv : v ∣ q + 6 := by rw [hProd]; exact dvd_mul_left ..
    have hvB : v ≤ n + 8 := (Nat.le_of_dvd (by omega) hDiv).trans (by omega)
    have hLeft : lambdaTwo (q + 6) ≤ 2 * Real.log (r : ℝ) * B := by
      rw [show lambdaTwo (q + 6) = lambdaTwo (r * v) from congrArg _ hProd,
        Chen39SmallCofactorSupport.lambdaTwo_mul_distinct_primes (Nat.prime_of_mem_primesLE hr) hv
          (hProd ▸ h.shift_squarefree.1)]
      exact mul_le_mul_of_nonneg_left (Chen39SymmetricSquareSieve.log_mono_nat hvB)
        (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
    exact (mul_le_mul hLeft hRight (Chen39FiveAdjustedWeight.second_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) hB)).trans_eq (by ring)

noncomputable def fiveCompositeBandWeight (S : Finset ℕ) (L U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => 5 ∣ q + 8 ∧ (q + 6).primeFactorsList.length = 2 ∧
      L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U), compositeTerm q

noncomputable def fiveAdjustedMajorant (n w L U : ℕ) : ℝ :=
  2 * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 *
    ∑ r ∈ ChenPrimeBandHarmonics.primeBand L U, Real.log (r : ℝ) * tagCount n w r 5

theorem five_band_weight_le_majorant {X n w L U : ℕ} (hw : 5 ≤ w) (S : Finset ℕ)
    (hS : ∀ q ∈ S, CandidateData X n q w) :
    fiveCompositeBandWeight S L U ≤ fiveAdjustedMajorant n w L U := by
  let H := S.filter (fun q => 5 ∣ q + 8 ∧ (q + 6).primeFactorsList.length = 2 ∧
    L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U)
  let Q := H.filter fun q => compositeTerm q ≠ 0
  let P := ChenPrimeBandHarmonics.primeBand L U
  let r (q : ℕ) := (q + 6).minFac
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let price (a : ℕ) := 2 * B ^ 3 * Real.log (a : ℝ)
  have hPrice (a : ℕ) : 0 ≤ price a := by dsimp only [price, B]; positivity
  have hLabel (q : ℕ) (hq : q ∈ Q) :
      r q ∈ P ∧ (r q).Coprime 5 ∧ q ∈ tagRow n w (r q) 5 ∧ compositeTerm q ≤ price (r q) := by
    obtain ⟨hqH, hNZ⟩ := mem_filter.mp hq
    obtain ⟨hqS, hFive, hTwo, hLo, hHi⟩ := mem_filter.mp hqH
    obtain ⟨hr, hCop, hRow, hTerm⟩ := five_pointwise (hS q hqS) hw hFive hTwo hNZ
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo, hHi⟩, Nat.prime_of_mem_primesLE hr⟩, hCop, hRow, hTerm⟩
  have hQ : ∑ q ∈ H, compositeTerm q = ∑ q ∈ Q, compositeTerm q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hNot
    by_contra hNZ
    exact hNot (mem_filter.mpr ⟨hq, hNZ⟩)
  have hFiber (a : ℕ) :
      (∑ q ∈ Q with r q = a, compositeTerm q) ≤ price a * tagCount n w a 5 := by
    have hAt (q : ℕ) (hq : q ∈ Q.filter (fun q => r q = a)) :
        a.Coprime 5 ∧ q ∈ tagRow n w a 5 ∧ compositeTerm q ≤ price a := by
      obtain ⟨hqQ, hEq⟩ := mem_filter.mp hq
      obtain ⟨_, hCop, hRow, hTerm⟩ := hLabel q hqQ
      exact ⟨by simpa only [hEq] using hCop, by simpa only [hEq] using hRow,
        hTerm.trans_eq (congrArg price hEq)⟩
    by_cases hCop : a.Coprime 5
    · rw [tagCount, ite_eq_left hCop]
      have hCard : (Q.filter (fun q => r q = a)).card ≤ (tagRow n w a 5).card :=
        card_le_card (fun q hq => (hAt q hq).2.1)
      calc
        _ ≤ ∑ _q ∈ Q with r _q = a, price a := sum_le_sum fun q hq => (hAt q hq).2.2
        _ = price a * ((Q.filter (fun q => r q = a)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hPrice a)
    · have hEmpty : Q.filter (fun q => r q = a) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun q hq => hCop (hAt q hq).1
      rw [hEmpty, sum_empty, tagCount, ite_eq_right hCop, mul_zero]
  change (∑ q ∈ H, compositeTerm q) ≤ _
  rw [hQ, ← sum_fiberwise_of_maps_to (fun q hq => (hLabel q hq).1) compositeTerm]
  calc
    _ ≤ ∑ a ∈ P, price a * tagCount n w a 5 := sum_le_sum fun a _ => hFiber a
    _ = _ := by
      unfold fiveAdjustedMajorant
      rw [mul_sum]
      exact sum_congr rfl fun a _ => mul_assoc ..

theorem five_adjusted_majorant_le {n w L U : ℕ} (hw : 1 ≤ w) (hL : 2 ≤ L) (hLU : L ≤ U) :
    let V := commonDensity n w
    let B := Real.log ((n + 8 : ℕ) : ℝ)
    fiveAdjustedMajorant n w L U ≤
      (88 / 25 * Real.log 4) * (n : ℝ) * V * B ^ 3 *
        (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      18 * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4 := by
  intro V B
  let E := (w : ℝ) ^ 4128
  let D := 1 + Real.log (U : ℝ) - Real.log (L : ℝ)
  have hLog5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := Real.log_natCast_nonneg _
  have hLog4 : Real.log 4 ≤ B := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show (4 : ℕ) ≤ n + 8 by omega))
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hRatio : 0 ≤ B / (2 * Real.log 5) := by positivity
  have hEq : fiveAdjustedMajorant n w L U =
      B / (2 * Real.log 5) * Chen39ForcedFiveBand.fiveBandMajorant n w L U := by
    unfold fiveAdjustedMajorant Chen39ForcedFiveBand.fiveBandMajorant
    change 2 * B ^ 3 * _ = _
    field_simp [hLog5.ne']
    ring
  have hScaled := mul_le_mul_of_nonneg_left
    (Chen39ForcedFiveBand.five_band_majorant_le (n := n) (w := w) hL hLU) hRatio
  rw [hEq]
  calc
    _ ≤ _ := hScaled
    _ = (88 / 25 * Real.log 4) * (n : ℝ) * V * B ^ 3 * D +
        2 * Real.log 4 * (U : ℝ) * ((44 / 5) * V + E) * B ^ 3 := by
      change B / (2 * Real.log 5) *
        ((176 / 25 * Real.log 5 * Real.log 4) * (n : ℝ) * V * B ^ 2 * D +
        (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2) = _
      field_simp [hLog5.ne']
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hLocal : (44 / 5) * V + E ≤ 9 * (V + E) := by linarith only [hV, hE]
      have hwR : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr hw
      calc
        _ ≤ 2 * B * (U : ℝ) * ((w : ℝ) * (9 * (V + E))) * B ^ 3 := by
          have hGrow := (mul_le_mul_of_nonneg_right hwR (show 0 ≤ 9 * (V + E) by positivity))
          rw [one_mul] at hGrow
          have hLocal' := hLocal.trans hGrow
          gcongr
        _ = _ := by ring

#print axioms five_second_cofactor
#print axioms five_pointwise
#print axioms five_band_weight_le_majorant
#print axioms five_adjusted_majorant_le

end Chen39AdjustedFactorLabels
