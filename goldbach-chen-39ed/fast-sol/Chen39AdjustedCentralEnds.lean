import Chen39AdjustedFactorBand
import Chen39SignedMiddle

namespace Chen39AdjustedCentralEnds

open Filter Finset Chen39AdjustedFactorLabels Chen39AdjustedFactorBand
open Chen39SignedMiddle Chen39SmallCofactorCandidates Chen39MiddleCofactor
open Chen39CofactorLowerTail ChenHighBandAsymptotic ChenSquareTailLittleO
open ChenNearRightProductSquarefree Chen39FiveAdjustedWeight
open QuantRowsToJoint39Squarefree
open ChenSquareSample.ChenMinor (powerFloor)
open scoped Classical

open private Chen39ForcedFiveBand.minFac_le_sqrt_of_candidate from Chen39ForcedFiveBand
open private ChenHighBandAsymptotic.sqrt_bound ChenHighBandAsymptotic.log_high_cut_ge from ChenHighBandAsymptotic
open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity
open private ChenHighBandFinite.sum_union_le_of_nonneg from ChenHighBandFinite
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg from Chen39SymmetricSquareSieve

private theorem five_adjusted_scaled (n w L U : ℕ) :
    fiveAdjustedMajorant n w L U =
      (Real.log ((n + 8 : ℕ) : ℝ) / (2 * Real.log 5)) *
        Chen39ForcedFiveBand.fiveBandMajorant n w L U := by
  have hLog5 : Real.log (5 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold fiveAdjustedMajorant Chen39ForcedFiveBand.fiveBandMajorant
  field_simp [hLog5]
  ring

private theorem eventually_five_adjusted_subpower_le {α ε : ℝ} (hα : 0 < α)
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ L U : ℕ, 2 ≤ L → L ≤ U → U ≤ (n + 6).sqrt →
        1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤
            2 + Real.log (X : ℝ) / logLogFactor X ^ 7 →
          fiveAdjustedMajorant n w L U ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have h5 : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Chen39ForcedFiveBand.eventually_fiveBand_subpower_le hα hExp (mul_pos hε h5),
    hLog.eventually_ge_atTop 1, Chen39CofactorCommonDensity.eventually_log_near_X]
    with X hS hℓ₁ hNear n hXN hn w L U hL hLU hTop hWidth
  let ℓ := Real.log (X : ℝ)
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  change 1 ≤ ℓ at hℓ₁
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hB : B ≤ 2 * ℓ := (hNear n hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hℓ.le)
  have hScale : B / (2 * Real.log 5) ≤ ℓ / Real.log 5 :=
    (div_le_div_of_nonneg_right hB (by positivity)).trans_eq (by ring)
  have hScale₀ : 0 ≤ B / (2 * Real.log 5) := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  rw [five_adjusted_scaled]
  calc
    _ ≤ (B / (2 * Real.log 5)) * ((ε * Real.log 5) * (X : ℝ) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_left (hS n hXN hn L U hL hLU hTop hWidth) hScale₀
    _ ≤ (ℓ / Real.log 5) * ((ε * Real.log 5) * (X : ℝ) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = _ := by change _ = ε * (X : ℝ) / ℓ ^ 2; field_simp [h5.ne', hℓ.ne']

private theorem correctedEnds_le_three_bands {X n w : ℕ} (S : Finset ℕ) (Y U : ℕ)
    (hS : ∀ q ∈ S, CandidateData X n q w) :
    correctedEnds S Y U ≤
      endWeight (S.filter (fun q => ¬5 ∣ q + 8)) Y U +
        (fiveCompositeBandWeight S 2 (min Y (n + 6).sqrt) +
          fiveCompositeBandWeight S (max 2 U) (n + 6).sqrt) := by
  let T := S.filter (fun q => 5 ∣ q + 8 ∧ endPredicate Y U q)
  have hEq : correctedEnds S Y U =
      endWeight (S.filter (fun q => ¬5 ∣ q + 8)) Y U + ∑ q ∈ T, compositeTerm q := by
    unfold correctedEnds endWeight
    dsimp only [T]
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    by_cases hFive : 5 ∣ q + 8
    · simp [hFive, envelope, compositeTerm]
    · simp [hFive, envelope, secondWeight, endPredicate, rightWeight]
  let A := (n + 6).sqrt
  let F (L H : ℕ) := S.filter (fun q => 5 ∣ q + 8 ∧ (q + 6).primeFactorsList.length = 2 ∧
    L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ H)
  have hCover : T ⊆ F 2 (min Y A) ∪ F (max 2 U) A := by
    intro q hq
    obtain ⟨hqS, hFive, hLen, hEnd⟩ := mem_filter.mp hq
    have hr := Nat.minFac_prime (by omega : q + 6 ≠ 1)
    have hSqrt := Chen39ForcedFiveBand.minFac_le_sqrt_of_candidate (hS q hqS) hLen
    rcases hEnd with hLow | hHigh
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hqS, hFive, hLen, hr.two_le, le_min hLow hSqrt⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hqS, hFive, hLen, max_le hr.two_le hHigh, hSqrt⟩))
  rw [hEq]
  apply add_le_add le_rfl
  exact (sum_le_sum_of_subset_of_nonneg hCover (fun q _ _ => compositeTerm_nonneg q)).trans
    (ChenHighBandFinite.sum_union_le_of_nonneg compositeTerm_nonneg)

/-- Both retained ends are small on the corrected scale, on every target
in the original window and with the original two cutoffs. -/
theorem eventually_physical_adjusted_ends_small {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCut : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
      ∀ S : Finset ℕ, S ⊆ productSquarefreeAnchored X z n β →
        let Y := subpowerCut X
        correctedEnds S Y (highCut X Y) ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hW := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Chen39BothEndDebits.eventually_physical_both_ends hβ hα hCut hExp (half_pos hε),
    eventually_five_adjusted_subpower_le hα hExp (show 0 < ε / 4 by positivity),
    eventually_subpower_cut hα, hW.eventually_ge_atTop (5 : ℝ), eventually_ge_atTop (120 : ℕ)]
    with X hOld hFive hY hFloor hX n hn z S hSub Y
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hXN : X ≤ n := by omega
  let w := ⌊(X : ℝ) ^ α⌋₊
  let A := (n + 6).sqrt
  let U := highCut X Y
  let ℓ := Real.log (X : ℝ)
  let G := logLogFactor X
  let cap := (ε / 4) * (X : ℝ) / ℓ ^ 2
  have hw₅ : 5 ≤ w := Nat.le_floor hFloor
  have hData (q : ℕ) (hq : q ∈ S) : CandidateData X n q w :=
    mem_candidate hX hβ hCut (hSub hq)
  have hPlain : endWeight (S.filter (fun q => ¬5 ∣ q + 8)) Y U ≤
      ε / 2 * (X : ℝ) / ℓ ^ 2 := by
    have hOld' : endWeight (productSquarefreeAnchored X z n β) Y U ≤
        ε / 2 * (X : ℝ) / ℓ ^ 2 := hOld n hXN hHi z Y hY.1 hY.2.1 hY.2.2
    refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans hOld'
    · intro q hq
      obtain ⟨hqS, hPred⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hSub (mem_filter.mp hqS).1, hPred⟩
    · intro q _ _
      exact mul_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 6))
        (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 8))
  have hBand (L H : ℕ) (hL : 2 ≤ L) (hHA : H ≤ A)
      (hWidth : 1 + Real.log (H : ℝ) - Real.log (L : ℝ) ≤ 2 + ℓ / G ^ 7) :
      fiveCompositeBandWeight S L H ≤ cap := by
    by_cases hLH : L ≤ H
    · exact (five_band_weight_le_majorant hw₅ S hData).trans
        (hFive n hXN hHi L H hL hLH hHA hWidth)
    · have hEmpty : S.filter (fun q => 5 ∣ q + 8 ∧ (q + 6).primeFactorsList.length = 2 ∧
          L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ H) = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun q hq =>
          let hq' := (mem_filter.mp hq).2.2.2
          hLH (hq'.1.trans hq'.2))
      rw [fiveCompositeBandWeight, hEmpty, sum_empty]
      dsimp only [cap, ℓ]
      positivity
  have hY₀ : 0 < Y := hY.1
  have hYLog : Real.log (Y : ℝ) ≤ ℓ / G ^ 7 := hY.2.2
  have hA : 0 < A := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ n + 6)
  have hLow : 1 + Real.log ((min Y A : ℕ) : ℝ) - Real.log 2 ≤ 2 + ℓ / G ^ 7 := by
    have hLe := Real.log_le_log (Nat.cast_pos.mpr (lt_min hY₀ hA)) (Nat.cast_le.mpr (min_le_left Y A))
    linarith only [hLe, hYLog, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hHigh : 1 + Real.log (A : ℝ) - Real.log ((max 2 U : ℕ) : ℝ) ≤ 2 + ℓ / G ^ 7 := by
    have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hTop := Real.log_le_log (Nat.cast_pos.mpr hA) (ChenHighBandAsymptotic.sqrt_bound (by omega) hHi)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hTop
    have hBase := ChenHighBandAsymptotic.log_high_cut_ge (by omega : 0 < X) hY₀
    have hU : 0 < U := Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hx _) (Nat.cast_pos.mpr hY₀))
    have hBottom := Real.log_le_log (Nat.cast_pos.mpr hU) (Nat.cast_le.mpr (le_max_right 2 U))
    change Real.log (A : ℝ) ≤ Real.log 2 + 1 / 2 * ℓ at hTop
    change 1 / 2 * ℓ - Real.log (Y : ℝ) ≤ Real.log (U : ℝ) at hBase
    linarith only [hTop, hBase, hBottom, hYLog, Real.log_two_lt_d9]
  calc
    _ ≤ _ := correctedEnds_le_three_bands S Y U hData
    _ ≤ ε / 2 * (X : ℝ) / ℓ ^ 2 + (cap + cap) :=
      add_le_add hPlain (add_le_add (hBand 2 (min Y A) le_rfl (min_le_right ..) hLow)
        (hBand (max 2 U) A (le_max_left ..) le_rfl hHigh))
    _ = _ := by dsimp only [cap, ℓ]; ring

/-- The corrected central remainder in the actual fixed-power family
differs from its exact witness mass by the two small, nonnegative ends. -/
theorem eventually_fixedPower_corrected_central_error {γ α ε : ℝ} (hγ : 0 < γ) (hα : 0 < α)
    (hCut : α ≤ min (γ / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
      let S := squarefreeFixedPowerRight X n γ
      let Y := subpowerCut X
      let C := correctedCentral S Y (highCut X Y)
      0 ≤ C - mass X n γ ∧
        C - mass X n γ ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  filter_upwards [eventually_physical_adjusted_ends_small hγ hα hCut hExp hε,
    eventually_ge_atTop (120 : ℕ)] with X hEnds hX n hn S Y C
  have hSub : S ⊆ productSquarefreeAnchored X (powerFloor X γ) n γ :=
    squarefree_fixedPower_subset_anchored (by omega) hγ.le le_rfl
  have hSF (q : ℕ) (hq : q ∈ S) :=
    (mem_candidate hX hγ hCut (hSub hq)).shift_squarefree.1
  change 0 ≤ correctedCentral S Y (highCut X Y) - (∑ q ∈ S, weight q) ∧
    correctedCentral S Y (highCut X Y) - (∑ q ∈ S, weight q) ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2
  rw [correctedCentral_eq_weight_add_ends S Y (highCut X Y) hSF, add_sub_cancel_left]
  exact ⟨sum_nonneg (fun q _ => compositeTerm_nonneg q), hEnds n hn (powerFloor X γ) S hSub⟩

theorem eventually_fixedPower_witness_of_corrected_central_lower {γ α c : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hCut : α ≤ min (γ / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
      let S := squarefreeFixedPowerRight X n γ
      let Y := subpowerCut X
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ correctedCentral S Y (highCut X Y) →
        Sol39Chen.HasRepresentation n := by
  filter_upwards [eventually_fixedPower_corrected_central_error hγ hα hCut hExp (half_pos hc),
    eventually_ge_atTop (2 : ℕ)] with X hEnds hX n hn S Y hMain
  have hError := (hEnds n hn).2
  have hMargin : 0 < (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
    have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    exact div_pos (mul_pos (half_pos hc) (zero_lt_one.trans hx)) (pow_pos (Real.log_pos hx) _)
  have hNormalized : c * (X : ℝ) / Real.log (X : ℝ) ^ 2 =
      2 * ((c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ 2) := by ring
  rw [hNormalized] at hMain
  have hMass : 0 < mass X n γ := by
    change correctedCentral S Y (highCut X Y) - mass X n γ ≤
      c / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2 at hError
    linarith only [hMain, hError, hMargin]
  exact positive_mass_witness hMass

#print axioms eventually_physical_adjusted_ends_small
#print axioms eventually_fixedPower_corrected_central_error
#print axioms eventually_fixedPower_witness_of_corrected_central_lower

end Chen39AdjustedCentralEnds
