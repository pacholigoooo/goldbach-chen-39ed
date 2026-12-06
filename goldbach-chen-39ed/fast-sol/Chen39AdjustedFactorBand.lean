import Chen39AdjustedFactorLabels

namespace Chen39AdjustedFactorBand

open Finset Filter Chen39AdjustedFactorLabels Chen39FiveAdjustedWeight
open ChenAllBandAsymptotic Chen39CofactorCommonDensity ChenPrimeBandHarmonics
open Chen39SmallCofactorCandidates ChenNearRightProductSquarefree
open ChenSquareSample.ChenMinor (powerFloor)
open ChenSquareSample.BrunCut (Clean)
open QuantRowsToJoint39Squarefree QuantRowsToJoint39Assembly
open scoped Classical

open private QuantRowsToJoint39Squarefree.fixed_mem_anchored from QuantRowsToJoint39Squarefree
open private Chen39FiveAdjustedWeight.sq_parts from Chen39FiveAdjustedWeight

/-- The corrected debit on a closed power band of the true smaller prime. -/
noncomputable def adjustedCompositeBandWeight (S : Finset ℕ) (X : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
      (X : ℝ) ^ a ≤ ((q + 6).minFac : ℝ) ∧ ((q + 6).minFac : ℝ) ≤ (X : ℝ) ^ b),
    compositeTerm q

theorem adjusted_band_eq_nonfive_add_five (S : Finset ℕ) (X : ℕ) (a b : ℝ) :
    adjustedCompositeBandWeight S X a b =
      Chen39UniformFactorBand.bandCompositeWeight (S.filter (fun q => ¬5 ∣ q + 8)) X a b +
        fiveCompositeBandWeight S (bandLower X a) (bandUpper X b) := by
  unfold adjustedCompositeBandWeight Chen39UniformFactorBand.bandCompositeWeight fiveCompositeBandWeight
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  let r := (q + 6).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hIff : ((X : ℝ) ^ a ≤ (r : ℝ) ∧ (r : ℝ) ≤ (X : ℝ) ^ b) ↔
      bandLower X a ≤ r ∧ r ≤ bandUpper X b := by
    rw [← prime_mem_band_iff (X := X) (a := a) (b := b) hr]
    simp only [primeBand, mem_filter, mem_Icc, hr, and_true]
  dsimp only [r] at hIff
  by_cases hFive : 5 ∣ q + 8
  · simp [hFive, hIff]
  · simp [hFive, compositeTerm, secondWeight]

private theorem five_power_band_empty {S : Finset ℕ} {X : ℕ} {a b : ℝ}
    (h : ¬ bandLower X a ≤ bandUpper X b) :
    fiveCompositeBandWeight S (bandLower X a) (bandUpper X b) = 0 := by
  unfold fiveCompositeBandWeight
  have hEmpty : S.filter (fun q => 5 ∣ q + 8 ∧ (q + 6).primeFactorsList.length = 2 ∧
      bandLower X a ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ bandUpper X b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨_, _, _, hLo, hHi⟩ := mem_filter.mp hq
    exact h (hLo.trans hHi)
  simp only [hEmpty, sum_empty]

set_option maxRecDepth 2048 in
/-- The fixed-five branch loses no additional logarithm after summing its one label. -/
theorem eventually_five_power_band_le {α ε : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, (∀ q ∈ S, CandidateData X n q w) →
          fiveCompositeBandWeight S (bandLower X a) (bandUpper X b) ≤
            ((264 / 25 * Real.log 4) * (b - a) + ε) * (X : ℝ) *
              commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  have hK : 0 < (88 / 25 * Real.log (4 : ℝ)) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hW := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_common_band_budget hExp hε hK (show 0 < (18 : ℝ) by norm_num),
    hW.eventually_ge_atTop (5 : ℝ), eventually_ge_atTop (1 : ℕ)]
    with X hNum hFloor hX n hXN hn w a b hab hb S hS
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hw₅ : 5 ≤ w := Nat.le_floor hFloor
  have hw₁ : 1 ≤ w := by omega
  have hw : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hwX : w ≤ X := Nat.cast_le.mp (hw.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ hα₁))
  let V := commonDensity n w
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  let L := bandLower X a
  let U := bandUpper X b
  by_cases hLU : L ≤ U
  · have hWide : 1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 1 + (b - a) * Real.log (X : ℝ) :=
      band_log_width (by omega : 0 < X) hLU
    have hU : U ≤ (n + 6).sqrt := band_upper_le_sqrt hX hXN hb
    have hFin := five_adjusted_majorant_le (n := n) hw₁ (le_max_left _ _ : 2 ≤ L) hLU
    let M := (88 / 25 * Real.log 4) * (n : ℝ) * V * B ^ 3
    let E := 18 * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4
    have hM : 0 ≤ M := by dsimp only [M, B]; positivity
    have hStep : M * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) + E ≤
        M * (1 + (b - a) * Real.log (X : ℝ)) + E := by gcongr
    have hCalc := hNum n w U hn hw₁ hwX hw hU a b hab
    calc
      _ ≤ fiveAdjustedMajorant n w L U := five_band_weight_le_majorant hw₅ S hS
      _ ≤ M * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) + E := hFin
      _ ≤ M * (1 + (b - a) * Real.log (X : ℝ)) + E := hStep
      _ ≤ (3 * (88 / 25 * Real.log 4) * (b - a) + ε) *
          (X : ℝ) * V * Real.log (X : ℝ) ^ 4 := hCalc
      _ = _ := by ring
  · rw [five_power_band_empty hLU]
    have hDiff : 0 ≤ b - a := sub_nonneg.mpr hab
    change 0 ≤ ((264 / 25 * Real.log 4) * (b - a) + ε) *
      (X : ℝ) * V * Real.log (X : ℝ) ^ 4
    positivity

/-- Both branches are bounded relative to the same six-root product,
uniformly before the two band exponents and the target are selected. -/
theorem eventually_physical_adjusted_factor_band {β α ε : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hCut : α ≤ min (β / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, S ⊆ productSquarefreeAnchored X z n β →
          adjustedCompositeBandWeight S X a b ≤
            ((18264 / 25 * Real.log 4) * (b - a) + ε) * (X : ℝ) *
              commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  have hα₁ : α ≤ 1 := hCut.trans ((min_le_right ..).trans (by norm_num))
  filter_upwards [Chen39UniformFactorBand.eventually_physical_uniform_factor_band hβ hα hCut hExp (half_pos hε),
    eventually_five_power_band_le hα hα₁ hExp (half_pos hε),
    eventually_ge_atTop (120 : ℕ)] with X hPlain hFive hX n hn z w a b ha hab hb S hS
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hData (q : ℕ) (hq : q ∈ S) : CandidateData X n q w :=
    mem_candidate hX hβ hCut (hS hq)
  have hPlain' := hPlain n hn z a b ha hab hb (S.filter fun q => ¬5 ∣ q + 8)
    ((filter_subset _ _).trans hS)
  have hFive' := hFive n (by omega) hHi a b hab hb S hData
  rw [adjusted_band_eq_nonfive_add_five]
  exact (add_le_add hPlain' hFive').trans_eq (by ring)

/-- The candidate family used by the corrected true mass has the old
physical support at any smaller positive clean scale. -/
theorem squarefree_fixedPower_subset_anchored {X n : ℕ} {β γ : ℝ}
    (hX : 1 ≤ X) (hβ : 0 ≤ β) (hβγ : β ≤ γ) :
    squarefreeFixedPowerRight X n γ ⊆ productSquarefreeAnchored X (powerFloor X β) n β := by
  intro q hq
  obtain ⟨hFixed, hProduct⟩ := mem_filter.mp hq
  obtain ⟨hSix, hEight⟩ := Chen39FiveAdjustedWeight.sq_parts hProduct
  have hDiv : ChenAllResidueRows.stripFive (q + 8) ∣ q + 8 := by
    unfold ChenAllResidueRows.stripFive
    split_ifs with hFive
    · exact Nat.div_dvd_of_dvd hFive
    · exact dvd_refl _
  have hAnchored := QuantRowsToJoint39Squarefree.fixed_mem_anchored hX hβ hβγ hFixed
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hAnchored, hSix, hEight.squarefree_of_dvd hDiv, hEight⟩, hProduct⟩

theorem eventually_fixedPower_adjusted_factor_band {γ α ε : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hCut : α ≤ min (γ / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, S ⊆ squarefreeFixedPowerRight X n γ →
          adjustedCompositeBandWeight S X a b ≤
            ((18264 / 25 * Real.log 4) * (b - a) + ε) * (X : ℝ) *
              commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  filter_upwards [eventually_physical_adjusted_factor_band hγ hα hCut hExp hε,
    eventually_ge_atTop (1 : ℕ)] with X hBand hX n hn w a b ha hab hb S hS
  exact hBand n hn (powerFloor X γ) a b ha hab hb S
    (hS.trans (squarefree_fixedPower_subset_anchored hX hγ.le le_rfl))

theorem fixedPower_minFac_above_cut {X n q : ℕ} {γ : ℝ}
    (hq : q ∈ squarefreeFixedPowerRight X n γ) :
    powerFloor X γ < (q + 6).minFac := by
  let Y := powerFloor X γ
  have hJoint : q ∈ jointRight (3 * X / 5) n Y Y := (mem_filter.mp hq).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hClean, _, _⟩ := mem_filter.mp hJoint
  have hr := Nat.minFac_prime (by omega : q + 6 ≠ 1)
  by_contra! hBound
  exact (show Clean Y (q + 6) from hClean) (q + 6).minFac (Nat.mem_primesLE.mpr ⟨hBound, hr⟩)
    (Nat.minFac_dvd _)

/-- In the corrected fixed-power family the two hard classes only pay
the fixed-five budget. The sixth form already avoids the prime five. -/
theorem eventually_fixedPower_hard_adjusted_factor_band {γ α ε : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hCut : α ≤ min (γ / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, S ⊆ squarefreeFixedPowerRight X n γ →
          adjustedCompositeBandWeight S X a b ≤
            ((264 / 25 * Real.log 4) * (b - a) + ε) * (X : ℝ) *
              commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  have hα₁ : α ≤ 1 := hCut.trans ((min_le_right ..).trans (by norm_num))
  have hαβ : α ≤ γ := (hCut.trans (min_le_left ..)).trans (by linarith only [hγ])
  have hW := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_five_power_band_le hα hα₁ hExp hε,
    hW.eventually_ge_atTop (5 : ℝ), eventually_ge_atTop (120 : ℕ)]
    with X hBand hFloor hX n hn hn5 w a b _ha hab hb S hS
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hXN : X ≤ n := by omega
  have hw₅ : 5 ≤ w := Nat.le_floor hFloor
  have hwY : w ≤ powerFloor X γ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hαβ)
  have hSub : S ⊆ productSquarefreeAnchored X (powerFloor X γ) n γ :=
    hS.trans (squarefree_fixedPower_subset_anchored (by omega) hγ.le le_rfl)
  have hData (q : ℕ) (hq : q ∈ S) : CandidateData X n q w := mem_candidate hX hγ hCut (hSub hq)
  have hEmpty : S.filter (fun q => ¬5 ∣ q + 8) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqS, hNoFive⟩ := mem_filter.mp hq
    have hSixNo : ¬5 ∣ q + 6 := by
      intro hFive
      have hr := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hFive
      exact (not_le_of_gt (fixedPower_minFac_above_cut (hS hqS))) (hr.trans (hw₅.trans hwY))
    have h := hData q hqS
    have hFiveMem : 5 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw₅, by decide⟩
    obtain ⟨hp, hp₂, hq₀, hq₂⟩ := h.anchor_clean
    exact hNoFive (ChenForcedFiveLambdaTwo.forced_five_of_clean_neighbours
      (Nat.sub_add_cancel h.le_target) hn5 (hp 5 hFiveMem) (hp₂ 5 hFiveMem)
      (hq₀ 5 hFiveMem) (hq₂ 5 hFiveMem) hSixNo)
  rw [adjusted_band_eq_nonfive_add_five, hEmpty]
  simpa [Chen39UniformFactorBand.bandCompositeWeight] using hBand n hXN hHi a b hab hb S hData

#print axioms eventually_physical_adjusted_factor_band
#print axioms eventually_fixedPower_adjusted_factor_band
#print axioms eventually_fixedPower_hard_adjusted_factor_band

end Chen39AdjustedFactorBand
