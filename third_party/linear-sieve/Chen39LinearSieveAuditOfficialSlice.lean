import Conjectures.Goldbach.RoughFifthMass

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

-- TH8000Amplitude
section

/-!
Adapted to the project toolchain from subfish-zhou/goldbach-lean commit
9d4c3a4010d42aedd9e7231bf94386019cfffccc, Apache License 2.0, including
the contributions of Nous Research. The two source modules are
SuzukiUpperSourcePairingWindowTail and SuzukiUpperSourcePTail. The base
sieve development is reused from goldbach-proofs PR 3771.
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval

noncomputable section

theorem suzukiUpperSourcePairingWindowTail_of_sourceTail
    (hP : SuzukiUpperSourcePTail) :
    SuzukiUpperSourcePairingWindowTail := by
  unfold SuzukiUpperSourcePTail at hP
  have hp : SuzukiStandardUpperAdjointScaledTail :=
    suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  unfold SuzukiUpperSourcePairingWindowTail
  rw [Metric.tendsto_atTop] at hP hp ⊢
  intro ε hε
  obtain ⟨NP, hNP⟩ := hP 1 zero_lt_one
  obtain ⟨Np, hNp⟩ := hp 1 zero_lt_one
  refine ⟨max (max (NP + 1) Np) (max 2 (7 / ε)), ?_⟩
  intro s hs
  have hsNP : NP + 1 ≤ s :=
    le_trans (le_max_left (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hsNp : Np ≤ s :=
    le_trans (le_max_right (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hs2 : 2 ≤ s :=
    le_trans (le_max_left 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    have heps : 6 / s ≤ 6 / (7 / ε) := by
      gcongr
      exact le_trans (le_max_right 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
    have hcalc : 6 / (7 / ε) < ε := by
      field_simp
      nlinarith
    exact heps.trans_lt hcalc
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htNP : NP ≤ t := by linarith [hsNP, ht.1]
    have htNp : Np ≤ t + 1 := hsNp.trans htS
    have hPb := hNP t htNP
    have hpb := hNp (t + 1) htNp
    rw [Real.dist_eq] at hPb hpb
    have hPnorm : ‖suzukiUpperSourceP t‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      have : |suzukiUpperSourceP t| < 3 := by
        rw [abs_sub_lt_iff] at hPb
        rw [abs_lt]
        constructor <;> linarith [hPb.1, hPb.2]
      exact this.le
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      have : |(t + 1) * suzukiStandardUpperAdjoint (t + 1)| < 2 := by
        rw [abs_sub_lt_iff] at hpb
        rw [abs_lt]
        constructor <;> linarith [hpb.1, hpb.2]
      exact this.le
    have htpos : 0 < t + 1 := hspos.trans_le htS
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by
          field_simp]
    rw [norm_mul, norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos htpos]
    calc
      ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ /
            (t + 1) * ‖suzukiUpperSourceP t‖
          ≤ 2 / (t + 1) * 3 := by gcongr
      _ ≤ 2 / s * 3 := by gcongr
      _ = 6 / s := by ring

end
end MathlibNt.SieveTheory

namespace MathlibNt.SieveTheory

open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem tendsto_suzukiProposition118SourceQ_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQ atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ :=
    suzukiProposition118SourceQ_eventually_le_mul_exp hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa [mul_assoc] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D

theorem tendsto_suzukiProposition118Source_parity_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceTPlus atTop (𝓝 0) ∧
      Tendsto suzukiProposition118SourceTMinus atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceTPlus s ∧
        0 ≤ suzukiProposition118SourceTMinus s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact ⟨tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith)),
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)⟩
  have hbound : ∀ᶠ s : ℝ in atTop,
      suzukiProposition118SourceTPlus s ≤ suzukiProposition118SourceQ s ∧
        suzukiProposition118SourceTMinus s ≤ suzukiProposition118SourceQ s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hnonneg] with s hs hsign
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hs)]
    exact ⟨le_add_of_nonneg_right hsign.2, le_add_of_nonneg_left hsign.1⟩
  have hQ := tendsto_suzukiProposition118SourceQ_zero hH
  exact ⟨squeeze_zero' (hnonneg.mono fun _ hs => hs.1)
      (hbound.mono fun _ hs => hs.1) hQ,
    squeeze_zero' (hnonneg.mono fun _ hs => hs.2)
      (hbound.mono fun _ hs => hs.2) hQ⟩

private theorem suzukiUpperSourceP_eq_series
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [suzukiUpperSourceP_of_le_two (by norm_num),
      suzukiProposition118SourceTMinus_at_two_eq_one hH]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (2 : ℝ)) (by norm_num) (by norm_num)
    field_simp
    linarith
  · rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

private theorem suzukiUpperSourceParity_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y ∧
      IntervalIntegrable (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
  have hQ := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (by linarith : 2 ≤ x) hxy
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hr := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    apply (hr.comp (continuousOn_id.sub continuousOn_const) ?_).congr
      (fun t _ => (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm)
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    rw [Set.mem_uIoc] at ht
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2)))
    dsimp
    rcases ht with ht | ht <;> linarith
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hmmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTMinus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  constructor
  · apply hQ.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  · apply hQ.mono_fun hmmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith

private theorem suzukiUpperSourceP_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  have hc : ContinuousOn
      (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1)) (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
  apply hc.intervalIntegrable.congr
  intro t ht
  rw [uIoc_of_le hxy] at ht
  change suzukiLowerSieveAmplitude / (t - 1) = suzukiUpperSourceP (t - 1)
  rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]

private theorem suzukiUpperSourceP_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx3 hxy with ⟨hp, hm⟩
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume x y :=
      intervalIntegrable_const
    apply (hc.add hp).sub hm |>.congr
    intro t ht
    rw [uIoc_of_le hxy] at ht
    change 2 + suzukiProposition118SourceTPlus (t - 1) -
      suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
    rw [suzukiUpperSourceP_eq_series hH (by linarith [hx3, ht.1] : 2 ≤ t - 1)]
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl).trans
      (by
        rcases suzukiUpperSourceParity_shift_intervalIntegrable hH le_rfl h3y with ⟨hp, hm⟩
        apply (intervalIntegrable_const.add hp).sub hm |>.congr
        intro t ht
        rw [uIoc_of_le h3y] at ht
        change 2 + suzukiProposition118SourceTPlus (t - 1) -
          suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
        rw [suzukiUpperSourceP_eq_series hH (by linarith [ht.1] : 2 ≤ t - 1)])

private theorem suzukiUpperSourceP_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hplusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    have hc : ContinuousOn
        (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1) - 1) (Set.uIcc x y) := by
      apply (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).sub
        continuousOn_const
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
    apply hc.intervalIntegrable.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    have hone : (∫ _t in x..y, (1 : ℝ)) = y - x := by simp
    rw [← hone, ← intervalIntegral.integral_add intervalIntegrable_const hplusInt]
    apply intervalIntegral.integral_congr_ae
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hweighted (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
      s * suzukiUpperSourceP s =
        suzukiLowerSieveAmplitude + s -
          s * suzukiProposition118SourceTMinus s := by
    rw [suzukiUpperSourceP_eq_series hH hs2]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (by linarith : 1 < s) hs3
    linarith
  rw [hweighted y (hx.trans hxy) hy, hweighted x hx (hxy.trans hy), hIntegral]
  linarith

private theorem suzukiUpperSourceP_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx hxy with ⟨hpint, hmint⟩
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        2 * (y - x) +
          (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
          ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
    have htwo : (∫ _t in x..y, (2 : ℝ)) = 2 * (y - x) := by simp; ring
    calc
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
          ∫ t in x..y, (2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hxy] at ht
        change suzukiUpperSourceP (t - 1) =
          2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)
        rw [suzukiUpperSourceP_eq_series hH
          (by linarith [hx, ht.1] : 2 ≤ t - 1)]
      _ = (∫ _t in x..y, (2 : ℝ)) +
            (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
            ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hpint) hmint,
          intervalIntegral.integral_add intervalIntegrable_const hpint]
      _ = _ := by rw [htwo]
  rw [suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ y),
    suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ x), hIntegral]
  linarith

theorem suzukiUpperSourceP_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact suzukiUpperSourceP_weighted_sub_of_three_le hH hx3 hxy
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    have hlo := suzukiUpperSourceP_weighted_sub_of_le_three hH hx hx3' le_rfl
    have hhi := suzukiUpperSourceP_weighted_sub_of_three_le hH le_rfl h3y
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl)
      (suzukiUpperSourceP_shift_intervalIntegrable hH (by norm_num) h3y)
    linarith

private theorem weighted_source_continuous {A : ℝ → ℝ} {M : ℝ} (hM : 2 ≤ M)
    (hf : IntervalIntegrable (fun t => A (t-1)) volume 2 M)
    (hD : ∀ s ∈ Icc 2 M, s*A s - 2*A 2 = ∫ t in (2:ℝ)..s, A (t-1)) :
    ContinuousOn (fun s => s*A s) (Icc 2 M) := by
  let f : ℝ → ℝ := fun t => A (t-1)
  have hprim : ContinuousOn (fun s : ℝ => ∫ t in Ioc 2 s, f t) (Icc 2 M) :=
    intervalIntegral.continuousOn_primitive ((intervalIntegrable_iff_integrableOn_Icc_of_le hM).1 hf)
  have hc : ContinuousOn (fun s : ℝ => 2*A 2 + ∫ t in Ioc 2 s, f t) (Icc 2 M) :=
    continuousOn_const.add hprim
  apply hc.congr
  intro s hs
  have hd := hD s hs
  rw [intervalIntegral.integral_of_le hs.1] at hd
  change s * A s = 2 * A 2 + ∫ t in Ioc 2 s, A (t-1)
  linarith only [hd]

private theorem continuousOn_weighted_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn (fun s => s * suzukiUpperSourceP s) (Icc 2 M) := by
  apply weighted_source_continuous (A := suzukiUpperSourceP) hM
  · exact suzukiUpperSourceP_shift_intervalIntegrable hH (x := 2) (y := M) le_rfl hM
  · intro s hs
    exact suzukiUpperSourceP_weighted_sub hH (x := 2) (y := s) le_rfl hs.1

private theorem continuousOn_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) := by
  intro s hs
  change 1 ≤ s at hs
  rcases lt_trichotomy s 2 with hs2 | rfl | hs2
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) s :=
      continuousAt_const.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hr.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hs2)] with u hu
      rw [suzukiUpperSourceP_of_le_two hu.le]
    · rw [suzukiUpperSourceP_of_le_two hs2.le]
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) 2 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have hlo : ContinuousWithinAt suzukiUpperSourceP (Iic (2 : ℝ)) 2 := by
      apply hr.continuousWithinAt.congr
      · intro u hu
        exact suzukiUpperSourceP_of_le_two hu
      · exact suzukiUpperSourceP_of_le_two le_rfl
    have hW := continuousOn_weighted_suzukiUpperSourceP hH
      (M := (3 : ℝ)) (by norm_num)
    have hWsmall : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Icc (2 : ℝ) 3) 2 :=
      hW.continuousWithinAt ⟨le_rfl, by norm_num⟩
    have hsets : Icc (2 : ℝ) 3 =ᶠ[𝓝 (2 : ℝ)] Ici 2 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)] with u hu
      change (2 ≤ u ∧ u ≤ 3) ↔ 2 ≤ u
      exact ⟨fun h => h.1, fun h => ⟨h, hu.le⟩⟩
    have hWright : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Ici (2 : ℝ)) 2 :=
      hWsmall.congr_set hsets
    have hdiv := hWright.div continuousWithinAt_id (by norm_num : (2 : ℝ) ≠ 0)
    have hhi : ContinuousWithinAt suzukiUpperSourceP (Ici (2 : ℝ)) 2 := by
      apply hdiv.congr
      · intro u hu
        change 2 ≤ u at hu
        change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
        field_simp [ne_of_gt (by linarith : 0 < u)]
      · norm_num
    have hall := hlo.union hhi
    have hat : ContinuousAt suzukiUpperSourceP 2 := by
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using hall
    exact hat.continuousWithinAt
  · have hW := continuousOn_weighted_suzukiUpperSourceP hH
      (M := s + 1) (by linarith)
    have hWat := hW.continuousAt (Icc_mem_nhds hs2 (by linarith : s < s + 1))
    have hdiv := hWat.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hdiv.continuousWithinAt.congr
    · intro u hu
      change 1 ≤ u at hu
      change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
      field_simp [ne_of_gt (by linarith : 0 < u)]
    · change suzukiUpperSourceP s = (s * suzukiUpperSourceP s) / s
      field_simp [ne_of_gt (by linarith : 0 < s)]

theorem suzukiUpperSourceP_integralDDE_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePIntegralDDE :=
  ⟨continuousOn_suzukiUpperSourceP hH,
    fun _ _ hx hxy => suzukiUpperSourceP_weighted_sub hH hx hxy⟩

theorem suzukiUpperSourceP_tail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePTail := by
  rcases tendsto_suzukiProposition118Source_parity_zero hH with ⟨hp, hm⟩
  unfold SuzukiUpperSourcePTail
  have htail : Tendsto (fun s : ℝ =>
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add hp |>.sub hm
  apply htail.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
  rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

theorem suzukiUpperSourcePairingWindowTail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePairingWindowTail :=
  suzukiUpperSourcePairingWindowTail_of_sourceTail
    (suzukiUpperSourceP_tail_of_sourceContract hH)

theorem suzukiUpperSourcePairing_eq_two_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  apply suzukiUpperSourcePairing_eq_two
    (suzukiUpperSourceP_integralDDE_of_sourceContract hH)
  · intro u hu
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith)
  · exact suzukiUpperSourceP_tail_of_sourceContract hH
  · exact suzukiStandardUpperAdjoint_scaledTail
  · exact suzukiUpperSourcePairingWindowTail_of_sourceContract hH
  · exact hs

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  have hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt suzukiStandardUpperAdjoint
        (-suzukiStandardUpperAdjoint (t + 1) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith [ht.1])
  have hpOn : ContinuousOn suzukiStandardUpperAdjoint (Ici (2 : ℝ)) := by
    intro t ht
    change 2 ≤ t at ht
    exact (suzukiStandardUpperAdjoint_hasDerivAt_dde
      (by linarith : 0 < t)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        simp only [Set.mem_Ici]
        linarith [ht.1])
    · exact continuousOn_id
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
  exact suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    hp hint (suzukiUpperSourcePairing_eq_two_of_sourceContract hH (by norm_num))
    suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional

end MathlibNt.SieveTheory

namespace TH8000Amplitude
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
theorem at_four :
    suzukiContinuousLowerFactor 4 = Real.exp Real.eulerMascheroniConstant / 2 * Real.log 3 := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num),
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]
  norm_num
  ring

open Filter MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

theorem lower_at_four {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ)^(1/4:ℝ)⌉₊ →
      let z := ⌈(D : ℝ)^(1/4:ℝ)⌉₊
      (Real.exp Real.eulerMascheroniConstant / 2 * Real.log 3 - ε) *
          suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 4 (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := 4)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) (by norm_num) ε hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D:ℝ)^(1/4:ℝ)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ 4 (by norm_num) (hσ (D : ℝ) hDσ) hz
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor 4 - _) ≤ _ at hmain
  rw [at_four] at hmain
  change (_ - ε) * suzukiVProduct S (z : ℝ) ≤ _
  rw [mul_comm (_ - ε)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (suzukiVProduct_pos S (z : ℝ)).le) hmain
  exact sub_le_sub_left herror.le _

end TH8000Amplitude

end

-- TH8000UpperSource
section

/- Finite upper Rosser identities and the all-depth upper density comparison,
from subfish-zhou/goldbach-lean at 9d4c3a4010d42aedd9e7231bf94386019cfffccc,
Apache License 2.0. This extracts the first-interval case needed at parameter two. -/

section
open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q *
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) k

private theorem upper_ceilDiv_ceilDiv_eq
    {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  exact MathlibNt.SieveTheory.ceilDiv_ceilDiv_eq ha hb

private theorem upperSuzukiUnnormalizedLayer_succ
    (S : BoundingSieve) (D z k : ℕ) :
    upperSuzukiUnnormalizedLayer S D z (k + 1) =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
          S.nu p₁ * upperSuzukiUnnormalizedLayer S
            (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
  classical
  let Z := suzukiSupportedBelow S z
  unfold upperSuzukiUnnormalizedLayer
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1)) = _
  have hexpand (q : ℕ) (hq : q ∈ Z) :
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1) =
        ∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k := by
    apply upperRosserBoundaryChainsFixedDepthDensity_succ S.nu
    · simp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    · intro p hp
      exact Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.le
  have hrewrite :
      (∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          upperRosserBoundaryChainsFixedDepthDensity S.nu D q
            (Z.filter (fun p => q < p)) (k + 1)) =
      ∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ p₀ ∈ Z.filter (fun p => q < p),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu p₀ * S.nu p₁ *
                upperRosserBoundaryChainsFixedDepthDensity S.nu
                  (D ⌈/⌉ (p₀ * p₁)) q
                  ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hexpand q hq]
  rw [hrewrite]
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        (∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k)) = _
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ p₀ ∈ Z,
          ∑ q ∈ Z.filter (fun q => q < p₀),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_comm'
          intro q p₀
          simp only [Finset.mem_filter]
          tauto
    _ = ∑ p₀ ∈ Z,
          ∑ p₁ ∈ Z.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            ∑ q ∈ Z.filter (fun q => q < p₁),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_comm'
          intro q p₁
          constructor
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            have hp₁base := Finset.mem_filter.mp hp₁'.1
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hp₁base.2⟩,
              Finset.mem_filter.mpr ⟨hp₁base.1, hp₁'.2⟩⟩
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hq'.2.trans hp₁'.2.1⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hp₁'.1, hq'.2⟩, hp₁'.2⟩⟩
    _ = ∑ p₀ ∈ Z.filter (fun p => p ^ 3 < D),
          S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
            S.nu p₁ *
              (∑ q ∈ suzukiSupportedBelow S p₁,
                S.nu q * sourceDiscreteEuler S q *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((suzukiSupportedBelow S p₁).filter (fun p => q < p)) k) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
          by_cases hcut : p₀ ^ 3 < D
          · rw [ite_eq_left hcut]
            apply Finset.sum_congr
            · ext p₁
              simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, _⟩
                exact ⟨hp₁S, hp₁p₀⟩
              · rintro ⟨hp₁S, hp₁p₀⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩,
                  hp₁p₀, hcut⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
              have hp₁z : p₁ < z := hp₁p₀.trans hp₀z
              apply Finset.sum_congr
              · ext q
                simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
                · rintro ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩,
                    hqp₁⟩
              · intro q hq
                have hcarrier :
                    (Z.filter (fun p => q < p)).filter (fun p => p < p₁) =
                      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
                  ext p
                  simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
                    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
                  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
                    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
                rw [hcarrier]
                ring
          · rw [ite_eq_right hcut]
            apply Finset.sum_eq_zero
            intro p₁ hp₁
            exact False.elim (hcut (Finset.mem_filter.mp hp₁).2.2)
    _ = _ := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          rfl

theorem suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hD : 1 < D) :
    suzukiSourceV S (2 * k + 1) D z =
      upperSuzukiUnnormalizedLayer S D z k := by
  induction k generalizing D z with
  | zero =>
      classical
      rw [show 2 * 0 + 1 = 1 by omega, suzukiSourceV_one]
      change (∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
          S.nu q * sourceDiscreteEuler S q) =
        ∑ q ∈ suzukiSupportedBelow S z,
          S.nu q * sourceDiscreteEuler S q *
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              ((suzukiSupportedBelow S z).filter (fun p => q < p)) 0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hqprime : q.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [upperRosserBoundaryChainsFixedDepthDensity_zero S.nu hD
        (by simp) hqprime]
      · by_cases hcube : D ≤ q ^ 3 <;> simp [hcube]
      · intro p hp
        exact (Finset.mem_filter.mp hp).2.le
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
        suzukiSourceV_odd_succ_eq_upper_only S (by omega)
          (show Odd (2 * k + 3) from ⟨k + 1, by omega⟩)]
      rw [upperSuzukiUnnormalizedLayer_succ]
      apply Finset.sum_congr rfl
      intro p₀ hp₀
      apply congrArg (fun x : ℝ => S.nu p₀ * x)
      rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
        (by
          intro hodd
          exact (Nat.not_odd_iff_even.mpr
            (show Even (2 * k + 2) from ⟨k + 1, by omega⟩) hodd).elim)]
      apply Finset.sum_congr rfl
      intro p₁ hp₁
      have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).pos
      have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp₁).1
      have hDres : 1 < (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
        have hcut : p₀ ^ 3 < D := (Finset.mem_filter.mp hp₀).2
        have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
        have hle : p₀ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
          by_contra hn
          have hc : (D ⌈/⌉ p₀) ⌈/⌉ p₁ < p₀ := Nat.lt_of_not_ge hn
          have hmul₁ := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hc.le
          have hmul₀ := (ceilDiv_le_iff_le_mul hp₀pos).1 hmul₁
          have hp₁le : p₁ ≤ p₀ := hp₁p₀.le
          nlinarith [hp₁prime.two_le]
        exact hp₁prime.one_lt.trans_le (hp₁p₀.le.trans hle)
      rw [ih ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hDres,
        upper_ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]

theorem suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hD : 1 < D) :
    suzukiActualT S (2 * m + 1) D z =
      ∑ k ∈ Finset.range (m + 1), upperSuzukiUnnormalizedLayer S D z k := by
  induction m with
  | zero =>
      rw [show 2 * 0 + 1 = 1 by omega, suzukiActualT_one,
        suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z 0 hD]
      simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        suzukiActualT_add_two]
      have hlayer : suzukiSourceV S (2 * m + 1 + 2) D z =
          upperSuzukiUnnormalizedLayer S D z (m + 1) := by
        simpa only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using
          suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z (m + 1) hD
      rw [hlayer, ih]
      simpa only [add_comm] using (Finset.sum_range_succ
        (fun k => upperSuzukiUnnormalizedLayer S D z k) (m + 1)).symm

end MathlibNt.SieveTheory
end

section
open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def UpperRosserSuzukiExactBridge : Prop :=
  ∀ (S : BoundingSieve) (D z : ℕ),
    1 < D →
    (∀ p ∈ S.prodPrimes.primeFactors, p < D) →
    (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z

private theorem upper_euler_factor_ne_zero
    (S : BoundingSieve) {p : ℕ} (hp : p ∈ S.prodPrimes.primeFactors) :
    1 - S.nu p ≠ 0 := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes :=
    (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
  exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv))

private theorem upper_euler_product_split_at
    (S : BoundingSieve) {q : ℕ} (hq : q ∈ S.prodPrimes.primeFactors) :
    (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      sourceDiscreteEuler S q * (1 - S.nu q) *
        ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
          (1 - S.nu p) := by
  classical
  let P := S.prodPrimes.primeFactors
  let L := P.filter (fun p => p < q)
  let U := P.filter (fun p => q < p)
  have hrest : P.filter (fun p => ¬p < q) = insert q U := by
    ext p
    simp only [P, U, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hpP, hpq⟩
      by_cases hpqeq : p = q
      · exact Or.inl hpqeq
      · exact Or.inr ⟨hpP,
          Nat.lt_of_le_of_ne (Nat.le_of_not_gt hpq) (fun h => hpqeq h.symm)⟩
    · rintro (rfl | ⟨hpP, hqp⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hpP, by omega⟩
  have hqU : q ∉ U := by simp [U]
  calc
    (∏ p ∈ P, (1 - S.nu p)) =
        (∏ p ∈ L, (1 - S.nu p)) *
          ∏ p ∈ P.filter (fun p => ¬p < q), (1 - S.nu p) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p < q)
        (fun p => 1 - S.nu p)).symm
    _ = (∏ p ∈ L, (1 - S.nu p)) *
          ((1 - S.nu q) * ∏ p ∈ U, (1 - S.nu p)) := by
      rw [hrest, Finset.prod_insert hqU]
    _ = sourceDiscreteEuler S q * (1 - S.nu q) *
          ∏ p ∈ P.filter (fun p => q < p), (1 - S.nu p) := by
      unfold sourceDiscreteEuler suzukiSupportedBelow
      ring

private theorem upper_relative_depth_mul_fullEuler
    (S : BoundingSieve) {D q k : ℕ}
    (hq : q ∈ S.prodPrimes.primeFactors) :
    (S.nu q / (1 - S.nu q)) *
        upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k *
        (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  have hqfactor : 1 - S.nu q ≠ 0 := upper_euler_factor_ne_zero S hq
  have htailfactor :
      (∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
        (1 - S.nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact upper_euler_factor_ne_zero S (Finset.mem_filter.mp hp).1
  unfold upperRosserBoundaryChainsFixedDepthRelativeDensity
  rw [upper_euler_product_split_at S hq]
  field_simp [hqfactor, htailfactor]

private theorem upper_boundary_depth_sum_extend_to_support
    (S : BoundingSieve) (D q : ℕ) :
    (∑ k ∈ Finset.range
        ((S.prodPrimes.primeFactors.filter (fun p => q < p)).card + 1),
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        (S.prodPrimes.primeFactors.filter (fun p => q < p)) k) =
      ∑ k ∈ Finset.range (S.prodPrimes.primeFactors.card + 1),
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.add_le_add_right
      (Finset.card_le_card (Finset.filter_subset (fun p => q < p)
        S.prodPrimes.primeFactors)) 1
  · intro k hkBig hkSmall
    apply upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    simp only [Finset.mem_range] at hkBig hkSmall
    omega

theorem mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    (S : BoundingSieve) (D z : ℕ) (hD : 1 < D)
    (hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z := by
  classical
  let P := S.prodPrimes.primeFactors
  let V := ∏ p ∈ P, (1 - S.nu p)
  have hprime : ∀ p ∈ P, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactor : ∀ p ∈ P, 1 - S.nu p ≠ 0 :=
    fun _ hp => upper_euler_factor_ne_zero S hp
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor
  have hratio :=
    LinearSieve.upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
      S.nu P hD hprime hlevel hfactor
  have hterm (q : ℕ) (hq : q ∈ P) :
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
    calc
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            (S.nu q / (1 - S.nu q)) *
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k * V := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            S.nu q * sourceDiscreteEuler S q *
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
            apply Finset.sum_congr rfl
            intro k hk
            exact upper_relative_depth_mul_fullEuler S hq
      _ = S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
            rw [← Finset.mul_sum,
              upper_boundary_depth_sum_extend_to_support S D q]
  have hdensity :
      LinearSieve.upperRosserSetDensitySum S.nu D P =
        V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
    calc
      LinearSieve.upperRosserSetDensitySum S.nu D P =
          (LinearSieve.upperRosserSetDensitySum S.nu D P / V) * V :=
        (div_mul_cancel₀ _ hV).symm
      _ = (1 + ∑ q ∈ P,
          (S.nu q / (1 - S.nu q)) *
            ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k) * V := by rw [hratio]
      _ = V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        exact hterm q hq
  have hsupport : suzukiSupportedBelow S z = P := by
    ext p
    simp only [suzukiSupportedBelow, P, Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · exact fun hp => ⟨hp, hz p hp⟩
  have hboundary :
      (∑ q ∈ P,
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k) =
        ∑ k ∈ Finset.range (P.card + 1),
          upperSuzukiUnnormalizedLayer S D z k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    unfold upperSuzukiUnnormalizedLayer
    rw [hsupport]
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum]
  change LinearSieve.upperRosserSetDensitySum S.nu D P = _
  rw [hdensity, hboundary,
    ← suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
      S D z P.card hD]
  simp [P, V, AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]

theorem upperRosserSuzukiExactBridge : UpperRosserSuzukiExactBridge := by
  intro S D z hD hlevel hz
  exact (mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    S D z hD hlevel hz).le

end MathlibNt.SieveTheory
end

section
open Set Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

theorem errorEnvelope_odd_le_sixteen_on_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {N : ℕ} (hN : Odd N) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 4 ^ d ≤ Real.log D)
    (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    errorEnvelope H N D d s ≤ 16 := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsd : s ^ d ≤ (4 : ℝ) ^ d :=
    Real.rpow_le_rpow hs0 (by linarith) hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 16 := by
    calc
      (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
      _ = 16 := by norm_num
  have hweighted_nonneg : 0 ≤ weightedHat H .plus s := by
    unfold weightedHat
    exact mul_nonneg (sq_nonneg s) (hH.positive .plus s (by linarith)).le
  have hweighted : weightedHat H .plus s ≤ 1 := by
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s (by linarith) (by norm_num; linarith)]
      norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti : AntitoneOn (weightedHat H .plus) (Icc (3 : ℝ) s) :=
        weightedHat_antitoneOn_Icc_closed hH .plus (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
  have hT : 0 ≤ H.Tplus s := by
    exact (hH.positive .plus s (by linarith)).le
  have hsT : s * H.Tplus s ≤ 1 := by
    have hw : s ^ 2 * H.Tplus s ≤ 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    nlinarith
  rw [errorEnvelope_odd hN]
  calc
    (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s =
        (1 + s ^ d / Real.log D) ^ s * (s * H.Tplus s) := by ring
    _ ≤ 16 * 1 := mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)
    _ = 16 := by norm_num

theorem eventually_all_odd_depth_suzuki_error_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d Δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ N : ℕ, Odd N → ∀ s : ℝ,
      3 / 2 ≤ s → s ≤ 4 →
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 16
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-Δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-Δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul hdecay)
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (4 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with D hsmallD hlogD hD
  intro N hN s hslo hshi
  have hE := errorEnvelope_odd_le_sixteen_on_upper_window H hH hN hd hD hlogD hslo hshi
  have hE0 : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N) s (by linarith)).le
  have hlog0 : 0 ≤ Real.log D := (Real.log_pos hD).le
  have hdecay0 : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlog0 _
  constructor
  · positivity
  · calc
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ≤ A * (Real.log D) ^ (-Δ) := by
            apply mul_le_mul_of_nonneg_right _ hdecay0
            dsimp [A]
            exact mul_le_mul_of_nonneg_left hE
              (mul_nonneg hC (Real.exp_pos _).le)
      _ < ρ := hsmallD

theorem finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      ∑ k ∈ Finset.range (m + 1), suzukiLayer 1 2 (2 * k + 1) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m + 1)).filter (fun n => n % 2 = 1) =
        (Finset.range (m + 1)).image (fun k => 2 * k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnOdd⟩
      refine ⟨n / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [show (2 * m + 1) % 2 = 1 by omega]
  rw [← Finset.sum_filter, hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * a + 1 = 2 * b + 1 at hab
  omega

theorem finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (m : ℕ) {s : ℝ} (hs : 1 < s) :
    finiteSourceLayer 1 2 (2 * m + 1) s ≤
      suzukiContinuousUpperFactor s - 1 := by
  rw [finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers]
  unfold suzukiContinuousUpperFactor suzukiProposition118SourceTPlus
  have hsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH hs
  linarith [hsum.sum_le_tsum (Finset.range (m + 1))
    (fun k hk => suzukiLayer_one_two_odd_nonneg hs k)]

theorem upperRosserDensity_at_natCeil_of_allDepth
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s) (_hshi : s ≤ 4)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

theorem exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D → ∀ s : ℝ,
              3 / 2 ≤ s → s ≤ 4 → s ≤ sourceSigma (D : ℝ) d →
              2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
              (∀ p ∈ S.prodPrimes.primeFactors,
                p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
              S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
                AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
                  (suzukiContinuousUpperFactor s +
                    C * Real.exp (Real.sqrt K) *
                      errorEnvelope H
                        (2 * S.prodPrimes.primeFactors.card + 1)
                        (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hdepth⟩ := hall C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC, ?_⟩
  intro S K hK hlocal D hD s hslo hshi hsSigma hz2 hcut
  exact upperRosserDensity_at_natCeil_of_allDepth H hH S
    (hdepth S K hK hlocal) D s hD hslo hshi hsSigma hz2 hcut

end
end MathlibNt.SieveTheory
end

end

-- TH8000UpperTwo
section

namespace CentralUpperSieve
open Filter MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem at_two : suzukiContinuousUpperFactor 2 = Real.exp Real.eulerMascheroniConstant := by
  have hs := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract
    (by norm_num : (1:ℝ)<2) (by norm_num : (2:ℝ)≤3)
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract] at hs
  unfold suzukiContinuousUpperFactor
  linarith

theorem upper_at_two {K ε : ℝ} (hK : 2≤K) (hε : 0<ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀≤D → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      let z := ⌈(D:ℝ)^(1/2:ℝ)⌉₊
      2≤z → (∀ p ∈ S.prodPrimes.primeFactors, p<z) →
      S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        (Real.exp Real.eulerMascheroniConstant + ε)*suzukiVProduct S (z:ℝ) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁,_,h⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,h⟩ := h C₁ le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 2 (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.1 (eventually_all_odd_depth_suzuki_error_upper_window
    jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
    (C:=C) (K:=K) (d:=16) (Δ:=1/2) (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊),?_⟩
  intro D hD S hlocal z hz hcut
  have hD2 : 2≤D := by omega
  have hDσ : Dσ ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hDE : DE ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hmain := h S K hK hlocal D hD2 2 (by norm_num) (by norm_num)
    (hσ (D:ℝ) hDσ) hz hcut
  have he := (hE _ hDE _ (show Odd (2*S.prodPrimes.primeFactors.card+1)
    from ⟨_,rfl⟩) 2 (by norm_num) (by norm_num)).2
  rw [at_two] at hmain
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z:=(z:ℝ)) (fun p hp => by exact_mod_cast hcut p hp)
  rw [← hprod] at hmain
  exact hmain.trans (by
    rw [mul_comm (Real.exp _ + ε)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he.le) (suzukiVProduct_pos _ _).le)

end CentralUpperSieve

end

#print axioms TH8000Amplitude.lower_at_four
#print axioms CentralUpperSieve.upper_at_two


section

open Finset Real
open scoped BigOperators Classical

namespace GoldbachFixedLinearSieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve

def rowModuli (S : BoundingSieve) (D : ℕ) : Finset ℕ :=
  S.prodPrimes.divisors.filter (fun d => d < D)

noncomputable def volume (S : BoundingSieve) : ℝ :=
  sieveProductPrimeFactors S

def LowerAtFour : Prop :=
  ∀ (K ε : ℝ), 2 ≤ K → 0 < ε → ∃ Z : ℕ, ∀ z ≥ Z, ∀ S : BoundingSieve,
    (∀ p ∈ S.prodPrimes.primeFactors, p < z) → HasDimensionOneLocalProductBound S K →
    0 ≤ S.totalMass →
    S.totalMass * volume S * (Real.exp Real.eulerMascheroniConstant / 2 * Real.log 3 - ε) -
      (∑ d ∈ rowModuli S (z^4), |S.rem d|) ≤ S.siftedSum

def UpperAtTwo : Prop :=
  ∀ (K ε : ℝ), 2 ≤ K → 0 < ε → ∃ Z : ℕ, ∀ z ≥ Z, ∀ S : BoundingSieve,
    (∀ p ∈ S.prodPrimes.primeFactors, p < z) → HasDimensionOneLocalProductBound S K →
    0 ≤ S.totalMass → S.siftedSum ≤
    S.totalMass * volume S * (Real.exp Real.eulerMascheroniConstant + ε) +
      (∑ d ∈ rowModuli S (z^2), |S.rem d|)

end GoldbachFixedLinearSieve

end

section

open Finset Real
open scoped BigOperators Classical

namespace GoldbachFixedLinearSieve

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple

private theorem ceil_level_root (z v : ℕ) (hv : 0 < v) :
    ⌈((z^v : ℕ):ℝ) ^ (1/(v:ℝ))⌉₊ = z := by
  have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg z), mul_one_div_cancel hvR,
    Real.rpow_one, Nat.ceil_natCast]

private theorem err_sum_le (S : BoundingSieve) (D : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, |w d| ≤ 1) :
    (∑ d ∈ rowModuli S D, |w d| * |S.rem d|) ≤ ∑ d ∈ rowModuli S D, |S.rem d| := by
  exact sum_le_sum (fun d _ => mul_le_of_le_one_left (abs_nonneg _) (hw d))

theorem community_lower_at_four : LowerAtFour := by
  intro K ε hK hε
  obtain ⟨D₀,hD₀⟩ := TH8000Amplitude.lower_at_four hK hε
  refine ⟨max 2 D₀,?_⟩
  intro z hz S hs hlocal hmass
  have hz₂ : 2≤z := (le_max_left ..).trans hz
  have hzD : z≤z^4 := by
    simpa using Nat.pow_le_pow_right (by omega : 0<z) (show 1≤4 by decide)
  let w := lowerRosserWeight S.prodPrimes (z^4)
  have hc := ceil_level_root z 4 (by decide)
  norm_num only [Nat.cast_ofNat] at hc
  have hl := hD₀ (z^4) (((le_max_right ..).trans hz).trans hzD) S hlocal (by rw [hc]; exact hz₂)
  dsimp only at hl
  rw [hc,← mainSum_lowerRosserWeight_eq_suzukiLowerDensity_of_all_lt S (z^4) hs] at hl
  have hV : suzukiVProduct S (z:ℝ) = volume S :=
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hs p hp)
  rw [hV] at hl
  have hcert := lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
    (fun p hp => (hs p hp).trans_le hzD)
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) (z^4) w hcert
    (lowerRosserWeight_hasLowerLevelSupport _ _)
  have he := err_sum_le S (z^4) w (fun _ => abs_lowerRosserWeight_le_one ..)
  apply le_trans _ hfinite
  apply sub_le_sub _ he
  change _ ≤ S.totalMass * S.mainSum w
  simpa only [mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left hl hmass

theorem community_upper_at_two : UpperAtTwo := by
  intro K ε hK hε
  obtain ⟨D₀,hD₀⟩ := CentralUpperSieve.upper_at_two hK hε
  refine ⟨max 2 D₀,?_⟩
  intro z hz S hs hlocal hmass
  have hz₂ : 2≤z := (le_max_left ..).trans hz
  have hzD : z≤z^2 := by
    simpa using Nat.pow_le_pow_right (by omega : 0<z) (show 1≤2 by decide)
  have hc := ceil_level_root z 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hc
  have hu := hD₀ (z^2) (((le_max_right ..).trans hz).trans hzD) S hlocal
  dsimp only at hu
  rw [hc] at hu
  have hm := hu hz₂ hs
  have hV : suzukiVProduct S (z:ℝ) = volume S :=
    suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (fun p hp => by exact_mod_cast hs p hp)
  rw [hV] at hm
  have hcert := upperRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_ne_zero
    (by omega : 1<z^2) (fun p hp => (hs p hp).trans_le hzD)
  have hfinite := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S:=S) (z^2) hcert
  have he := err_sum_le S (z^2) (upperRosserWeight S.prodPrimes (z^2))
    (fun _ => abs_upperRosserWeight_le_one ..)
  apply hfinite.trans
  apply add_le_add _ he
  simpa only [mul_left_comm,mul_comm,mul_assoc] using mul_le_mul_of_nonneg_left hm hmass

end GoldbachFixedLinearSieve
end

#print axioms GoldbachFixedLinearSieve.community_lower_at_four
#print axioms GoldbachFixedLinearSieve.community_upper_at_two
