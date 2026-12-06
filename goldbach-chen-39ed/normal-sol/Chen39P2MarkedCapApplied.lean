import Chen39P2MarkedPrimeLimit
import Chen39P2MarkingCap
import Chen39RosserFourBound

/-! The marked main term at the fixed-five sieve levels. -/

namespace Chen39P2MarkedCapApplied

open Chen39P2MarkedPrimeLimit Chen39RosserFourBound
open Filter Finset MeasureTheory Set MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Interval Topology

noncomputable section

local notation "a₀" => (91 / 1000 : ℝ)
local notation "d₀" => (497 / 1000 : ℝ)
local notation "b₀" => (1 / 3 : ℝ)
local notation "h₀" => (133 / 1000 : ℝ)
local notation "h₁" => (224 / 1000 : ℝ)
local notation "amp" => suzukiLowerSieveAmplitude

def normalizedUpper (s : ℝ) : ℝ := suzukiContinuousUpperFactor s / amp

def markDepth (h : ℝ) : ℝ := min 4 ((d₀ - h) / a₀)

private def baseline (h : ℝ) : ℝ := a₀ / (d₀ - h)

private def correction (h : ℝ) : ℝ := h * (h₁ - h) ^ 2 / (12 * a₀ ^ 2 * h₀)

private theorem amplitude_pos : 0 < amp := by
  rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract]
  positivity

private theorem first_cap {h : ℝ} (hh : h ≤ h₀) :
    normalizedUpper (markDepth h) ≤ 359 / 1250 := by
  have hs : (4 : ℝ) ≤ (d₀ - h) / a₀ :=
    (le_div_iff₀ (by norm_num)).mpr (by linarith)
  unfold normalizedUpper markDepth
  rw [min_eq_left hs, div_le_iff₀ amplitude_pos, mul_comm]
  exact source_upper_at_four

private theorem middle_cap {h : ℝ} (hh₀ : h₀ ≤ h) (hh₁ : h ≤ h₁) :
    normalizedUpper (markDepth h) ≤ baseline h + correction h := by
  let s := (d₀ - h) / a₀
  have hs₃ : 3 ≤ s := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have hs₄ : s ≤ 4 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hs₀ : 0 < s := by linarith
  have hd : 0 < d₀ - h := by linarith
  have hB : 1 / s = baseline h := by
    unfold baseline s
    rw [one_div_div]
  have hCorrection : (s - 3) ^ 2 / 12 ≤ correction h := by
    have he : s - 3 = (h₁ - h) / a₀ := by dsimp only [s]; ring
    have ht : 1 ≤ h / h₀ := (one_le_div (by norm_num)).mpr hh₀
    rw [he]
    calc
      _ = ((h₁ - h) ^ 2 / (12 * a₀ ^ 2)) * 1 := by ring
      _ ≤ ((h₁ - h) ^ 2 / (12 * a₀ ^ 2)) * (h / h₀) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by unfold correction; ring
  have hF : normalizedUpper s ≤ (1 + (s - 3) ^ 2 / 4) / s := by
    unfold normalizedUpper
    apply (div_le_iff₀ amplitude_pos).mpr
    calc
      _ ≤ amp / s * (1 + (s - 3) ^ 2 / 4) := source_upper_three_four hs₃ hs₄
      _ = _ := by ring
  unfold markDepth
  rw [min_eq_right hs₄]
  exact hF.trans (calc
    _ = 1 / s + (s - 3) ^ 2 / (4 * s) := by ring
    _ ≤ 1 / s + (s - 3) ^ 2 / 12 :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith))
    _ ≤ _ := by rw [hB]; exact add_le_add le_rfl hCorrection)

private theorem last_cap {h : ℝ} (hh₁ : h₁ ≤ h) (hhB : h ≤ b₀) :
    normalizedUpper (markDepth h) = baseline h := by
  let s := (d₀ - h) / a₀
  have hs : 1 < s := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  have hs₃ : s ≤ 3 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hs₄ : s ≤ 4 := hs₃.trans (by norm_num)
  have hd : 0 < d₀ - h := by linarith
  unfold markDepth normalizedUpper
  rw [min_eq_right hs₄, source_upper_low hs hs₃]
  unfold baseline s
  field_simp [amplitude_pos.ne', hd.ne']

private theorem marked_sum_add {X : ℕ} {a b c : ℝ} (hX : 1 ≤ (X : ℝ))
    (hab : a ≤ b) (hbc : b ≤ c) (g : ℕ → ℝ) :
    (∑ p ∈ markedBand X a c, g p) =
      (∑ p ∈ markedBand X a b, g p) + ∑ p ∈ markedBand X b c, g p := by
  have hAB := Real.rpow_le_rpow_of_exponent_le hX hab
  have hBC := Real.rpow_le_rpow_of_exponent_le hX hbc
  have hu : markedBand X a c = markedBand X a b ∪ markedBand X b c := by
    ext p
    simp only [Finset.mem_union, mem_markedBand]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      by_cases hm : (p : ℝ) < (X : ℝ) ^ b
      · exact Or.inl ⟨hp, hlo, hm⟩
      · exact Or.inr ⟨hp, le_of_not_gt hm, hhi⟩
    · rintro (⟨hp, hlo, hhi⟩ | ⟨hp, hlo, hhi⟩)
      · exact ⟨hp, hlo, hhi.trans_le hBC⟩
      · exact ⟨hp, hAB.trans hlo, hhi⟩
  have hDisj : Disjoint (markedBand X a b) (markedBand X b c) :=
    Finset.disjoint_left.mpr fun _ hp hq => (mem_markedBand.mp hp).2.2.not_ge (mem_markedBand.mp hq).2.1
  rw [hu, Finset.sum_union hDisj]

private theorem marker_div_le {X p : ℕ} {a b l u : ℝ} (hp : p ∈ markedBand X a b) (h : l ≤ u) :
    l / ((p : ℝ) - 1) ≤ u / ((p : ℝ) - 1) := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (mem_markedBand.mp hp).1.one_lt.le
  exact div_le_div_of_nonneg_right h (sub_nonneg.mpr hp₁)

set_option maxHeartbeats 1500000 in
/-- The pointwise three-piece linear-sieve cap, integrated against the
literal prime marking measure. The normalized sum is eventually below .443. -/
theorem eventually_normalized_marked_main_lt :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ markedBand X a₀ b₀,
        normalizedUpper (markDepth (Real.log (p : ℝ) / Real.log X)) / ((p : ℝ) - 1)) < 443 / 1000 := by
  let I₀ := ∫ h in a₀..h₀, (359 / 1250 : ℝ) / h
  let I₁ := ∫ h in h₀..b₀, baseline h / h
  let I₂ := ∫ h in h₀..h₁, correction h / h
  have hI₁ : I₁ = ∫ h in h₀..b₀, a₀ / (h * (d₀ - h)) := by
    apply intervalIntegral.integral_congr
    intro h _
    calc
      _ = a₀ / ((d₀ - h) * h) := div_div _ _ _
      _ = _ := by rw [mul_comm (d₀ - h) h]
  have hI₂ : I₂ = ∫ h in h₀..h₁, (h₁ - h) ^ 2 / (12 * a₀ ^ 2 * h₀) := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le (by norm_num : h₀ ≤ h₁)] at hh
    have hh₀ : 0 < h := (show 0 < h₀ by norm_num).trans_le hh.1
    unfold correction
    field_simp [hh₀.ne']
  have hCap : I₀ + I₁ + I₂ < 443 / 1000 := by
    rw [hI₁, hI₂]
    simpa only [I₀, div_eq_mul_inv] using Chen39P2MarkingCap.split_integral_cap
  let ε := ((443 / 1000 : ℝ) - (I₀ + I₁ + I₂)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hCap) (by norm_num)
  have hBaseline : ContinuousOn baseline (Set.Icc h₀ b₀) := by
    unfold baseline
    apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    intro x hx
    exact (sub_pos.mpr (hx.2.trans_lt (by norm_num : b₀ < d₀))).ne'
  have hBaseline₀ : ∀ x ∈ Set.Icc h₀ b₀, 0 ≤ baseline x := fun _ hx =>
    div_nonneg (by norm_num) (sub_nonneg.mpr (hx.2.trans (by norm_num)))
  have hCorrection : Continuous correction := by unfold correction; fun_prop
  have hCorrection₀ : ∀ x ∈ Set.Icc h₀ h₁, 0 ≤ correction x := by
    intro x hx
    have : 0 ≤ x := (show 0 ≤ h₀ by norm_num).trans hx.1
    unfold correction
    positivity
  filter_upwards [eventually_weighted_marked_reciprocal_le (show 0 < a₀ by norm_num)
      (show a₀ ≤ h₀ by norm_num) hε (fun _ => 359 / 1250) continuousOn_const (fun _ _ => by norm_num),
    eventually_weighted_marked_reciprocal_le (show 0 < h₀ by norm_num)
      (show h₀ ≤ b₀ by norm_num) hε baseline hBaseline hBaseline₀,
    eventually_weighted_marked_reciprocal_le (show 0 < h₀ by norm_num)
      (show h₀ ≤ h₁ by norm_num) hε correction hCorrection.continuousOn hCorrection₀,
    eventually_ge_atTop (2 : ℕ)] with X hA hB hC hXnat
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let coord (p : ℕ) := Real.log (p : ℝ) / Real.log X
  let F (p : ℕ) := normalizedUpper (markDepth (coord p)) / ((p : ℝ) - 1)
  let B (p : ℕ) := baseline (coord p) / ((p : ℝ) - 1)
  let C (p : ℕ) := correction (coord p) / ((p : ℝ) - 1)
  have hFirst : (∑ p ∈ markedBand X a₀ h₀, F p) ≤ I₀ + ε := by
    apply le_trans _ hA
    exact Finset.sum_le_sum fun _ hp => marker_div_le hp (first_cap (marked_log_coordinate_mem hX hp).2)
  have hMiddle : (∑ p ∈ markedBand X h₀ h₁, F p) ≤
      (∑ p ∈ markedBand X h₀ h₁, B p) + ∑ p ∈ markedBand X h₀ h₁, C p := by
    rw [← sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hc := marked_log_coordinate_mem hX hp
    dsimp only [B, C]
    rw [← add_div]
    exact marker_div_le hp (middle_cap hc.1 hc.2)
  have hLast : (∑ p ∈ markedBand X h₁ b₀, F p) = ∑ p ∈ markedBand X h₁ b₀, B p := by
    apply sum_congr rfl
    intro p hp
    have hc := marked_log_coordinate_mem hX hp
    dsimp only [F, B, coord]
    rw [last_cap hc.1 hc.2]
  have hSum : (∑ p ∈ markedBand X a₀ b₀, F p) ≤ I₀ + I₁ + I₂ + 3 * ε := by
    have hSplit := marked_sum_add hX.le (show a₀ ≤ h₀ by norm_num) (show h₀ ≤ b₀ by norm_num) F
    have hSplitF := marked_sum_add hX.le (show h₀ ≤ h₁ by norm_num) (show h₁ ≤ b₀ by norm_num) F
    have hSplitB := marked_sum_add hX.le (show h₀ ≤ h₁ by norm_num) (show h₁ ≤ b₀ by norm_num) B
    change (∑ p ∈ markedBand X h₀ b₀, B p) ≤ I₁ + ε at hB
    change (∑ p ∈ markedBand X h₀ h₁, C p) ≤ I₂ + ε at hC
    linarith only [hSplit, hSplitF, hSplitB, hFirst, hMiddle, hLast, hB, hC]
  apply hSum.trans_lt
  dsimp only [ε]
  linarith only [hCap]

#print axioms eventually_normalized_marked_main_lt

end
end Chen39P2MarkedCapApplied
