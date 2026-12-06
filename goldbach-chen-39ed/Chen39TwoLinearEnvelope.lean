import Chen39RosserFourBound
import Chen39TwoLinearConstants

namespace Chen39TwoLinearEnvelope

open Finset MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Chen39RosserFourBound Chen39TwoLinearConstants
noncomputable section

private abbrev A := suzukiLowerSieveAmplitude

private theorem amplitude_pos : 0 < A := by
  rw [show A=suzukiLowerSieveAmplitude from rfl,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract]
  positivity

/-- Below depth two the cut is shortened, above four a depth-four upper weight suffices. -/
def selectedUpper (s : ℝ) : ℝ :=
  if s < 2 then A/s else if 4 ≤ s then suzukiContinuousUpperFactor 4 else suzukiContinuousUpperFactor s

theorem upper_rectangle {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    selectedUpper s ≤ A * (if 4 ≤ l then 359/1250 else (1+(max 0 (min 4 h-3))^2/4)/l) := by
  let V := 1+(max 0 (min 4 h-3))^2/4
  have hv : 1 ≤ V := by dsimp [V]; nlinarith only [sq_nonneg (max 0 (min 4 h-3))]
  have hs : 0 < s := hl.trans_le hls
  have hunit : A/s ≤ A*(V/l) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (zero_le_one.trans hv) hv hl hls) amplitude_pos.le
  by_cases hl4 : 4 ≤ l
  · rw [ite_eq_left hl4,selectedUpper,ite_eq_right (by linarith),ite_eq_left (hl4.trans hls)]
    exact source_upper_at_four
  rw [ite_eq_right hl4]
  change selectedUpper s ≤ A*(V/l)
  by_cases htwo : s < 2
  · simpa [selectedUpper,htwo] using hunit
  rw [selectedUpper,ite_eq_right htwo]
  by_cases hfour : 4 ≤ s
  · rw [ite_eq_left hfour]
    apply source_upper_at_four.trans
    apply mul_le_mul_of_nonneg_left _ amplitude_pos.le
    apply (le_div_iff₀ hl).mpr
    have hV : V = 5/4 := by dsimp [V]; rw [min_eq_left (hfour.trans hsh)]; norm_num
    rw [hV]
    linarith
  rw [ite_eq_right hfour]
  by_cases hthree : s ≤ 3
  · rw [source_upper_low (by linarith) hthree]
    exact hunit
  refine (source_upper_three_four (le_of_not_ge hthree) (le_of_not_ge hfour)).trans ?_
  have hδ : s-3 ≤ max 0 (min 4 h-3) :=
    (sub_le_sub_right (le_min (le_of_not_ge hfour) hsh) 3).trans (le_max_right _ _)
  have hv' : 1+(s-3)^2/4 ≤ V := by
    dsimp [V]
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ s-3) hδ 2]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hv' hl hls) amplitude_pos.le

theorem normalized_vector_lower {Lt Ut Lv Uv f u : ℝ}
    (hf : 0 ≤ f) (hf₁ : f ≤ Lt) (hf₂ : f ≤ Lv) (hl₁ : Lt ≤ Ut) (hl₂ : Lv ≤ Uv)
    (hu₁ : Ut ≤ u) (hu₂ : Uv ≤ u) :
    u*(2*f-u) ≤ Lt*Uv+Ut*Lv-Ut*Uv := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hf₁) (hf.trans (hf₂.trans hl₂))
  have h₂ := mul_nonneg (hf.trans (hf₁.trans hl₁)) (sub_nonneg.mpr hf₂)
  have h₃ := mul_nonneg (sub_nonneg.mpr hu₂) (sub_nonneg.mpr (hf₁.trans hl₁))
  have h₄ := mul_nonneg (sub_nonneg.mpr hu₁) (sub_nonneg.mpr ((hf₂.trans hl₂).trans hu₂))
  nlinarith only [h₁,h₂,h₃,h₄]

private theorem total_eq_sum (a b : ℚ) (n : ℕ) : totalUnits a b n = ∑ i ∈ range n, units a b i := by
  induction n with
  | zero => simp [totalUnits]
  | succ n ih =>
    simpa only [totalUnits,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,sum_range_succ] using
      congrArg (fun m : ℕ => m + units a b n) ih

theorem sum_rectangle_debit {a b : ℚ} {debit : ℕ → ℝ} {scale : ℝ} (hscale : 0 ≤ scale) (n : ℕ)
    (h : ∀ i ∈ range n, debit i ≤ scale*(rectangle a b i : ℝ)) :
    ∑ i ∈ range n,debit i ≤ scale*(totalUnits a b n : ℝ)/1000000000 := by
  rw [total_eq_sum,Nat.cast_sum,mul_div_assoc,Finset.sum_div,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (h i hi).trans
  apply mul_le_mul_of_nonneg_left _ hscale
  have hc : rectangle a b i ≤ (units a b i : ℚ)/1000000000 :=
    (le_div_iff₀ (by norm_num)).mpr (Nat.le_ceil _)
  have hcR := (Rat.cast_le (K:=ℝ)).mpr hc
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hcR

#print axioms upper_rectangle
#print axioms normalized_vector_lower
#print axioms sum_rectangle_debit

end
end Chen39TwoLinearEnvelope
