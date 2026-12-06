import Chen39CentralLowerTailRefuted
import Chen39CofactorModel

/-! The forced factor 5 also rules out the old uniform threshold after
separating the convolution and after choosing any calibrated left model. -/

namespace Chen39HardModelObstruction

open Finset Filter Chen39MiddleCofactor Chen39SeparatedCofactor Chen39CofactorModel
open Chen39HardCentralCount Chen39HardCentralScale ChenSquareSample
open scoped Classical Topology

theorem hard_convolution_small {β ε : ℝ} (hb : 0 < β) (hb' : β ≤ 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardWindow X, ∀ z,
      convolution X z n β ≤ ε * (X:ℝ) / Real.log X^2 := by
  have hh : 0 < β/2 := by positivity
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_hard_central_small hb (half_pos hε),
    eventually_cross_charge hh (by linarith only [hb']) (half_pos hε),
    ((tendsto_rpow_atTop hh).comp hc).eventually_ge_atTop 8,
    eventually_ge_atTop (120:ℕ)] with X hmid hcross hcut hX
  intro n hn z
  obtain ⟨hw, hm⟩ := mem_filter.mp hn
  obtain ⟨hw', _⟩ := mem_filter.mp hw
  obtain ⟨hl, hu⟩ := mem_Icc.mp hw'
  exact (convolution_le_central_add hX (by omega) hb hcut).trans
    ((add_le_add (hmid n hw hm z) (hcross n (by omega) hu)).trans_eq (by ring))

theorem not_convolution_lower_tail {β ε : ℝ} {z : ℕ → ℕ}
    (hb : 0 < β) (hb' : β ≤ 2) (hε : 0 < ε) : ¬ ConvolutionLowerTail z β ε := by
  rintro ⟨δ,C,hd,_,hC,T,hT⟩
  have hc : 0 < (1/120:ℝ) := by norm_num
  apply not_power_saving_cover_of_linear (A := hardWindow)
      (E := fun X => lowConvolution X (z X) β ε) hc ?_ ?_
      ⟨C,δ,hC,hd,(eventually_ge_atTop T).mono (fun X hX => hT X hX)⟩
  · filter_upwards [eventually_ge_atTop (240:ℕ)] with X hX
    exact (by ring : (1/120:ℝ)*X = X/120).le.trans (hard_window_card_lower hX)
  · filter_upwards [hard_convolution_small hb hb' hε] with X hX n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,hX n hn (z X)⟩

theorem hard_model_cover {β κ ε : ℝ} (hb : 0 < β) (hb' : β ≤ 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (z : ℕ) (c J : ℝ) (ν m u v : ℕ → ℝ),
      Calibrated (Chen39CofactorModel.box X) β κ c J ν m u v →
      hardWindow X ⊆ lowModel X z β κ ε m v ∪ largeErrors X z β κ u := by
  filter_upwards [hard_convolution_small hb hb' hε, eventually_ge_atTop (120:ℕ)] with X hX hN
  intro z c J ν m u v hcal n hn
  by_cases he : n ∈ largeErrors X z β κ u
  · exact mem_union_right _ he
  obtain ⟨hwnd, _⟩ := mem_filter.mp hn
  obtain ⟨hi, _⟩ := mem_filter.mp hwnd
  obtain ⟨_, hu⟩ := mem_Icc.mp hi
  have hh : |pairValue n u (rightFactor X z β)| < limitError (Chen39CofactorModel.box X) κ := by
    apply lt_of_not_ge
    intro hg
    exact he (mem_filter.mpr ⟨mem_range.mpr (by dsimp [Chen39CofactorModel.box]; omega),hg⟩)
  have hw := (weighted_true_upper hcal (z := z) (n := n)).trans
    (mul_le_mul_of_nonneg_left (hX n hn z) (Real.log_natCast_nonneg _))
  exact mem_union_left _ (mem_filter.mpr ⟨hwnd, by
    linarith only [hw, hh, neg_le_abs (pairValue n u (rightFactor X z β))]⟩)

/-- Even choosing different valid model data at every scale cannot fulfill
the previous full-window logarithm-square premise. -/
theorem not_model_lower_tail {β κ ε c J : ℝ} {z : ℕ → ℕ}
    (hb : 0 < β) (hb' : β ≤ 2) (hk : 0 < κ) (hk' : κ ≤ 1) (hε : 0 < ε) :
    ¬ ModelLowerTail z β κ c J ε := by
  rintro ⟨η,C,hη,hC,T,hT⟩
  have hCsmall := eventually_power_bound_lt_linear (C := C) (δ := η) (c := 1/240) hη (by norm_num)
  have hEs := eventually_power_bound_lt_linear (C := 1) (δ := κ) (c := 1/240) hk (by norm_num)
  obtain ⟨X,hX,hXT,hCover,hCsmall,hEs⟩ := ((eventually_ge_atTop (240:ℕ)).and
    ((eventually_ge_atTop T).and ((hard_model_cover (κ := κ) hb hb' hε).and (hCsmall.and hEs)))).exists
  obtain ⟨ν,m,u,v,hcal,hlow⟩ := hT X hXT
  have hN : 8 ≤ Chen39CofactorModel.box X := by dsimp [Chen39CofactorModel.box]; omega
  have hErr := (errors_card hN (z X) hcal).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show Chen39CofactorModel.box X ≤ X by dsimp [Chen39CofactorModel.box]; omega))
    (by linarith only [hk']))
  have hCard := (card_le_card (hCover (z X) c J ν m u v hcal)).trans (card_union_le _ _)
  have hR : ((hardWindow X).card : ℝ) ≤ ((lowModel X (z X) β κ ε m v).card : ℝ) +
      ((largeErrors X (z X) β κ u).card : ℝ) := by exact_mod_cast hCard
  linarith only [hard_window_card_lower hX, hR, hlow, hErr, hCsmall, hEs]

#print axioms not_convolution_lower_tail
#print axioms not_model_lower_tail

end Chen39HardModelObstruction
