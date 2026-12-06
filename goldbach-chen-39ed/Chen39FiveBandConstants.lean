import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Chen39FiveBandConstants

open Finset
noncomputable section

def fiveBandLoss : ℝ := 20/63*Real.log (5/4)+8/27*Real.log (6/5)+4/15*Real.log (7/6)+
  2/9*Real.log (8/7)+4/27*Real.log (9/8)

private theorem log_upper {x u : ℝ} (hx : 0<x) (hu : 0≤u)
    (h : x ≤ ∑ i ∈ range 7,u^i/(i.factorial:ℝ)) : Real.log x ≤ u :=
  (Real.log_le_iff_le_exp hx).mpr (h.trans (Real.sum_le_exp_of_nonneg hu 7))

theorem five_band_margin : 179/10000 < Real.log 2/3 - fiveBandLoss := by
  have h₁ : Real.log (5/4) ≤ 223144/1000000 := by apply log_upper <;> norm_num [sum_range_succ,Nat.factorial_succ]
  have h₂ : Real.log (6/5) ≤ 182322/1000000 := by apply log_upper <;> norm_num [sum_range_succ,Nat.factorial_succ]
  have h₃ : Real.log (7/6) ≤ 154151/1000000 := by apply log_upper <;> norm_num [sum_range_succ,Nat.factorial_succ]
  have h₄ : Real.log (8/7) ≤ 133532/1000000 := by apply log_upper <;> norm_num [sum_range_succ,Nat.factorial_succ]
  have h₅ : Real.log (9/8) ≤ 117784/1000000 := by apply log_upper <;> norm_num [sum_range_succ,Nat.factorial_succ]
  unfold fiveBandLoss
  linarith only [Real.log_two_gt_d9,h₁,h₂,h₃,h₄,h₅]

#print axioms five_band_margin

end
end Chen39FiveBandConstants
