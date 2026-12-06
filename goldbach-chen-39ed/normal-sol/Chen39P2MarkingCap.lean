import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A three-piece analytic cap for the fixed-five marked main term. -/

namespace Chen39P2MarkingCap

open Set MeasureTheory
open scoped Interval

private theorem log_first_upper : Real.log ((133 : ℝ) / 91) < 38 / 100 := by
  have h := Real.sum_range_sub_log_div_le (x := (3 : ℝ) / 16) (by norm_num [abs_of_nonneg]) 3
  have h' := (le_abs_self _).trans h
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h'
  linarith only [h']

private theorem log_second_upper : Real.log ((364000 : ℝ) / 65303) < 1719 / 1000 := by
  have h := Real.sum_range_sub_log_div_le (x := (298697 : ℝ) / 429303)
    (by norm_num [abs_of_nonneg]) 12
  have h' := (le_abs_self _).trans h
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h'
  linarith only [h']

theorem mark_expression_lt :
    (359 / 1250 : ℝ) * Real.log (133 / 91) +
      (91 / 497) * Real.log (364000 / 65303) + 91 / (36 * 133) < 443 / 1000 := by
  have h₁ := mul_lt_mul_of_pos_left log_first_upper (by norm_num : (0 : ℝ) < 359 / 1250)
  have h₂ := mul_lt_mul_of_pos_left log_second_upper (by norm_num : (0 : ℝ) < 91 / 497)
  linarith only [h₁, h₂]

private theorem reciprocal_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_id.inv₀
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (ha.trans_le hx.1).ne'

private theorem shifted_reciprocal_integrable {a b d : ℝ} (hab : a ≤ b) (hbd : b < d) :
    IntervalIntegrable (fun x : ℝ => (d - x)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply (continuousOn_const.sub continuousOn_id).inv₀
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact (sub_pos.mpr (hx.2.trans_lt hbd)).ne'

private theorem reciprocal_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, x⁻¹) = Real.log (b / a) :=
  integral_inv_of_pos ha (ha.trans_le hab)

private theorem partial_fraction {a d x : ℝ} (hx : x ≠ 0) (hdx : d - x ≠ 0) (hd : d ≠ 0) :
    a / (x * (d - x)) = (a / d) * (x⁻¹ + (d - x)⁻¹) := by
  field_simp [hx, hdx, hd]
  ring

private theorem central_kernel_int :
    (∫ x in (133 / 1000 : ℝ)..1 / 3, (91 / 1000) / (x * (497 / 1000 - x))) =
      (91 / 497) * Real.log (364000 / 65303) := by
  calc
    _ = ∫ x in (133 / 1000 : ℝ)..1 / 3, (91 / 497) * (x⁻¹ + (497 / 1000 - x)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (133 / 1000 : ℝ) ≤ 1 / 3)] at hx
      have hx₀ : 0 < x := (by norm_num : (0 : ℝ) < 133 / 1000).trans_le hx.1
      have hd : 0 < 497 / 1000 - x := sub_pos.mpr
        (hx.2.trans_lt (by norm_num : (1 / 3 : ℝ) < 497 / 1000))
      rw [show (91 / 497 : ℝ) = (91 / 1000) / (497 / 1000) by norm_num]
      exact partial_fraction hx₀.ne' hd.ne' (by norm_num)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (reciprocal_integrable (by norm_num) (by norm_num))
          (shifted_reciprocal_integrable (by norm_num) (by norm_num)),
        reciprocal_int (by norm_num) (by norm_num), intervalIntegral.integral_comp_sub_left,
        reciprocal_int (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num

/-- On the first exponent band use the fixed-depth-four cap. On the other
two bands use the reciprocal coefficient plus a quadratic correction. -/
theorem split_integral_cap :
    (∫ x in (91 / 1000 : ℝ)..133 / 1000, (359 / 1250) * x⁻¹) +
      (∫ x in (133 / 1000 : ℝ)..1 / 3, (91 / 1000) / (x * (497 / 1000 - x))) +
      (∫ x in (133 / 1000 : ℝ)..224 / 1000,
        (224 / 1000 - x) ^ 2 / (12 * (91 / 1000) ^ 2 * (133 / 1000))) < 443 / 1000 := by
  have h₁ : (∫ x in (91 / 1000 : ℝ)..133 / 1000, (359 / 1250) * x⁻¹) =
      (359 / 1250) * Real.log (133 / 91) := by
    rw [intervalIntegral.integral_const_mul, reciprocal_int (by norm_num) (by norm_num)]
    norm_num
  have h₃ : (∫ x in (133 / 1000 : ℝ)..224 / 1000,
      (224 / 1000 - x) ^ 2 / (12 * (91 / 1000) ^ 2 * (133 / 1000))) = 91 / (36 * 133) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) (224 / 1000), integral_pow]
    norm_num
  rw [h₁, central_kernel_int, h₃]
  exact mark_expression_lt

/-- The stock cap 11/20 already suffices with a level margin of X^.001
on the marked side. The marking and switch counts both carry a half debit. -/
theorem normalized_margin {basic marked switched : ℝ}
    (hBasic : 1098 / 4000 ≤ basic) (hMarked : marked ≤ 443 / 1000)
    (hSwitched : switched ≤ (91 / 1000) / (249 / 500) * (11 / 20)) :
    (1 / 400 : ℝ) < basic - marked / 2 - switched / 2 := by
  linarith only [hBasic, hMarked, hSwitched]

#print axioms mark_expression_lt
#print axioms split_integral_cap
#print axioms normalized_margin

end Chen39P2MarkingCap
