import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! Rational logarithm bounds for the limiting Chen switching margin.
The sieve and integral comparisons are the inputs of the last theorem. -/

namespace Chen39CofactorP2Margin

private theorem log_two_lower : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) (by norm_num)
  norm_num at h ⊢
  exact h

private theorem log_stock_upper : Real.log ((4000 : ℝ) / 2187) < 61 / 100 := by
  have h := Real.sum_range_sub_log_div_le (x := (1813 : ℝ) / 6187)
      (by norm_num [abs_of_nonneg]) 3
  have h' := (le_abs_self _).trans h
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h'
  linarith only [h']

private theorem log_quadratic_lower : (6 : ℝ) / 5 < Real.log (10 / 3) := by
  have h := Real.sum_range_le_log_div (x := (7 : ℝ) / 13) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem switched_integral_cap {value : ℝ}
    (h : value ≤ Real.log (4000 / 2187) - (Real.log (10 / 3) - 189 / 200) / 4) :
    value < 11 / 20 := by
  linarith only [h, log_stock_upper, log_quadratic_lower]

/-- The basic and marking quantities are divided by twice exp γ.
The raw ordered prime-product integral has limiting coefficient one tenth. -/
theorem limiting_margin {basic marking switched : ℝ}
    (hBasic : Real.log 4 / 5 ≤ basic)
    (hMarking : marking ≤ Real.log 8 / 5 + 1 / 48)
    (hSwitched : switched ≤ Real.log (4000 / 2187) - (Real.log (10 / 3) - 189 / 200) / 4) :
    1 / 800 < basic - marking / 2 - switched / 10 := by
  have hT := switched_integral_cap hSwitched
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at hBasic
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hMarking
  norm_num at hBasic hMarking
  linarith only [hBasic, hMarking, hT, log_two_lower]

#print axioms switched_integral_cap
#print axioms limiting_margin

end Chen39CofactorP2Margin
