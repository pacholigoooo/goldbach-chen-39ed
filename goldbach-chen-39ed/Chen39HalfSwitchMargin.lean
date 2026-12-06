import Chen39RosserFourBound

/-! An explicit upper bound for the forward loss after combining the two
linear-sieve integrals. All constants below use the original three-prime
factor ranges, with the common factor 2 exp(γ) removed. -/

namespace Chen39HalfSwitchMargin

open Finset Set MeasureTheory
open scoped Interval
open private Chen39RosserFourBound.logPoly Chen39RosserFourBound.logCoeff
  Chen39RosserFourBound.log_le_poly Chen39RosserFourBound.monomial_int from Chen39RosserFourBound


noncomputable section

private def v (x : ℝ) := (1-x)*(2+x)/4

private def beta (x : ℝ) := (1-x)/4*(1-v x/2+(v x)^2/3)

private def betaCoeff : ℕ → ℝ
  | 0 => 5/24
  | 1 => -19/96
  | 2 => 1/192
  | _ => -1/192

private theorem beta_expansion (x : ℝ) :
    beta x = ∑ j ∈ range 6, betaCoeff j*x^j := by
  norm_num [beta,v,betaCoeff,sum_range_succ]
  ring

private theorem cubic_log {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.log (u+1) ≤ u*(1-u/2+u^2/3) := by
  have pair (k : ℕ) (hk : 0 < k) :
      u^(k+1)/((k:ℝ)+1) ≤ u^k/(k:ℝ) := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    calc
      _ ≤ u^k/((k:ℝ)+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_left hu' (pow_nonneg hu k)
      _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hu k) hk' (by linarith)
  have h := Chen39RosserFourBound.log_le_poly hu
  have h₄ := pair 4 (by decide)
  have h₆ := pair 6 (by decide)
  have h₈ := pair 8 (by decide)
  have h₁₀ := pair 10 (by decide)
  norm_num [Chen39RosserFourBound.logPoly,Chen39RosserFourBound.logCoeff,sum_range_succ] at h h₄ h₆ h₈ h₁₀
  linarith only [h,h₄,h₆,h₈,h₁₀]

private def kernel (x : ℝ) := Real.log (x+1)/(x+2)*Real.log (v x+1)

private theorem kernel_bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    kernel x ≤ Chen39RosserFourBound.logPoly x * beta x := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hv : 0 ≤ v x := by unfold v; positivity
  have hv' : v x ≤ 1 := by unfold v; nlinarith [sq_nonneg x]
  have hL := Real.log_nonneg (show 1 ≤ x+1 by linarith)
  have hpos : 0 < x+2 := by linarith
  have hT : 0 ≤ 1-v x/2+(v x)^2/3 := by nlinarith [sq_nonneg (v x)]
  have hb : 0 ≤ beta x :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hx₁) (by norm_num)) hT
  calc
    kernel x ≤ Real.log (x+1)/(x+2)*(v x*(1-v x/2+(v x)^2/3)) :=
      mul_le_mul_of_nonneg_left (cubic_log hv hv') (div_nonneg hL hpos.le)
    _ = Real.log (x+1)*beta x := by
      unfold beta v
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chen39RosserFourBound.log_le_poly hx₀) hb

private theorem kernel_integrable : IntervalIntegrable kernel volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h₁ : ∀ x ∈ Icc (0:ℝ) 1, x+1 ≠ 0 := fun x hx => by linarith [hx.1]
  have h₂ : ∀ x ∈ Icc (0:ℝ) 1, x+2 ≠ 0 := fun x hx => by linarith [hx.1]
  have h₃ : ∀ x ∈ Icc (0:ℝ) 1, v x+1 ≠ 0 := by
    intro x hx
    have : 0 ≤ v x := by unfold v; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2)
      (by linarith [hx.1])) (by norm_num)
    linarith
  unfold kernel
  exact (((continuousOn_id.add continuousOn_const).log h₁).div
    (continuousOn_id.add continuousOn_const) h₂).mul
    ((show Continuous (fun x : ℝ => v x+1) by unfold v; fun_prop).continuousOn.log h₃)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem majorant_integral :
    (∫ x in (0:ℝ)..1, Chen39RosserFourBound.logPoly x*beta x) = 2124024769/70572902400 := by
  have he (x : ℝ) : Chen39RosserFourBound.logPoly x*beta x =
      ∑ i ∈ range 11, ∑ j ∈ range 6, (Chen39RosserFourBound.logCoeff i*betaCoeff j)*x^(i+1+j) := by
    rw [Chen39RosserFourBound.logPoly,beta_expansion,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s:=range 11) (fun i _ =>
    (show Continuous (fun x : ℝ => ∑ j ∈ range 6,
      (Chen39RosserFourBound.logCoeff i*betaCoeff j)*x^(i+1+j)) by fun_prop).intervalIntegrable 0 1)]
  have line (i : ℕ) : (∫ x in (0:ℝ)..1, ∑ j ∈ range 6, (Chen39RosserFourBound.logCoeff i*betaCoeff j)*x^(i+1+j)) =
      ∑ j ∈ range 6, ∫ x in (0:ℝ)..1, (Chen39RosserFourBound.logCoeff i*betaCoeff j)*x^(i+1+j) :=
    intervalIntegral.integral_finsetSum (fun j _ => (show Continuous
      (fun x : ℝ => (Chen39RosserFourBound.logCoeff i*betaCoeff j)*x^(i+1+j)) by fun_prop).intervalIntegrable 0 1)
  simp_rw [line,Chen39RosserFourBound.monomial_int]
  norm_num [Chen39RosserFourBound.logCoeff,betaCoeff,sum_range_succ]

theorem correction_bound :
    (∫ x in (0:ℝ)..1, Real.log (x+1)/(x+2)*Real.log ((1-x)*(2+x)/4+1))
      ≤ 2124024769/70572902400 := by
  change (∫ x in (0:ℝ)..1, kernel x) ≤ _
  rw [← majorant_integral]
  apply intervalIntegral.integral_mono_on zero_le_one kernel_integrable
    ((show Continuous (fun x : ℝ => Chen39RosserFourBound.logPoly x*beta x) by unfold Chen39RosserFourBound.logPoly beta v; fun_prop).intervalIntegrable 0 1)
  exact fun _ hx => kernel_bound hx

private theorem log_lower : (68802:ℝ)/100000 < Real.log (4974527/2500000) := by
  have h₁ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4974527/5000000)
  have h₂ := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (4974527/5000000:ℝ) ≠ 0)
  norm_num at h₁ h₂
  linarith only [Real.log_two_gt_d9,h₁,h₂]

/-- The reversed sieve uses effective level 0.3799, cutoff exponent 1/8,
and mass at most half the bare forward triple count. -/
theorem smooth_reverse_margin {J : ℝ} (hJ : J ≤ 2124024769/70572902400) :
    1/30000 < (Real.log (4974527/2500000) - J)/(2*(2497/500)) -
      (1+(8*(3799/10000)-3)^2/4)/(40*(3799/10000)) := by
  have hl := log_lower
  norm_num at hJ hl ⊢
  linarith only [hJ,hl]

/-- At effective level 0.449 and upper-sieve depth 3, a larger reversed
mass budget of 0.59 is still strictly within the same forward margin. -/
theorem larger_reverse_mass {J : ℝ} (hJ : J ≤ 2124024769/70572902400) :
    1/10000 < (Real.log (4974527/2500000) - J)/(2*(2497/500)) -
      (59/100)*(1/10)/(2*(449/1000)) := by
  have hl := log_lower
  norm_num at hJ hl ⊢
  linarith only [hJ,hl]

#print axioms correction_bound
#print axioms smooth_reverse_margin
#print axioms larger_reverse_mass

end
end Chen39HalfSwitchMargin
