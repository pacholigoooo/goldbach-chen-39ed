import Chen39LinearSieveAuditOfficialSlice

namespace Chen39RosserFourBound

open Finset Set MeasureTheory Filter
open scoped Interval Topology
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

private def logCoeff (i : ℕ) : ℝ := (-1:ℝ)^i/(i+1)
private def invCoeff (j : ℕ) : ℝ := (-1:ℝ)^j/2^(j+1)
private def logPoly (x : ℝ) := ∑ i ∈ range 11, logCoeff i * x^(i+1)
private def invPoly (x : ℝ) := ∑ j ∈ range 7, invCoeff j * x^j
private def geom (x : ℝ) := ∑ i ∈ range 11, (-1:ℝ)^i*x^i

private theorem monomial_int {a b : ℝ} (n : ℕ) :
    (∫ x in (0:ℝ)..b, a*x^n) = a*(b^(n+1)/(n+1)) := by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp

private theorem log_le_poly {b : ℝ} (hb : 0 ≤ b) : Real.log (b+1) ≤ logPoly b := by
  have hI : IntervalIntegrable (fun x : ℝ => (x+1)⁻¹) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_id.add continuousOn_const).inv₀
    intro x hx
    rw [uIcc_of_le hb] at hx
    change x + 1 ≠ 0
    linarith [hx.1]
  have hG : Continuous geom := by unfold geom; fun_prop
  have he : (∫ x in (0:ℝ)..b, (x+1)⁻¹) = Real.log (b+1) := by
    have h := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=b) (fun x : ℝ => x⁻¹) 1
    rw [zero_add,integral_inv_of_pos (by norm_num) (by linarith),div_one] at h
    exact h
  rw [←he]
  calc
    _ ≤ ∫ x in (0:ℝ)..b, geom x := by
      apply intervalIntegral.integral_mono_on hb hI (hG.intervalIntegrable 0 b)
      intro x hx
      have hx₀ := hx.1
      have hMul : geom x*(x+1)=1+x^11 := by unfold geom; norm_num [sum_range_succ]; ring
      rw [←one_div]
      apply (div_le_iff₀ (by linarith : 0 < x+1)).mpr
      rw [hMul]
      exact le_add_of_nonneg_right (pow_nonneg hx₀ _)
    _ = _ := by
      unfold geom logPoly
      rw [intervalIntegral.integral_finsetSum (fun i _ => (show Continuous (fun x : ℝ => (-1:ℝ)^i*x^i) by fun_prop).intervalIntegrable 0 b)]
      apply sum_congr rfl
      intro i _
      rw [monomial_int]
      unfold logCoeff
      ring

private theorem inv_le_poly {x : ℝ} (hx : 0 ≤ x) : (x+2)⁻¹ ≤ invPoly x := by
  have he : invPoly x*(x+2)=1+(x/2)^7 := by
    unfold invPoly invCoeff
    norm_num [sum_range_succ]
    ring
  rw [←one_div]
  apply (div_le_iff₀ (by linarith : 0 < x+2)).mpr
  rw [he]
  exact le_add_of_nonneg_right (pow_nonneg (by positivity) _)

private theorem log_ratio_int {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun x : ℝ => Real.log (x+1)/(x+2)) volume 0 b := by
  apply ContinuousOn.intervalIntegrable
  apply (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_).div
    (continuousOn_id.add continuousOn_const)
  · intro x hx
    rw [uIcc_of_le hb] at hx
    change x+2 ≠ 0
    linarith [hx.1]
  · intro x hx
    rw [uIcc_of_le hb] at hx
    change x+1 ≠ 0
    linarith [hx.1]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem polynomial_integral :
    (∫ x in (0:ℝ)..1, logPoly x*invPoly x) ≤ 1487/10000 := by
  have he (x : ℝ) : logPoly x*invPoly x =
      ∑ i ∈ range 11, ∑ j ∈ range 7, (logCoeff i*invCoeff j)*x^(i+1+j) := by
    rw [logPoly,invPoly,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (s:=range 11) (fun i _ => (show Continuous (fun x : ℝ =>
    ∑ j ∈ range 7,(logCoeff i*invCoeff j)*x^(i+1+j)) by fun_prop).intervalIntegrable 0 1)]
  have line (i : ℕ) : (∫ x in (0:ℝ)..1, ∑ j ∈ range 7,(logCoeff i*invCoeff j)*x^(i+1+j)) =
      ∑ j ∈ range 7, ∫ x in (0:ℝ)..1,(logCoeff i*invCoeff j)*x^(i+1+j) :=
    intervalIntegral.integral_finsetSum (fun j _ => (show Continuous
      (fun x : ℝ => (logCoeff i*invCoeff j)*x^(i+1+j)) by fun_prop).intervalIntegrable 0 1)
  simp_rw [line]
  simp_rw [monomial_int]
  norm_num [logCoeff,invCoeff,sum_range_succ]

theorem log_ratio_integral_at_one : (∫ x in (0:ℝ)..1, Real.log (x+1)/(x+2)) ≤ 1487/10000 := by
  refine (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) (log_ratio_int (by norm_num))
    ((show Continuous (fun x : ℝ => logPoly x*invPoly x) by unfold logPoly invPoly; fun_prop).intervalIntegrable 0 1) ?_).trans polynomial_integral
  intro x hx
  rw [div_eq_mul_inv]
  exact mul_le_mul (log_le_poly hx.1) (inv_le_poly hx.1) (inv_nonneg.mpr (by linarith [hx.1]))
    ((Real.log_nonneg (by linarith [hx.1] : 1 ≤ x+1)).trans (log_le_poly hx.1))

private theorem source_shift (s : ℝ) :
    (∫ t in (2:ℝ)..s-1, Real.log (t-1)/t) = ∫ x in (0:ℝ)..s-3, Real.log (x+1)/(x+2) := by
  let g := fun t : ℝ => Real.log (t-1)/t
  have h := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=s-3) g 2
  rw [zero_add,show s-3+2 = s-1 by ring] at h
  calc
    _ = ∫ x in (0:ℝ)..s-3, g (x+2) := h.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [g]
      rw [show x+2-1=x+1 by ring]

theorem source_upper_at_four : suzukiContinuousUpperFactor 4 ≤ suzukiLowerSieveAmplitude*(359/1250) := by
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract (by norm_num) (by norm_num),source_shift]
  norm_num only [show (4:ℝ)-3=1 by norm_num]
  have hA : 0 ≤ suzukiLowerSieveAmplitude := by
    rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract]
    positivity
  have h := mul_le_mul_of_nonneg_left log_ratio_integral_at_one hA
  nlinarith only [h,hA]

theorem source_upper_three_four {s : ℝ} (hs : 3 ≤ s) (hs' : s ≤ 4) :
    suzukiContinuousUpperFactor s ≤ (suzukiLowerSieveAmplitude/s)*(1+(s-3)^2/4) := by
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract hs (by linarith),source_shift]
  have hA : 0 ≤ suzukiLowerSieveAmplitude := by
    rw [suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract]
    positivity
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hA (by linarith))
  apply add_le_add_right
  have hb : 0 ≤ s-3 := by linarith
  calc
    _ ≤ ∫ x in (0:ℝ)..s-3,(1/2:ℝ)*x^1 := by
      apply intervalIntegral.integral_mono_on hb (log_ratio_int hb)
        ((show Continuous (fun x : ℝ => (1/2:ℝ)*x^1) by fun_prop).intervalIntegrable 0 (s-3))
      intro x hx
      have hx₀ := hx.1
      have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < x+1)
      apply (div_le_iff₀ (by linarith : 0 < x+2)).mpr
      nlinarith only [hlog,sq_nonneg x]
    _ = _ := by rw [monomial_int]; norm_num; ring

#print axioms source_upper_at_four
#print axioms source_upper_three_four

/-- One level threshold works for every upper-sieve depth used by the marked bins. -/
theorem uniform_upper {K ε : ℝ} (hK : 2 ≤ K) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      ∀ s : ℝ, 3/2 ≤ s → s ≤ 4 →
      let z := ⌈(D:ℝ)^(1/s)⌉₊
      2 ≤ z → (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
      S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        (suzukiContinuousUpperFactor s + ε)*suzukiVProduct S (z:ℝ) := by
  have hsrc : SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) 7 := by constructor <;> norm_num
  obtain ⟨C₁,_,hall⟩ := exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_,_,C,_,_,hC,hmain⟩ := hall C₁ le_rfl
  obtain ⟨Dσ,_,hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16:ℝ) 4 (by norm_num)
  obtain ⟨DE,hE⟩ := eventually_atTop.1 (eventually_all_odd_depth_suzuki_error_upper_window
    jr1965Section13HatLayers jr1965Section13HatSourceContract.toSection13HatContract
    (C:=C) (K:=K) (d:=16) (Δ:=1/2) (by linarith) (by norm_num) (by norm_num) hε)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊),?_⟩
  intro D hD S hlocal s hlo hhi z hz hcut
  have hDσ : Dσ ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hDE : DE ≤ (D:ℝ) := Nat.ceil_le.mp (by omega)
  have hu := hmain S K hK hlocal D (by omega) s hlo hhi (hhi.trans (hσ (D:ℝ) hDσ)) hz hcut
  have he := (hE _ hDE _ (show Odd (2*S.prodPrimes.primeFactors.card+1) from ⟨_,rfl⟩) s hlo hhi).2
  have hprod := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S
    (z:=(z:ℝ)) (fun p hp => by exact_mod_cast hcut p hp)
  rw [← hprod] at hu
  exact hu.trans (by rw [mul_comm (suzukiContinuousUpperFactor s + ε)]
                     exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he.le) (suzukiVProduct_pos _ _).le)

#print axioms uniform_upper

theorem source_upper_low {s : ℝ} (hs : 1 < s) (hs' : s ≤ 3) :
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude/s := by
  have he := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub jr1965Section13HatSourceContract hs hs'
  unfold suzukiContinuousUpperFactor
  apply (eq_div_iff (by linarith : s ≠ 0)).mpr
  nlinarith only [he]

theorem log_three_lower : (1098:ℝ)/1000 < Real.log 3 := by
  have he : Real.exp 1 ≤ (87:ℝ)/32 := by linarith only [Real.exp_one_lt_d9]
  have hpow : Real.exp (56/51:ℝ)^51 < (3:ℝ)^51 := calc
    _ = Real.exp 1 ^ 56 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    _ ≤ (87/32:ℝ)^56 := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ < _ := by norm_num
  have h : Real.exp (56/51:ℝ) < 3 := by
    by_contra! hn
    exact (not_le_of_gt hpow) (pow_le_pow_left₀ (by norm_num) hn _)
  have hlog := (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<3)).mpr h
  linarith

theorem source_lower_at_four : suzukiLowerSieveAmplitude*(1098/4000) ≤ suzukiContinuousLowerFactor 4 := by
  rw [TH8000Amplitude.at_four,suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    jr1965Section13HatSourceContract]
  nlinarith only [mul_le_mul_of_nonneg_left log_three_lower.le (Real.exp_pos Real.eulerMascheroniConstant).le]

#print axioms source_lower_at_four
#print axioms source_upper_low

end
end Chen39RosserFourBound
