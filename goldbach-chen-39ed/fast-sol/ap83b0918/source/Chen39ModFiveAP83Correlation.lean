import Chen39ModFiveAP83Physical
import Mathlib.Analysis.Fourier.AddCircle

/-! Zero-lag diagonal and finite moving-lag energy, with the two rows
kept on the same physical index. -/

namespace Chen39ModFiveAP83

open Filter Finset MeasureTheory
open GoldbachFourthMoment (phase phase_add)
open scoped Classical ComplexConjugate
noncomputable section

open private GoldbachWindow.mode_integral GoldbachWindow.phase_conj from
  Conjectures.Goldbach.FrontierGrhMediumZones

def phaseWeight (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) else 0

private theorem poly_cont (N : ℕ) (b : ℕ → ℂ) : Continuous (GoldbachWindow.poly N b) := by
  unfold GoldbachWindow.poly phase
  fun_prop

theorem spectrum_cont (i : Arm) (L U : ℕ) : Continuous (spectrum i L U) :=
  poly_cont _ _

def cross (i j : Arm) (L U : ℕ) (t : ℝ) : ℂ :=
  spectrum i L U t * conj (spectrum j L U t)

def lagCoefficient (G : ℝ → ℂ) (h : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (0 : ℝ) < 1) G h

theorem lag_coefficient_integral (G : ℝ → ℂ) (h : ℤ) :
    lagCoefficient G h = ∫ t in (0 : ℝ)..1, phase (-(h : ℝ) * t) * G t := by
  change fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one) G h = _
  rw [fourierCoeffOn_eq_integral G h (show (0 : ℝ) < 1 from zero_lt_one)]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul]
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg (fun z : ℂ => z * G t)
  rw [fourier_coe_apply,sub_zero,Complex.ofReal_one,div_one]
  unfold phase
  apply congrArg Complex.exp
  push_cast
  ring

private theorem poly_cross_zero (N : ℕ) (b c : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, GoldbachWindow.poly N b t * conj (GoldbachWindow.poly N c t)) =
      ∑ k ∈ range N, b k * conj (c k) := by
  let term (k j : ℕ) (t : ℝ) :=
    (b k * conj (c j)) * phase ((((k : ℤ) - (j : ℤ)) : ℝ) * t)
  have hc (k j : ℕ) : Continuous (term k j) := by
    unfold term phase
    fun_prop
  have he (t : ℝ) : GoldbachWindow.poly N b t * conj (GoldbachWindow.poly N c t) =
      ∑ k ∈ range N, ∑ j ∈ range N, term k j t := by
    simp only [GoldbachWindow.poly,map_sum,sum_mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    simp only [term,map_mul,GoldbachWindow.phase_conj,Int.cast_natCast]
    rw [show ((k : ℝ) - (j : ℝ))*t = (k : ℝ)*t + -((j : ℝ)*t) by ring,phase_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (continuous_finsetSum _ fun j _ => hc k j).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hc k j).intervalIntegrable _ _)]
  have hm (j : ℕ) : (∫ t in (0 : ℝ)..1, term k j t) =
      (b k * conj (c j)) * (if k = j then 1 else 0) := by
    have hmode : (∫ t in (0 : ℝ)..1, phase (((k : ℝ) - (j : ℝ)) * t)) =
        if k = j then 1 else 0 := by
      simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero,Int.ofNat_inj] using
        GoldbachWindow.mode_integral ((k : ℤ) - (j : ℤ))
    unfold term
    rw [intervalIntegral.integral_const_mul]
    exact congrArg ((b k * conj (c j)) * ·) hmode
  simp only [hm]
  rw [sum_eq_single_of_mem k hk]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem same_u_formula (i j : Arm) (L U : ℕ) :
    lagCoefficient (cross i j L U) 0 =
      ∑ u ∈ Ioc L U, ((phaseWeight (argument i u) * phaseWeight (argument j u) : ℝ) : ℂ) := by
  have h : (range (U+1)).filter (· ∈ Ioc L U) = Ioc L U := by
    ext u
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [lag_coefficient_integral]
  simp only [Int.cast_zero,neg_zero,zero_mul,show phase 0 = 1 by simp [phase],one_mul]
  change (∫ t in (0 : ℝ)..1, GoldbachWindow.poly (U+1) (coefficient i L U) t *
    conj (GoldbachWindow.poly (U+1) (coefficient j L U) t)) = _
  rw [poly_cross_zero,← h,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ Ioc L U
  · have hc (a : Arm) : coefficient a L U u = (phaseWeight (argument a u) : ℂ) := by
      rw [coefficient,ite_eq_left hu]
      rfl
    rw [hc i,hc j,Complex.conj_ofReal,Complex.ofReal_mul,ite_eq_left hu]
  · simp [coefficient,hu]

theorem two_gap_six_formulas {L U : ℕ} (hL : 2 ≤ L) :
    lagCoefficient (cross 0 1 L U) 0 =
        ∑ u ∈ Ioc L U, ((phaseWeight (5*u-8) * phaseWeight (5*u-2) : ℝ) : ℂ) ∧
      lagCoefficient (cross 1 2 L U) 0 =
        ∑ u ∈ Ioc L U, ((phaseWeight (5*u-2) * phaseWeight (5*u+4) : ℝ) : ℂ) := by
  constructor
  · rw [same_u_formula]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hA,hB,_⟩ := actual_arguments (hL.trans (mem_Ioc.mp hu).1.le)
    rw [hA,hB]
  · rw [same_u_formula]
    apply sum_congr rfl
    intro u hu
    obtain ⟨_,hB,hC⟩ := actual_arguments (hL.trans (mem_Ioc.mp hu).1.le)
    rw [hB,hC]

private theorem masked_cross_energy (s : Finset ℤ) (A : Set ℝ) {f g : ℝ → ℂ} {K : ℝ}
    (hA : MeasurableSet A) (hf : Continuous f) (hg : Continuous g)
    (hSup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ A → ‖f t‖ ≤ K) :
    (∑ h ∈ s, ‖lagCoefficient (A.indicator (fun t => f t * conj (g t))) h‖ ^ 2) ≤
      K ^ 2 * (∫ t in (0 : ℝ)..1, ‖g t‖^2) := by
  let G : ℝ → ℂ := fun t => f t * conj (g t)
  let masked := A.indicator G
  have hG : Continuous G := hf.mul (Complex.continuous_conj.comp hg)
  have hd : ∀ t, ‖masked t‖ ^ 2 = A.indicator (fun t => ‖G t‖ ^ 2) t := by
    intro t
    by_cases ht : t ∈ A <;> simp [masked,ht]
  have hfint : IntervalIntegrable (fun t => ‖masked t‖ ^ 2) volume (0 : ℝ) 1 := by
    simp_rw [hd]
    have hInt := (hG.norm.pow 2).intervalIntegrable (μ:=volume) (0 : ℝ) 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hInt ⊢
    exact hInt.indicator hA
  have hgint : IntervalIntegrable (fun t => K ^ 2 * ‖g t‖ ^ 2) volume (0 : ℝ) 1 :=
    (continuous_const.mul (hg.norm.pow 2)).intervalIntegrable _ _
  have hE : (∫ t in (0 : ℝ)..1, ‖masked t‖ ^ 2) ≤ K ^ 2 * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hfint hgint
    intro t ht
    by_cases ha : t ∈ A
    · dsimp [masked,G]
      rw [Set.indicator_of_mem ha,norm_mul,Complex.norm_conj,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hSup t ht ha) 2) (sq_nonneg _)
    · simp only [masked,Set.indicator_of_notMem ha,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (hG.norm.continuousOn :
    ContinuousOn (fun t => ‖G t‖) (Set.Icc (0 : ℝ) 1))
  let : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hLp : MemLp masked 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply MemLp.of_bound (hG.measurable.indicator hA).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact (norm_indicator_le_norm_self (s:=A) G t).trans
      (hC ⟨t,Set.Ioc_subset_Icc_self ht,rfl⟩)
  have hParseval := hasSum_sq_fourierCoeffOn (by norm_num : (0 : ℝ)<1) hLp
  calc
    _ ≤ ∑' h : ℤ, ‖lagCoefficient masked h‖ ^ 2 :=
      hParseval.summable.sum_le_tsum s (fun h _ => sq_nonneg ‖lagCoefficient masked h‖)
    _ = _ := by
      simpa only [lagCoefficient,sub_zero,inv_one,one_smul] using hParseval.tsum_eq
    _ ≤ _ := hE

def minorError (i j : Arm) (L U : ℕ) (h : ℤ) : ℂ :=
  lagCoefficient ((commonMinor L U).indicator (cross i j L U)) h

theorem minor_lag_energy (i j : Arm) (L U : ℕ) (s : Finset ℤ) {K : ℝ}
    (hSup : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ commonMinor L U → ‖spectrum i L U t‖ ≤ K) :
    (∑ h ∈ s, ‖minorError i j L U h‖ ^ 2) ≤
      K ^ 2 * (∑ u ∈ range (U+1), ‖coefficient j L U u‖ ^ 2) := by
  have h := masked_cross_energy s (commonMinor L U) (common_minor_measurable L U)
    (spectrum_cont i L U) (spectrum_cont j L U) hSup
  change _ ≤ K ^ 2 * (∫ t in (0 : ℝ)..1,
    ‖GoldbachWindow.poly (U+1) (coefficient j L U) t‖ ^ 2) at h
  rw [GoldbachWindow.parseval] at h
  exact h

theorem physical_minor_lag_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (i j : Arm) (s : Finset ℤ),
      (∑ h ∈ s, ‖minorError i j (uLower X) (uUpper X) h‖ ^ 2) ≤
        C * (X : ℝ) ^ 3 / Real.log (X : ℝ) ^ 7 := by
  obtain ⟨K,hK,h⟩ := physical_minor_sup_from_main
  refine ⟨K^2 * Real.log 4, mul_pos (pow_pos hK _) (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [h, eventually_ge_atTop (240 : ℕ)] with X hX h240 i j s
  refine (minor_lag_energy i j (uLower X) (uUpper X) s (hX i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (physical_coefficient_energy h240 j) (sq_nonneg _)).trans_eq ?_
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  field_simp [(Real.log_pos hXr).ne']

#print axioms lag_coefficient_integral
#print axioms two_gap_six_formulas
#print axioms minor_lag_energy
#print axioms physical_minor_lag_energy

end
end Chen39ModFiveAP83
