import Chen39SharedCoreFourier

namespace Chen39ModFiveAP83

open Filter Finset MeasureTheory
open GoldbachFourthMoment (phase)
open scoped Classical ComplexConjugate
noncomputable section

open private Chen39ModFiveAP83.masked_cross_energy from Chen39ModFiveAP83Correlation

def pairCoefficient (j : Arm) (L U u : ℕ) : ℂ :=
  coreCoefficient L U u * conj (coefficient j L U u)

def pairSpectrum (j : Arm) (L U : ℕ) (x : ℝ) : ℂ :=
  GoldbachWindow.poly (U+1) (pairCoefficient j L U) x

theorem inner_triple_integral (i j : Arm) (L U : ℕ) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, tripleIntegrand i j L U x y) =
      spectrum i L U x * conj (pairSpectrum j L U x) := by
  unfold tripleIntegrand
  simp_rw [show ∀ x y : ℝ, -x-y = -(x+y) by intros; ring, coreSpectrum_neg]
  exact triple_poly_inner (U+1) (coreCoefficient L U) (coefficient i L U) (coefficient j L U) x

def affineLag (A : Set ℝ) (i j : Arm) (L U : ℕ) (h : ℤ) : ℂ :=
  lagCoefficient (A.indicator (fun x => ∫ y in (0 : ℝ)..1,
    tripleIntegrand i j L U x y)) h

theorem affine_lag_integral (A : Set ℝ) (i j : Arm) (L U : ℕ) (h : ℤ) :
    affineLag A i j L U h = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      phase (-(h : ℝ) * x) * A.indicator (fun z => tripleIntegrand i j L U z y) x := by
  rw [affineLag,lag_coefficient_integral]
  apply intervalIntegral.integral_congr
  intro x _
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx,intervalIntegral.integral_const_mul]
  · simp [Set.indicator_of_notMem hx]

theorem masked_triple_lag_energy (A : Set ℝ) (hA : MeasurableSet A)
    (i j : Arm) (L U : ℕ) (s : Finset ℤ) {K : ℝ}
    (hSup : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ A → ‖spectrum i L U x‖ ≤ K) :
    (∑ h ∈ s, ‖affineLag A i j L U h‖ ^ 2) ≤
      K ^ 2 * (∑ u ∈ range (U+1), ‖pairCoefficient j L U u‖ ^ 2) := by
  have hp : Continuous (pairSpectrum j L U) := by
    unfold pairSpectrum GoldbachWindow.poly phase
    fun_prop
  have h := Chen39ModFiveAP83.masked_cross_energy s A hA (spectrum_cont i L U) hp hSup
  change _ ≤ K ^ 2 * (∫ x in (0 : ℝ)..1,
    ‖GoldbachWindow.poly (U+1) (pairCoefficient j L U) x‖ ^ 2) at h
  rw [GoldbachWindow.parseval] at h
  simpa only [affineLag,inner_triple_integral] using h

private theorem core_coefficient_bound {L U X u : ℕ} (hU : U ≤ X) :
    ‖coreCoefficient L U u‖ ≤ Real.log (X : ℝ) := by
  by_cases hu : u ∈ Ioc L U
  · rw [coreCoefficient,ite_eq_left hu,phaseWeight]
    by_cases hp : u.Prime
    · rw [ite_eq_left hp,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg u)]
      exact Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast (mem_Ioc.mp hu).2.trans hU)
    · rw [ite_eq_right hp,Complex.ofReal_zero,norm_zero]
      exact Real.log_natCast_nonneg X
  · rw [coreCoefficient,ite_eq_right hu,norm_zero]
    exact Real.log_natCast_nonneg X

theorem physical_pair_energy {X : ℕ} (hX : 240 ≤ X) (j : Arm) :
    (∑ u ∈ range (uUpper X+1), ‖pairCoefficient j (uLower X) (uUpper X) u‖ ^ 2) ≤
      Real.log 4 * (X : ℝ) * Real.log (X : ℝ) ^ 3 := by
  have hU : uUpper X ≤ X := by unfold uUpper; omega
  calc
    _ ≤ ∑ u ∈ range (uUpper X+1),
        Real.log (X : ℝ) ^ 2 * ‖coefficient j (uLower X) (uUpper X) u‖ ^ 2 := by
      apply sum_le_sum
      intro u _
      rw [pairCoefficient,norm_mul,Complex.norm_conj,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (core_coefficient_bound hU) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (physical_coefficient_energy hX j)
        (sq_nonneg _)).trans_eq (by ring)

theorem physical_affine_minor_lag_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (i j : Arm) (s : Finset ℤ),
      (∑ h ∈ s, ‖affineLag (commonMinor (uLower X) (uUpper X))
        i j (uLower X) (uUpper X) h‖ ^ 2) ≤
          C * (X : ℝ) ^ 3 / Real.log (X : ℝ) ^ 5 := by
  obtain ⟨K,hK,h⟩ := physical_minor_sup_from_main
  refine ⟨K^2 * Real.log 4, mul_pos (pow_pos hK _) (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [h,eventually_ge_atTop (240 : ℕ)] with X hX h240 i j s
  let A := commonMinor (uLower X) (uUpper X)
  refine (masked_triple_lag_energy A (common_minor_measurable _ _)
    i j (uLower X) (uUpper X) s (hX i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (physical_pair_energy h240 j) (sq_nonneg _)).trans_eq ?_
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  field_simp [(Real.log_pos hXr).ne']

#print axioms affine_lag_integral
#print axioms physical_affine_minor_lag_energy

end
end Chen39ModFiveAP83
