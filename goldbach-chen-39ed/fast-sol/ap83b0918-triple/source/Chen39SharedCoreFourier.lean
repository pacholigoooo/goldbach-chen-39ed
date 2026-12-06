import Chen39ModFiveAP83Correlation

namespace Chen39ModFiveAP83

open Finset MeasureTheory
open GoldbachFourthMoment (phase phase_add)
open scoped Classical ComplexConjugate
noncomputable section

open private Chen39ModFiveAP83.poly_cross_zero from Chen39ModFiveAP83Correlation
open private GoldbachWindow.phase_conj from Conjectures.Goldbach.FrontierGrhMediumZones

private theorem poly_translate (N : ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    GoldbachWindow.poly N a (x+y) =
      GoldbachWindow.poly N (fun k => a k * phase ((k : ℝ) * x)) y := by
  unfold GoldbachWindow.poly
  apply sum_congr rfl
  intro k _
  rw [mul_add,phase_add,mul_assoc]

theorem triple_poly_inner (N : ℕ) (a b c : ℕ → ℂ) (x : ℝ) :
    (∫ y in (0 : ℝ)..1, GoldbachWindow.poly N b x *
        (GoldbachWindow.poly N c y * conj (GoldbachWindow.poly N a (x+y)))) =
      GoldbachWindow.poly N b x *
        conj (GoldbachWindow.poly N (fun k => a k * conj (c k)) x) := by
  rw [intervalIntegral.integral_const_mul]
  simp_rw [poly_translate N a x]
  rw [Chen39ModFiveAP83.poly_cross_zero]
  apply congrArg (GoldbachWindow.poly N b x * ·)
  unfold GoldbachWindow.poly
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simp only [map_mul,starRingEnd_apply,star_star]
  ring

/-- The physical indices of all three coefficient lists coincide. -/
theorem triple_poly_integral (N : ℕ) (a b c : ℕ → ℂ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      GoldbachWindow.poly N b x * (GoldbachWindow.poly N c y *
        conj (GoldbachWindow.poly N a (x+y)))) =
      ∑ k ∈ range N, b k * (c k * conj (a k)) := by
  simp_rw [triple_poly_inner N a b c]
  rw [Chen39ModFiveAP83.poly_cross_zero]
  apply sum_congr rfl
  intro k _
  simp only [map_mul,starRingEnd_apply,star_star]
  ring

def coreCoefficient (L U u : ℕ) : ℂ :=
  if u ∈ Ioc L U then (phaseWeight u : ℂ) else 0

def coreSpectrum (L U : ℕ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (U+1) (coreCoefficient L U) t

theorem coreSpectrum_neg (L U : ℕ) (t : ℝ) :
    coreSpectrum L U (-t) = conj (coreSpectrum L U t) := by
  unfold coreSpectrum GoldbachWindow.poly
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  simp only [map_mul,GoldbachWindow.phase_conj]
  rw [mul_neg,show conj (coreCoefficient L U k) = coreCoefficient L U k by
    unfold coreCoefficient
    by_cases hk : k ∈ Ioc L U
    · rw [ite_eq_left hk,Complex.conj_ofReal]
    · simp [hk]]

def tripleIntegrand (i j : Arm) (L U : ℕ) (x y : ℝ) : ℂ :=
  spectrum i L U x * (spectrum j L U y * coreSpectrum L U (-x-y))

theorem triple_fourier (i j : Arm) (L U : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tripleIntegrand i j L U x y) =
      ∑ u ∈ Ioc L U,
        ((phaseWeight (argument i u) * (phaseWeight (argument j u) * phaseWeight u) : ℝ) : ℂ) := by
  have h : ((range (U+1)).filter (· ∈ Ioc L U)) = Ioc L U := by
    ext u
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  unfold tripleIntegrand
  simp_rw [show ∀ x y : ℝ, -x-y = -(x+y) by intros; ring, coreSpectrum_neg]
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    GoldbachWindow.poly (U+1) (coefficient i L U) x *
      (GoldbachWindow.poly (U+1) (coefficient j L U) y *
        conj (GoldbachWindow.poly (U+1) (coreCoefficient L U) (x+y)))) = _
  rw [triple_poly_integral,← h,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ Ioc L U
  · have hc (a : Arm) : coefficient a L U u = (phaseWeight (argument a u) : ℂ) := by
      rw [coefficient,ite_eq_left hu]
      rfl
    rw [hc i,hc j,coreCoefficient,ite_eq_left hu,Complex.conj_ofReal,
      ite_eq_left hu,Complex.ofReal_mul,Complex.ofReal_mul]
  · simp [coefficient,hu]

/-- The two shared-core counts on one physical window. -/
theorem two_core_triples {L U : ℕ} (hL : 2 ≤ L) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tripleIntegrand 1 0 L U x y) =
      (∑ u ∈ Ioc L U, ((phaseWeight (5*u-2) * (phaseWeight (5*u-8) * phaseWeight u) : ℝ) : ℂ)) ∧
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, tripleIntegrand 1 2 L U x y) =
      ∑ u ∈ Ioc L U, ((phaseWeight (5*u-2) * (phaseWeight (5*u+4) * phaseWeight u) : ℝ) : ℂ) := by
  constructor
  · rw [triple_fourier]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hA,hT,_⟩ := actual_arguments (hL.trans (mem_Ioc.mp hu).1.le)
    rw [hA,hT]
  · rw [triple_fourier]
    apply sum_congr rfl
    intro u hu
    obtain ⟨_,hT,hB⟩ := actual_arguments (hL.trans (mem_Ioc.mp hu).1.le)
    rw [hT,hB]

#print axioms triple_poly_integral
#print axioms two_core_triples

end
end Chen39ModFiveAP83
