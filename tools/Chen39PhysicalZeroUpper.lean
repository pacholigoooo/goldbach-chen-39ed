import Chen39ModFiveAP83Correlation
import Chen39PhysicalZeroCapacityDef

/-! A signed bound at the prescribed physical lag, using the capacity of genuine
prime pairs. The two affine arms use disjoint residue classes modulo five. -/

namespace Chen39PhysicalZeroUpper

open Chen39ModFiveAP83 Finset Filter MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section

def gapStart (i : Fin 2) (u : ℕ) : ℕ := 5 * u - (if i = 0 then 8 else 2)

def gapWeight (q : ℕ) : ℝ := phaseWeight q * phaseWeight (q + 6)

def physicalWindow (X : ℕ) : Finset ℕ := Ioc (uLower X) (uUpper X)

def physicalMass (i : Fin 2) (X : ℕ) : ℝ :=
  ∑ u ∈ physicalWindow X, gapWeight (gapStart i u)

theorem gap_weight_nonneg (q : ℕ) : 0 ≤ gapWeight q := by
  have hw (n : ℕ) : 0 ≤ phaseWeight n := by
    unfold phaseWeight
    split <;> simp [Real.log_natCast_nonneg]
  exact mul_nonneg (hw q) (hw (q+6))

theorem physical_mass_nonneg (i : Fin 2) (X : ℕ) : 0 ≤ physicalMass i X :=
  sum_nonneg fun u _ => gap_weight_nonneg (gapStart i u)

private theorem physical_window_bounds {X u : ℕ} (hX : 48 ≤ X)
    (hu : u ∈ physicalWindow X) :
    2 ≤ u ∧ (5*u-8)+6 ≤ X ∧ (5*u-2)+6 ≤ X := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hu
  unfold uLower at hlo
  unfold uUpper at hhi
  omega

private theorem gap_weight_le {q X : ℕ} (hqX : q+6 ≤ X) :
    gapWeight q ≤ Real.log (X : ℝ)^2 := by
  by_cases hq : q.Prime
  · by_cases hq' : (q+6).Prime
    · have h₁ : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have h₂ : (0 : ℝ) < ((q+6 : ℕ) : ℝ) := by exact_mod_cast hq'.pos
      have h₃ : (q : ℝ) ≤ X := by exact_mod_cast (show q ≤ X by omega)
      have h₄ : ((q+6 : ℕ) : ℝ) ≤ X := by exact_mod_cast hqX
      simp only [gapWeight,phaseWeight,hq,hq',ite_true,pow_two]
      exact mul_le_mul (Real.log_le_log h₁ h₃) (Real.log_le_log h₂ h₄)
        (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    · simpa [gapWeight,phaseWeight,hq'] using sq_nonneg (Real.log (X : ℝ))
  · simpa [gapWeight,phaseWeight,hq] using sq_nonneg (Real.log (X : ℝ))

private theorem weighted_sum_le_capacity {α : Type} [DecidableEq α] (S : Finset α)
    (X : ℕ) (start : α → ℕ) (hinj : Set.InjOn start (S : Set α))
    (hbound : ∀ x ∈ S, start x + 6 ≤ X) :
    ∑ x ∈ S, gapWeight (start x) ≤
      ((Chen39PhysicalZeroCapacity.primePairs X).card : ℝ) * Real.log (X : ℝ)^2 := by
  let good := S.filter (fun x => (start x).Prime ∧ (start x+6).Prime)
  have hsub : good.image start ⊆ Chen39PhysicalZeroCapacity.primePairs X := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨hxS,hp,hp'⟩ := mem_filter.mp hx
    have hqX := hbound x hxS
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hp'⟩
  have hgoodinj : Set.InjOn start (good : Set α) :=
    fun x hx y hy he => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  have hcard : good.card ≤ (Chen39PhysicalZeroCapacity.primePairs X).card := by
    rw [← card_image_of_injOn hgoodinj]
    exact card_le_card hsub
  calc
    _ = ∑ x ∈ good, gapWeight (start x) := by
      unfold good
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases h : (start x).Prime <;> by_cases h' : (start x+6).Prime <;>
        simp [gapWeight,phaseWeight,h,h']
    _ ≤ ∑ _x ∈ good, Real.log (X : ℝ)^2 := by
      exact sum_le_sum fun x hx => gap_weight_le (hbound x (mem_filter.mp hx).1)
    _ = (good.card : ℝ) * Real.log (X : ℝ)^2 := by
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

/-- Each genuine prime pair is charged at most once, across both physical arms. -/
theorem masses_le_capacity {X : ℕ} (hX : 48 ≤ X) :
    physicalMass 0 X + physicalMass 1 X ≤
      ((Chen39PhysicalZeroCapacity.primePairs X).card : ℝ) * Real.log (X : ℝ)^2 := by
  let S := (univ : Finset (Fin 2)) ×ˢ physicalWindow X
  let start (b : Fin 2 × ℕ) := gapStart b.1 b.2
  have hinj : Set.InjOn start (S : Set (Fin 2 × ℕ)) := by
    rintro ⟨i,u⟩ hi ⟨j,v⟩ hj he
    have hu := (physical_window_bounds hX (mem_product.mp hi).2).1
    have hv := (physical_window_bounds hX (mem_product.mp hj).2).1
    fin_cases i <;> fin_cases j <;> simp [start,gapStart] at he ⊢ <;> omega
  have hbound (b : Fin 2 × ℕ) (hb : b ∈ S) : start b + 6 ≤ X := by
    obtain ⟨i,u⟩ := b
    obtain ⟨_,h0,h1⟩ := physical_window_bounds hX (mem_product.mp hb).2
    fin_cases i
    · exact h0
    · exact h1
  have h := weighted_sum_le_capacity S X start hinj hbound
  rwa [show (∑ b ∈ S, gapWeight (start b)) =
    physicalMass 0 X + physicalMass 1 X by
      simp only [S,start,sum_product,physicalMass,Fin.sum_univ_two]] at h

private theorem lag_zero_integral (f : ℝ → ℂ) :
    lagCoefficient f 0 = ∫ t in (0 : ℝ)..1, f t := by
  rw [lag_coefficient_integral]
  simp only [Int.cast_zero,neg_zero,zero_mul,
    show GoldbachFourthMoment.phase 0 = 1 by simp [GoldbachFourthMoment.phase],one_mul]

def majorZero (i j : Arm) (L U : ℕ) : ℂ :=
  lagCoefficient ((commonMinor L U)ᶜ.indicator (cross i j L U)) 0

theorem major_add_minor (i j : Arm) (L U : ℕ) :
    majorZero i j L U + minorError i j L U 0 = lagCoefficient (cross i j L U) 0 := by
  have hc : Continuous (cross i j L U) :=
    (spectrum_cont i L U).mul (Complex.continuous_conj.comp (spectrum_cont j L U))
  have hi (S : Set ℝ) (hS : MeasurableSet S) :
      IntervalIntegrable (S.indicator (cross i j L U)) volume (0 : ℝ) 1 := by
    have h := hc.intervalIntegrable (μ:=volume) (0 : ℝ) 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
    exact h.indicator hS
  have hm := common_minor_measurable L U
  rw [majorZero,minorError,lag_zero_integral,lag_zero_integral,lag_zero_integral,
    ← intervalIntegral.integral_add (hi _ hm.compl) (hi _ hm)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ commonMinor L U <;> simp [ht]

theorem physical_zero_eq_masses {X : ℕ} (hX : 48 ≤ X) :
    lagCoefficient (cross 0 1 (uLower X) (uUpper X)) 0 = (physicalMass 0 X : ℂ) ∧
      lagCoefficient (cross 1 2 (uLower X) (uUpper X)) 0 = (physicalMass 1 X : ℂ) := by
  have hL : 2 ≤ uLower X := by unfold uLower; omega
  obtain ⟨hA,hB⟩ := two_gap_six_formulas (U:=uUpper X) hL
  constructor
  · rw [hA,physicalMass,Complex.ofReal_sum,physicalWindow]
    apply sum_congr rfl
    intro u hu
    have hu₂ := (physical_window_bounds hX hu).1
    change ((phaseWeight (5*u-8) * phaseWeight (5*u-2) : ℝ) : ℂ) =
      ((phaseWeight (5*u-8) * phaseWeight (5*u-8+6) : ℝ) : ℂ)
    rw [show 5*u-8+6 = 5*u-2 by omega]
  · rw [hB,physicalMass,Complex.ofReal_sum,physicalWindow]
    apply sum_congr rfl
    intro u hu
    have hu₂ := (physical_window_bounds hX hu).1
    change ((phaseWeight (5*u-2) * phaseWeight (5*u+4) : ℝ) : ℂ) =
      ((phaseWeight (5*u-2) * phaseWeight (5*u-2+6) : ℝ) : ℂ)
    rw [show 5*u-2+6 = 5*u+4 by omega]

def physicalMajor (i j : Arm) (X : ℕ) : ℝ :=
  (majorZero i j (uLower X) (uUpper X)).re

def physicalMinor (i j : Arm) (X : ℕ) : ℝ :=
  (minorError i j (uLower X) (uUpper X) 0).re

theorem physical_signed_split {X : ℕ} (hX : 48 ≤ X) :
    physicalMajor 0 1 X + physicalMinor 0 1 X = physicalMass 0 X ∧
      physicalMajor 1 2 X + physicalMinor 1 2 X = physicalMass 1 X := by
  obtain ⟨hA,hB⟩ := physical_zero_eq_masses hX
  have hsA := congrArg Complex.re ((major_add_minor 0 1 (uLower X) (uUpper X)).trans hA)
  have hsB := congrArg Complex.re ((major_add_minor 1 2 (uLower X) (uUpper X)).trans hB)
  exact ⟨by simpa only [physicalMajor,physicalMinor,Complex.add_re,Complex.ofReal_re] using hsA,
    by simpa only [physicalMajor,physicalMinor,Complex.add_re,Complex.ofReal_re] using hsB⟩

private theorem norm_minor_le {i j : Arm} {L U : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hfull : lagCoefficient (cross i j L U) 0 = (W : ℂ)) :
    ‖minorError i j L U 0‖ ≤ W + ‖majorZero i j L U‖ := by
  have hs := (major_add_minor i j L U).trans hfull
  rw [add_comm] at hs
  rw [eq_sub_of_add_eq hs]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW] using
    norm_sub_le (W : ℂ) (majorZero i j L U)

/-- A linear bound for the two major arc integrals suffices for the same order
of magnitude for the two complete complex minor arc coefficients. -/
theorem norm_minor_sum_le {X : ℕ} (hX : 48 ≤ X) :
    ‖minorError 0 1 (uLower X) (uUpper X) 0‖ +
      ‖minorError 1 2 (uLower X) (uUpper X) 0‖ ≤
      ((Chen39PhysicalZeroCapacity.primePairs X).card : ℝ) * Real.log (X : ℝ)^2 +
        (‖majorZero 0 1 (uLower X) (uUpper X)‖ + ‖majorZero 1 2 (uLower X) (uUpper X)‖) := by
  obtain ⟨hA,hB⟩ := physical_zero_eq_masses hX
  have hnA := norm_minor_le (physical_mass_nonneg 0 X) hA
  have hnB := norm_minor_le (physical_mass_nonneg 1 X) hB
  linarith only [hnA,hnB,masses_le_capacity hX]

/-- The two individual bounds and the joint bound use one upper-sieve constant.
The lower bounds allow cancellation of the entire major term. -/
def SignedBudget : Prop :=
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      -physicalMajor 0 1 X ≤ physicalMinor 0 1 X ∧
      -physicalMajor 1 2 X ≤ physicalMinor 1 2 X ∧
      physicalMinor 0 1 X ≤ K * X - physicalMajor 0 1 X ∧
      physicalMinor 1 2 X ≤ K * X - physicalMajor 1 2 X ∧
      physicalMinor 0 1 X + physicalMinor 1 2 X ≤
        K * X - (physicalMajor 0 1 X + physicalMajor 1 2 X)

theorem eventually_signed_minor_budget (hCapacity : Chen39PhysicalZeroCapacity.Bound) :
    SignedBudget := by
  unfold SignedBudget
  obtain ⟨K,hK,hCap⟩ := hCapacity
  refine ⟨K,hK,?_⟩
  filter_upwards [hCap,eventually_ge_atTop (48 : ℕ)] with X hcap hX
  have hmass := (masses_le_capacity hX).trans hcap
  obtain ⟨hA,hB⟩ := physical_signed_split hX
  have hnA := physical_mass_nonneg 0 X
  have hnB := physical_mass_nonneg 1 X
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

#print axioms masses_le_capacity
#print axioms major_add_minor
#print axioms physical_zero_eq_masses
#print axioms physical_signed_split
#print axioms norm_minor_sum_le
#print axioms eventually_signed_minor_budget

end
end Chen39PhysicalZeroUpper
