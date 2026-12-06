import Mathlib

/-! Conversion of a progression minor-arc supremum into a mean square over
physical shifts. Both progressions use the same index coordinate. -/
namespace Chen39ProgressionMixedArc

open Finset Set MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section

def cross (A : Set ℝ) (S T : ℝ→ℂ) : ℝ→ℂ := A.indicator fun t => S t * conj (T t)

def lag (A : Set ℝ) (S T : ℝ→ℂ) (h : ℤ) : ℂ :=
  fourierCoeffOn (by norm_num : (0:ℝ)<1) (cross A S T) h

private theorem cross_memLp {A : Set ℝ} (hA : MeasurableSet A)
    {S T : ℝ→ℂ} (hS : Continuous S) (hT : Continuous T) :
    MemLp (cross A S T) 2 (volume.restrict (Set.Ioc 0 1)) := by
  let G := fun t => S t*conj (T t)
  have hc : Continuous G := hS.mul (Complex.continuous_conj.comp hT)
  obtain ⟨x,_,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ)≤1))
    hc.norm.continuousOn
  have hG : MemLp G 2 (volume.restrict (Set.Ioc 0 1)) := by
    apply MemLp.of_bound hc.aestronglyMeasurable ‖G x‖
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hmax ⟨ht.1.le,ht.2⟩
  exact hG.indicator hA.nullMeasurableSet

theorem mean_square {A : Set ℝ} (hA : MeasurableSet A) {S T : ℝ→ℂ}
    (hS : Continuous S) (hT : Continuous T) {K : ℝ}
    (hK : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ A → ‖S t‖ ≤ K) (H : Finset ℤ) :
    ∑ h ∈ H, ‖lag A S T h‖^2 ≤ K^2*∫ t in (0:ℝ)..1, ‖T t‖^2 := by
  have hP := hasSum_sq_fourierCoeffOn (by norm_num : (0:ℝ)<1) (cross_memLp hA hS hT)
  have hsub := sum_le_hasSum H (fun _ _ => sq_nonneg _) hP
  simp only [sub_zero,inv_one,one_smul] at hsub
  apply hsub.trans
  have hc : Continuous (fun t => ‖S t*conj (T t)‖^2) :=
    (hS.mul (Complex.continuous_conj.comp hT)).norm.pow 2
  have hind : IntervalIntegrable (fun t => ‖cross A S T t‖^2) volume (0:ℝ) 1 := by
    have heq : (fun t => ‖cross A S T t‖^2)=A.indicator (fun t => ‖S t*conj (T t)‖^2) := by
      funext t
      by_cases ht : t ∈ A <;> simp [cross,ht]
    rw [heq,intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hc.intervalIntegrable (μ:=volume) 0 1)).indicator hA
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hind
    ((continuous_const.mul (hT.norm.pow 2)).intervalIntegrable _ _)
  intro t ht
  by_cases ha : t ∈ A
  · simp only [cross,indicator_of_mem ha,norm_mul,Complex.norm_conj,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK t ht ha) 2) (sq_nonneg _)
  · simpa [cross,ha] using mul_nonneg (sq_nonneg K) (sq_nonneg ‖T t‖)

theorem exceptional_budget {A : Set ℝ} (hA : MeasurableSet A) {S T : ℝ→ℂ}
    (hS : Continuous S) (hT : Continuous T) {K : ℝ}
    (hK : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∈ A → ‖S t‖ ≤ K)
    (H : Finset ℤ) {s : ℝ} (hs : 0 ≤ s) :
    (((H.filter fun h => s ≤ ‖lag A S T h‖).card):ℝ)*s^2 ≤ K^2*∫ t in (0:ℝ)..1, ‖T t‖^2 := by
  let B := H.filter fun h => s ≤ ‖lag A S T h‖
  calc (B.card:ℝ)*s^2 = ∑ _h∈B,s^2 := by simp [nsmul_eq_mul]
       _ ≤ ∑ h∈B,‖lag A S T h‖^2 :=
         sum_le_sum (fun _ h => pow_le_pow_left₀ hs (mem_filter.mp h).2 2)
       _ ≤ ∑ h∈H,‖lag A S T h‖^2 :=
         sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
       _ ≤ _ := mean_square hA hS hT hK H

#print axioms mean_square
#print axioms exceptional_budget

end
end Chen39ProgressionMixedArc
