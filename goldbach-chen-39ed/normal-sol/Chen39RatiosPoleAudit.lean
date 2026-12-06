import Conjectures.Goldbach.RatiosUniformPrimePairs
import Conjectures.Goldbach.RatiosPrimeConductorPointwise
import Conjectures.Goldbach.RatiosConditionalPointwise

/-! The pole convention in the frozen Ratios inputs, checked against pinned source. -/

namespace Chen39RatiosPoleAudit

open Filter
open scoped Topology
open private RatiosPointwiseProof.ratiosPremise_false from Conjectures.Goldbach.RatiosConditionalPointwise

theorem raw_reciprocal_nonzero_at_one : (riemannZeta 1)⁻¹ ≠ 0 :=
  inv_ne_zero riemannZeta_one_ne_zero

theorem reciprocal_limit_at_pole :
    Tendsto (fun s : ℂ => (riemannZeta s)⁻¹) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
  have hn : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℂ => s - 1) 1 := continuousAt_id.sub continuousAt_const
    simpa only [ContinuousWithinAt, sub_self] using h.continuousWithinAt (s := ({1} : Set ℂ)ᶜ)
  have hDiv := hn.div riemannZeta_residue_one (by norm_num : (1 : ℂ) ≠ 0)
  rw [zero_div] at hDiv
  refine hDiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 1 at hs
  change (s - 1) / ((s - 1) * riemannZeta s) = (riemannZeta s)⁻¹
  by_cases hz : riemannZeta s = 0
  · simp [hz]
  · field_simp [sub_ne_zero.mpr hs, hz]

noncomputable def poleSafeReciprocal : ℂ → ℂ :=
  Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0

theorem poleSafeReciprocal_continuous_at_one : ContinuousAt poleSafeReciprocal 1 := by
  simpa only [poleSafeReciprocal, continuousAt_update_same] using reciprocal_limit_at_pole

noncomputable def poleSafeZ1 (a b c d : ℂ) : ℂ :=
  riemannZeta (a + b) * riemannZeta (c + d) * poleSafeReciprocal (a + d) *
    poleSafeReciprocal (b + c) * RatiosZetaInconsistent.A1d a b c d

/-- This corrects the specific equal-shifts coefficient used in the contradiction. -/
theorem poleSafe_dual_coefficient_zero (s : ℂ) : poleSafeZ1 (1 - s) (1 - s) s s = 0 := by
  simp [poleSafeZ1, poleSafeReciprocal]

theorem pointwise_frozen_premise_impossible (ω : ℝ) (hω : 0 < ω) :
    ¬ RatiosPointwiseProof.ratiosPremise ω := by
  exact RatiosPointwiseProof.ratiosPremise_false ω hω

theorem prime_conductor_frozen_premise_impossible (ω : ℝ) (hω : 0 < ω) :
    ¬ RatiosDiagonal.frozenPrimeRatiosPremise ω :=
  RatiosDiagonal.frozenPrimeRatiosPremise_false ω hω

#print axioms Conjectures.Goldbach.RatiosUniformPrimePairs
#print axioms poleSafe_dual_coefficient_zero
#print axioms poleSafeReciprocal_continuous_at_one
#print axioms pointwise_frozen_premise_impossible
#print axioms prime_conductor_frozen_premise_impossible

end Chen39RatiosPoleAudit
