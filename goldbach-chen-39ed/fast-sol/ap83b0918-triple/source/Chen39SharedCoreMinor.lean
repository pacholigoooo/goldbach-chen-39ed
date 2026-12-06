import Chen39AP83MixedAudit
import Chen39SharedCoreFourier

namespace Chen39ModFiveAP83

open Filter
open scoped Topology

theorem mod_three_minor_sup_of_official (h : InsideProgression.MinorSupInput) :
    Chen39AP83MixedAudit.ModThreeMinorSup := by
  obtain ⟨K,hK,N₀,h⟩ := h
  refine ⟨K,hK,N₀,?_⟩
  intro N hN hSize a ha hc t ht hm
  exact h N hN 3 (by decide) hSize a ha hc t ht hm

/-- The ordinary prime row and every affine row share one minor set. -/
theorem enlarged_bare_minor_sup_from_main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ Chen39AP83MixedAudit.enlargedMajor (uLower X) (uUpper X) →
      ‖coreSpectrum (uLower X) (uUpper X) t‖ ≤ C * (X : ℝ) / Real.log (X : ℝ)^4 ∧
      ∀ i : Arm, ‖spectrum i (uLower X) (uUpper X) t‖ ≤ C * (X : ℝ) / Real.log (X : ℝ)^4 := by
  obtain ⟨A,hA,hBare⟩ := Chen39AP83MixedAudit.physical_ordinary_minor_sup
    (mod_three_minor_sup_of_official (InsideProgression.uniform_of_grh LFunction_eq_zero_re))
  obtain ⟨B,hB,hAff⟩ := physical_minor_sup_from_main
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [hBare,hAff,eventually_ge_atTop (480 : ℕ)] with X h₀ h₁ hX t ht hm
  have hL : 4 < uLower X := by unfold uLower; omega
  have horig : t ∈ commonMinor (uLower X) (uUpper X) :=
    Chen39AP83MixedAudit.original_minor_of_enlarged hL hm
  have hAup : A * (X : ℝ) / Real.log (X : ℝ)^4 ≤ (A+B) * X / Real.log (X : ℝ)^4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le)
      (Nat.cast_nonneg X)) (by positivity)
  have hBup : B * (X : ℝ) / Real.log (X : ℝ)^4 ≤ (A+B) * X / Real.log (X : ℝ)^4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (Nat.cast_nonneg X)) (by positivity)
  exact ⟨(h₀ t ht hm).trans hAup,fun i => (h₁ i t ht horig).trans hBup⟩

#print axioms mod_three_minor_sup_of_official
#print axioms enlarged_bare_minor_sup_from_main

end Chen39ModFiveAP83
