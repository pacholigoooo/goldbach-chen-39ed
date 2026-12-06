import Chen39CompanionJ2Support

/-! A finite large-values inequality for two actual candidate pools.
The high-frequency costs may be supplied as separate exceptional sets or
as L² bounds. Mixed low-frequency control requires a positive-part bound.
-/

set_option autoImplicit false

namespace Chen39CompanionCentered

open Finset
open Chen39CompanionJ2Carrier Chen39CompanionJ2Support
open scoped Classical

noncomputable section

variable {ι : Type*}

/-- A deficit at least twice the margin forces either a large absolute
high-frequency term or a positive low-frequency deficit of that margin. -/
theorem low_large_of_small_high {m f l h τ : ℝ} (hModel : f + 2 * τ ≤ m)
    (hSplit : m - f = l + h) (hHigh : |h| < τ) : τ ≤ l := by
  have h' := (le_abs_self h).trans_lt hHigh
  linarith only [hModel,hSplit,h']

/-- The three actual large-value sets whose union contains double failure. -/
theorem double_failure_subset {T : Finset ι} {M₁ M₂ F₁ F₂ L₁ L₂ H₁ H₂ : ι→ℝ}
    {t₁ t₂ τ₁ τ₂ : ℝ}
    (hm : ∀ n∈T,t₁+2*τ₁≤M₁ n ∧ t₂+2*τ₂≤M₂ n)
    (hs : ∀ n∈T,M₁ n-F₁ n=L₁ n+H₁ n ∧ M₂ n-F₂ n=L₂ n+H₂ n) :
    T.filter (fun n => F₁ n≤t₁ ∧ F₂ n≤t₂) ⊆
      T.filter (fun n => τ₁≤|H₁ n|) ∪ T.filter (fun n => τ₂≤|H₂ n|) ∪
      T.filter (fun n => τ₁≤L₁ n ∧ τ₂≤L₂ n) := by
  intro n hn
  obtain ⟨hn,h₁,h₂⟩ := mem_filter.mp hn
  by_cases hh₁ : τ₁≤|H₁ n|
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn,hh₁⟩))
  by_cases hh₂ : τ₂≤|H₂ n|
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn,hh₂⟩))
  have hM := hm n hn
  have hS := hs n hn
  refine mem_union_right _ (mem_filter.mpr ⟨hn,?_,?_⟩)
  · exact low_large_of_small_high ((add_le_add h₁ le_rfl).trans hM.1) hS.1
      (lt_of_not_ge hh₁)
  · exact low_large_of_small_high ((add_le_add h₂ le_rfl).trans hM.2) hS.2
      (lt_of_not_ge hh₂)

private theorem low_double_card_le_positive_product {T : Finset ι} {L₁ L₂ : ι→ℝ}
    {τ₁ τ₂ : ℝ} (hτ₁ : 0<τ₁) (hτ₂ : 0<τ₂) :
    ((T.filter (fun n => τ₁≤L₁ n ∧ τ₂≤L₂ n)).card:ℝ) ≤
      (∑ n ∈ T,max (L₁ n) 0 * max (L₂ n) 0)/(τ₁*τ₂) := by
  apply (le_div_iff₀ (mul_pos hτ₁ hτ₂)).mpr
  rw [←nsmul_eq_mul,←sum_const]
  calc
    _ ≤ ∑ n ∈ T.filter (fun n => τ₁≤L₁ n ∧ τ₂≤L₂ n),
          max (L₁ n) 0 * max (L₂ n) 0 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hn
      exact mul_le_mul (h₁.trans (le_max_left ..)) (h₂.trans (le_max_left ..))
        hτ₂.le (le_max_right ..)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun n _ _ => mul_nonneg (le_max_right ..) (le_max_right ..))

private theorem abs_high_card_le_l2 {T : Finset ι} {H : ι→ℝ} {τ : ℝ} (hτ : 0<τ) :
    ((T.filter (fun n => τ≤|H n|)).card:ℝ) ≤ (∑ n ∈ T,(H n)^2)/τ^2 := by
  apply (le_div_iff₀ (pow_pos hτ 2)).mpr
  rw [←nsmul_eq_mul,←sum_const]
  calc
    _ ≤ ∑ n ∈ T.filter (fun n => τ≤|H n|),(H n)^2 := by
      apply sum_le_sum
      intro n hn
      have h := pow_le_pow_left₀ hτ.le (mem_filter.mp hn).2 2
      simpa only [sq_abs] using h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => sq_nonneg (H n))

/-- A high-frequency theorem giving exceptions directly needs only the mixed
positive-part low-frequency budget in the remaining step. -/
theorem double_failure_card_of_high_counts {T : Finset ι} {M₁ M₂ F₁ F₂ L₁ L₂ H₁ H₂ : ι→ℝ}
    {t₁ t₂ τ₁ τ₂ B₁ B₂ : ℝ} (hτ₁ : 0<τ₁) (hτ₂ : 0<τ₂)
    (hm : ∀ n∈T,t₁+2*τ₁≤M₁ n ∧ t₂+2*τ₂≤M₂ n)
    (hs : ∀ n∈T,M₁ n-F₁ n=L₁ n+H₁ n ∧ M₂ n-F₂ n=L₂ n+H₂ n)
    (h₁ : ((T.filter (fun n => τ₁≤|H₁ n|)).card:ℝ)≤B₁)
    (h₂ : ((T.filter (fun n => τ₂≤|H₂ n|)).card:ℝ)≤B₂) :
    ((T.filter (fun n => F₁ n≤t₁ ∧ F₂ n≤t₂)).card:ℝ) ≤
      B₁+B₂+(∑ n ∈ T,max (L₁ n) 0 * max (L₂ n) 0)/(τ₁*τ₂) := by
  let A₁ := T.filter (fun n => τ₁≤|H₁ n|)
  let A₂ := T.filter (fun n => τ₂≤|H₂ n|)
  let A₃ := T.filter (fun n => τ₁≤L₁ n ∧ τ₂≤L₂ n)
  let E := T.filter (fun n => F₁ n≤t₁ ∧ F₂ n≤t₂)
  have hSub : E⊆A₁∪A₂∪A₃ := double_failure_subset hm hs
  have hNat : E.card≤A₁.card+A₂.card+A₃.card := calc
    _ ≤ (A₁∪A₂∪A₃).card := card_le_card hSub
    _ ≤ (A₁∪A₂).card+A₃.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
  calc
    (E.card:ℝ) ≤ (A₁.card:ℝ)+(A₂.card:ℝ)+(A₃.card:ℝ) := by exact_mod_cast hNat
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) (low_double_card_le_positive_product hτ₁ hτ₂)

/-- This form can use Parseval or any independent L² estimates for the
two high-frequency errors. -/
theorem double_failure_card_of_high_l2 {T : Finset ι} {M₁ M₂ F₁ F₂ L₁ L₂ H₁ H₂ : ι→ℝ}
    {t₁ t₂ τ₁ τ₂ : ℝ} (hτ₁ : 0<τ₁) (hτ₂ : 0<τ₂)
    (hm : ∀ n∈T,t₁+2*τ₁≤M₁ n ∧ t₂+2*τ₂≤M₂ n)
    (hs : ∀ n∈T,M₁ n-F₁ n=L₁ n+H₁ n ∧ M₂ n-F₂ n=L₂ n+H₂ n) :
    ((T.filter (fun n => F₁ n≤t₁ ∧ F₂ n≤t₂)).card:ℝ) ≤
      (∑ n ∈ T,(H₁ n)^2)/τ₁^2+(∑ n ∈ T,(H₂ n)^2)/τ₂^2+
      (∑ n ∈ T,max (L₁ n) 0 * max (L₂ n) 0)/(τ₁*τ₂) :=
  double_failure_card_of_high_counts hτ₁ hτ₂ hm hs (abs_high_card_le_l2 hτ₁) (abs_high_card_le_l2 hτ₂)

/-- Apply the same test to the genuine hard-companion counts in arbitrary
actual pools, including different wheel classes or subwindows. The errors
are relative to predicted complete moments for these literal pools. -/
theorem hard_companions_double_failure_card {T : Finset ι} {S₁ S₂ : ι→Finset ℕ}
    {M₁ M₂ L₁ L₂ H₁ H₂ : ι→ℝ} {k₁ k₂ : ℕ} {τ₁ τ₂ B₁ B₂ : ℝ}
    (hτ₁ : 0<τ₁) (hτ₂ : 0<τ₂)
    (hData₁ : ∀ n∈T,∀q∈S₁ n,2<q ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8))
    (hData₂ : ∀ n∈T,∀q∈S₂ n,2<q ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8))
    (hm : ∀ n∈T,(2*Real.log 5)*(k₁:ℝ)+2*τ₁≤M₁ n ∧ (2*Real.log 5)*(k₂:ℝ)+2*τ₂≤M₂ n)
    (hs : ∀ n∈T,M₁ n-FullJoint (S₁ n)=L₁ n+H₁ n ∧ M₂ n-FullJoint (S₂ n)=L₂ n+H₂ n)
    (h₁ : ((T.filter (fun n => τ₁≤|H₁ n|)).card:ℝ)≤B₁)
    (h₂ : ((T.filter (fun n => τ₂≤|H₂ n|)).card:ℝ)≤B₂) :
    ((T.filter (fun n => (hardCompanions (S₁ n)).card≤k₁ ∧ (hardCompanions (S₂ n)).card≤k₂)).card:ℝ) ≤
      B₁+B₂+(∑ n ∈ T,max (L₁ n) 0 * max (L₂ n) 0)/(τ₁*τ₂) := by
  have hC : 0≤2*Real.log (5:ℝ) := by positivity
  apply le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (double_failure_card_of_high_counts hτ₁ hτ₂ hm hs h₁ h₂)
  intro n hn
  obtain ⟨hn,hk₁,hk₂⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn,?_,?_⟩
  · exact (hard_full_joint_le_true_count _ (hData₁ n hn)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₁) hC)
  · exact (hard_full_joint_le_true_count _ (hData₂ n hn)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk₂) hC)

end

end Chen39CompanionCentered

#print axioms Chen39CompanionCentered.double_failure_card_of_high_counts
#print axioms Chen39CompanionCentered.double_failure_card_of_high_l2
#print axioms Chen39CompanionCentered.hard_companions_double_failure_card
