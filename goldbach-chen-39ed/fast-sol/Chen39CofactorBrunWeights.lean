import ChenSixRoughWindow

namespace Chen39CofactorBrunWeights

open Finset FareyBrun ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def intersectionMass (A : Finset β) (a : β → ℝ) (hit : ℕ → β → Prop)
    (s : Finset ℕ) : ℝ :=
  ∑ u ∈ A.filter (fun u => ∀ p ∈ s, hit p u), a u

def siftedMass (A : Finset β) (a : β → ℝ) (hit : ℕ → β → Prop)
    (s : Finset ℕ) : ℝ :=
  ∑ u ∈ A.filter (fun u => ∀ p ∈ s, ¬ hit p u), a u

omit [DecidableEq β] in
theorem weighted_box_mean (A : Finset β) (a : β → ℝ) (P : ι → Finset ℕ)
    (hit : ℕ → β → Prop) (k : ι → ℕ) (g : ℕ → ℝ) (H : ℝ)
    (E : ℕ → ℝ) (D : ℝ) (hE : ∀ d, 0 ≤ E d)
    (hPrime : ∀ j p, p ∈ P j → p.Prime)
    (hDisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (S : Finset ℕ) (hSupport : ∀ f ∈ choices P k, selectedProduct f ∈ S)
    (hRem : ∀ f ∈ choices P k,
      |intersectionMass A a hit (selected f) - H * ∏ p ∈ selected f, g p| ≤
        E (selectedProduct f)) (hSum : ∑ d ∈ S, E d ≤ D) :
    |(∑ u ∈ A, a u * box P (fun p => if hit p u then 1 else 0) k) - H * box P g k| ≤ D := by
  have hExpansion : (∑ u ∈ A, a u * box P (fun p => if hit p u then 1 else 0) k) =
      ∑ f ∈ choices P k, sign f * intersectionMass A a hit (selected f) := by
    simp only [FareyBrun.box, prod_truncation_eq_sum_choices, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f hf
    rw [intersectionMass, mul_sum, sum_filter]
    apply sum_congr rfl
    intro u hu
    rw [product_hit_indicator f (fun p => hit p u)]
    have he : (∀ j p, p ∈ f j → hit p u) ↔ ∀ p ∈ selected f, hit p u := by
      simp only [selected, mem_biUnion, mem_univ, true_and]
      grind
    simp only [he]
    split_ifs <;> ring
  rw [hExpansion, FareyBrun.box, prod_truncation_eq_sum_choices, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ f ∈ choices P k, E (selectedProduct f) := by
      apply sum_le_sum
      intro f hf
      have hg : (∏ j, ∏ p ∈ f j, g p) = ∏ p ∈ selected f, g p := by
        symm
        apply prod_biUnion
        intro i _ j _ hij
        exact (hDisj hij).mono (mem_choices.mp hf i).1 (mem_choices.mp hf j).1
      rw [hg, show sign f * intersectionMass A a hit (selected f) -
        H * (sign f * ∏ p ∈ selected f, g p) = sign f *
          (intersectionMass A a hit (selected f) - H * ∏ p ∈ selected f, g p) by ring,
        abs_mul, abs_sign, one_mul]
      exact hRem f hf
    _ = ∑ d ∈ (choices P k).image selectedProduct, E d :=
      (sum_image (choices_product_injOn P hPrime hDisj k)).symm
    _ ≤ ∑ d ∈ S, E d := sum_le_sum_of_subset_of_nonneg
      (by simpa only [image_subset_iff] using hSupport) (fun d _ _ => hE d)
    _ ≤ D := hSum

omit [DecidableEq β] in
theorem weighted_lower (A : Finset β) (a : β → ℝ) (ha : ∀ u ∈ A, 0 ≤ a u)
    (P : ι → Finset ℕ) (hit : ℕ → β → Prop) (r : ι → ℕ) (g : ℕ → ℝ)
    {H D e : ℝ} (hH : 0 ≤ H)
    (hg : ∀ j p, p ∈ P j → 0 ≤ g p ∧ g p < 1)
    (hTail : (∑ j, ((∑ p ∈ P j, g p) ^ (2 * r j + 1) /
      ((2 * r j + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - g p))) ≤ e)
    (hRound : ∀ k : ι → ℕ, (∀ j, k j ≤ 2 * r j + 1) →
      |(∑ u ∈ A, a u * box P (fun p => if hit p u then 1 else 0) k) - H * box P g k| ≤ D) :
    H * ((∏ j, ∏ p ∈ P j, (1 - g p)) * (1 - e * Real.exp e)) -
      (1 + 2 * (Fintype.card ι : ℝ)) * D ≤ siftedMass A a hit (univ.biUnion P) := by
  let k := fun j => 2 * r j
  let v := fun j => Function.update k j (k j + 1)
  let observed := fun l => ∑ u ∈ A, a u * box P (fun p => if hit p u then 1 else 0) l
  let model := fun l => H * box P g l
  have hBase : -D ≤ observed k - model k ∧ observed k - model k ≤ D :=
    abs_le.mp (hRound k (fun _ => Nat.le_succ _))
  have hOn (j : ι) : -D ≤ observed (v j) - model (v j) := by
    apply (abs_le.mp (hRound _ ?_)).1
    intro i
    by_cases hi : i = j
    · subst i; simp [v, k]
    · simp [v, k, hi]
  have hOne (j : ι) : observed k - observed (v j) ≤ model k - model (v j) + 2 * D := by
    linarith only [hBase.2, hOn j]
  have hTotal := sum_le_sum (s := univ) (fun j _ => hOne j)
  rw [sum_add_distrib] at hTotal
  simp only [sum_const, card_univ, nsmul_eq_mul] at hTotal
  have hPoint : (∑ u ∈ A, a u * lower P (fun p => if hit p u then 1 else 0) r) ≤
      siftedMass A a hit (univ.biUnion P) := by
    rw [siftedMass, sum_filter]
    apply sum_le_sum
    intro u hu
    have h := mul_le_mul_of_nonneg_left (lower_indicator P (fun p => hit p u) r) (ha u hu)
    have he : (∀ j p, p ∈ P j → ¬ hit p u) ↔ ∀ p ∈ univ.biUnion P, ¬ hit p u := by
      simp only [mem_biUnion, mem_univ, true_and]
      grind
    simp only [he] at h
    exact h.trans_eq (by split_ifs <;> ring)
  apply (sub_le_sub_right (mul_le_mul_of_nonneg_left (lower_model P r g hg e hTail) hH) _).trans
  apply le_trans _ hPoint
  have hM : H * lower P g r = model k - ∑ j, (model k - model (v j)) := by
    simp only [lower, model, k, v, mul_sub, mul_sum]
  have hO : (∑ u ∈ A, a u * lower P (fun p => if hit p u then 1 else 0) r) =
      observed k - ∑ j, (observed k - observed (v j)) := by
    simp only [lower, observed, k, v, mul_sub, mul_sum, sum_sub_distrib]
    rw [sum_comm (s := A), sum_comm (s := A)]
  rw [hM, hO]
  linarith only [hBase.1, hTotal]

end
end Chen39CofactorBrunWeights
