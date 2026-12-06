import Chen39CofactorBrunWeights

namespace Chen39CofactorBrunGap

open Finset FareyBrun ErdosStraus.BrunHooley
open Chen39CofactorBrunWeights
open scoped Classical
noncomputable section

/-- The observed excess of the nonnegative even Brun product over the
exact low-band indicator, paid from the model tail and the same BV error. -/
theorem observed_box_gap {m : ℕ} {β : Type*} (A : Finset β) (a : β → ℝ)
    (ha : ∀ u ∈ A, 0 ≤ a u) (P : Fin m → Finset ℕ) (hit : ℕ → β → Prop)
    (r : Fin m → ℕ) (g : ℕ → ℝ) {H D e : ℝ} (hH : 0 ≤ H)
    (hg : ∀ j p, p ∈ P j → 0 ≤ g p ∧ g p < 1)
    (hTail : (∑ j, ((∑ p ∈ P j, g p) ^ (2 * r j + 1) /
      ((2 * r j + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - g p))) ≤ e)
    (hRound : ∀ k : Fin m → ℕ, (∀ j, k j ≤ 2 * r j + 1) →
      |(∑ u ∈ A, a u * FareyBrun.box P (fun p => if hit p u then 1 else 0) k) -
        H * FareyBrun.box P g k| ≤ D) :
    let k := fun j => 2 * r j
    let V := ∏ j, ∏ p ∈ P j, (1 - g p)
    (∑ u ∈ A, a u * (FareyBrun.box P (fun p => if hit p u then 1 else 0) k -
      if ∀ p ∈ univ.biUnion P, ¬ hit p u then 1 else 0)) ≤
        H * V * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (m : ℝ)) * D := by
  intro k V
  have hV : 0 ≤ V := prod_nonneg (fun j _ => prod_nonneg (fun p hp => sub_nonneg.mpr (hg j p hp).2.le))
  have hUpper : FareyBrun.box P g k ≤ V * Real.exp e := by
    exact (product_truncation_upper P g hg r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTail) hV)
  have hGap : (∑ u ∈ A, a u * (FareyBrun.box P (fun p => if hit p u then 1 else 0) k -
    if ∀ p ∈ univ.biUnion P, ¬ hit p u then 1 else 0)) =
      (∑ u ∈ A, a u * FareyBrun.box P (fun p => if hit p u then 1 else 0) k) -
        siftedMass A a hit (univ.biUnion P) := by
    rw [siftedMass, sum_filter]
    simp_rw [mul_sub, sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro u hu
    split_ifs <;> ring
  have hObserved := (abs_le.mp (hRound k (fun _ => Nat.le_succ _))).2
  have hLower := weighted_lower A a ha P hit r g hH hg hTail hRound
  rw [Fintype.card_fin] at hLower
  rw [hGap]
  change H * (V * (1 - e * Real.exp e)) - (1 + 2 * (m : ℝ)) * D ≤ _ at hLower
  linarith only [hObserved, hLower, mul_le_mul_of_nonneg_left hUpper hH]

#print axioms observed_box_gap

end
end Chen39CofactorBrunGap
