import Chen39SwitchedStock

/-! Reduced-class error of a stock between the inside and outside box unions. -/

namespace Chen39CaiBoxSqueeze

open Finset Chen39SwitchedStock
open scoped Classical
noncomputable section

variable {α ι : Type*}

private theorem mass_mono {S T : Finset α} (h : S ⊆ T) (P : α → Prop) :
    mass S P ≤ mass T P := by
  rw [mass_eq_card, mass_eq_card]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))

private theorem mass_gap_le_card {S T : Finset α} (h : S ⊆ T) (P : α → Prop) :
    mass T P - mass S P ≤ ((T \ S).card : ℝ) := by
  have he : mass (T \ S) P + mass S P = mass T P := by
    unfold mass
    exact sum_sdiff h
  have hc : mass (T \ S) P ≤ ((T \ S).card : ℝ) := by
    rw [mass_eq_card]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  linarith only [he, hc]

/-- The error of the true stock uses only the inside and outside errors,
and one copy of the boundary mass divided by the totient. -/
theorem abs_unitError_of_sandwich {S T U : Finset α} (hST : S ⊆ T) (hTU : T ⊆ U)
    (t : α → ℕ) (d a : ℕ) :
    |unitError T t d a| ≤ max |unitError S t d a| |unitError U t d a| +
      ((U \ S).card : ℝ) / (d.totient : ℝ) := by
  let K := max |unitError S t d a| |unitError U t d a|
  have hlo : -K ≤ unitError S t d a := (neg_le_neg (le_max_left ..)).trans (neg_abs_le _)
  have hhi : unitError U t d a ≤ K := (le_abs_self _).trans (le_max_right ..)
  have hrST := mass_mono hST (fun x => t x ≡ a [MOD d])
  have hrTU := mass_mono hTU (fun x => t x ≡ a [MOD d])
  have hφ : 0 ≤ (d.totient : ℝ) := Nat.cast_nonneg _
  have huST := div_le_div_of_nonneg_right (mass_mono hST (fun x => (t x).Coprime d)) hφ
  have huTU := div_le_div_of_nonneg_right (mass_mono hTU (fun x => (t x).Coprime d)) hφ
  have hGap := div_le_div_of_nonneg_right
    (mass_gap_le_card (hST.trans hTU) (fun x => (t x).Coprime d)) hφ
  rw [sub_div] at hGap
  change |unitError T t d a| ≤ K + _
  apply abs_le.mpr
  unfold unitError at hlo hhi ⊢
  constructor
  · linarith only [hlo, hrST, huTU, hGap]
  · linarith only [hhi, hrTU, huST, hGap]

theorem abs_unitError_biUnion_le (I : Finset ι) (B : ι → Finset α)
    (hDisj : (I : Set ι).PairwiseDisjoint B) (t : α → ℕ) (d a : ℕ) :
    |unitError (I.biUnion B) t d a| ≤ ∑ i ∈ I, |unitError (B i) t d a| := by
  have hsum (P : α → Prop) : mass (I.biUnion B) P = ∑ i ∈ I, mass (B i) P := by
    unfold mass
    exact sum_biUnion hDisj
  unfold unitError
  rw [hsum, hsum, sum_div, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

#print axioms abs_unitError_of_sandwich
#print axioms abs_unitError_biUnion_le

end
end Chen39CaiBoxSqueeze
