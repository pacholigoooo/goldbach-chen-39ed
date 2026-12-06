import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! The exact finite comparison needed when introducing a low presieve
before the mixed-dimensional Selberg upper sieve. -/

namespace Chen39SelbergPresieve

open Finset
open scoped Classical
noncomputable section

def divisorMass (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) < z), ∏ p ∈ s, g p

theorem divisor_mass_split (L H : Finset ℕ) (g : ℕ → ℝ) (z : ℕ)
    (hLH : Disjoint L H) (hPos : ∀ p ∈ L ∪ H, 1 ≤ p) (hG : ∀ p ∈ L ∪ H, 0 ≤ g p) :
    divisorMass (L ∪ H) g z ≤ (∏ p ∈ L, (1 + g p)) * divisorMass H g z := by
  let A := (L ∪ H).powerset.filter (fun s => (∏ p ∈ s, p) < z)
  let B := H.powerset.filter (fun s => (∏ p ∈ s, p) < z)
  let f := fun s : Finset ℕ => (s ∩ L, s ∩ H)
  let W := fun x : Finset ℕ × Finset ℕ => (∏ p ∈ x.1, g p) * (∏ p ∈ x.2, g p)
  have hSplit {s : Finset ℕ} (hs : s ∈ A) : s ∩ L ∪ (s ∩ H) = s := by
    have hsub := mem_powerset.mp (mem_filter.mp hs).1
    ext p
    simp only [mem_union, mem_inter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hp
      exact (mem_union.mp (hsub hp)).elim (fun hp' => Or.inl ⟨hp, hp'⟩)
        (fun hp' => Or.inr ⟨hp, hp'⟩)
  have hf : Set.InjOn f (A : Set (Finset ℕ)) := by
    intro s hs t ht he
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    calc
      s = s ∩ L ∪ (s ∩ H) := (hSplit hs).symm
      _ = t ∩ L ∪ (t ∩ H) := by rw [show s ∩ L = t ∩ L from he₁, show s ∩ H = t ∩ H from he₂]
      _ = t := hSplit ht
  have hChoose : A.image f ⊆ L.powerset ×ˢ B := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    have hHigh : (∏ p ∈ s ∩ H, p) ≤ ∏ p ∈ s, p := by
      apply prod_le_prod_of_subset_of_one_le₀ inter_subset_left
      · exact fun _ _ => Nat.zero_le _
      · intro p hp _
        exact hPos p (mem_powerset.mp (mem_filter.mp hs).1 hp)
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hHigh.trans_lt (mem_filter.mp hs).2⟩⟩
  have hWeight (s : Finset ℕ) (hs : s ∈ A) : (∏ p ∈ s, g p) = W (f s) := by
    have hD : Disjoint (s ∩ L) (s ∩ H) := hLH.mono inter_subset_right inter_subset_right
    change (∏ p ∈ s, g p) = (∏ p ∈ s ∩ L, g p) * (∏ p ∈ s ∩ H, g p)
    rw [← prod_union hD, hSplit hs]
  calc
    divisorMass (L ∪ H) g z = ∑ s ∈ A, W (f s) := sum_congr rfl hWeight
    _ = ∑ x ∈ A.image f, W x := (sum_image hf).symm
    _ ≤ ∑ x ∈ L.powerset ×ˢ B, W x := by
      apply sum_le_sum_of_subset_of_nonneg hChoose
      intro x hx _
      obtain ⟨hxL, hxH⟩ := mem_product.mp hx
      exact mul_nonneg
        (prod_nonneg fun p hp => hG p (mem_union_left H (mem_powerset.mp hxL hp)))
        (prod_nonneg fun p hp => hG p (mem_union_right L (mem_powerset.mp (mem_filter.mp hxH).1 hp)))
    _ = (∏ p ∈ L, (1 + g p)) * divisorMass H g z := by
      rw [prod_one_add, sum_product]
      simp only [W, divisorMass, ← mul_sum, ← sum_mul, B]

private theorem divisor_mass_pos (P : Finset ℕ) (g : ℕ → ℝ) {z : ℕ}
    (hz : 1 < z) (hg : ∀ p ∈ P, 0 ≤ g p) : 0 < divisorMass P g z := by
  unfold divisorMass
  have he : ∅ ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) < z) := by simp [hz]
  have h := single_le_sum
    (f := fun s : Finset ℕ => ∏ p ∈ s, g p)
    (fun s hs => prod_nonneg (fun p hp => hg p (mem_powerset.mp (mem_filter.mp hs).1 hp))) he
  simp only [prod_empty] at h
  exact zero_lt_one.trans_le h

theorem reciprocal_high_le (L H : Finset ℕ) (g : ℕ → ℝ) {z : ℕ} (hz : 1 < z)
    (hLH : Disjoint L H) (hPos : ∀ p ∈ L ∪ H, 1 ≤ p) (hG : ∀ p ∈ L ∪ H, 0 ≤ g p) :
    1 / divisorMass H g z ≤ (∏ p ∈ L, (1 + g p)) / divisorMass (L ∪ H) g z := by
  have hH := divisor_mass_pos H g hz (fun _ hp => hG _ (mem_union_right L hp))
  have hAll := divisor_mass_pos (L ∪ H) g hz hG
  apply (le_div_iff₀ hAll).mpr
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ hH).mpr (divisor_mass_split L H g z hLH hPos hG)

theorem delete_base_root_card {α : Type*} [DecidableEq α]
    (S : Finset α) {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    (S.erase a).card = (S.erase b).card := by
  rw [card_erase_of_mem ha, card_erase_of_mem hb]

#print axioms divisor_mass_split
#print axioms reciprocal_high_le
#print axioms delete_base_root_card

end
end Chen39SelbergPresieve
