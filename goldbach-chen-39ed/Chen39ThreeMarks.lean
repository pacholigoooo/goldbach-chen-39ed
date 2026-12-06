import Chen39SquareRootBand
import Chen39ShortFactorPatterns

namespace Chen39ThreeMarks

open Finset Filter
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Assembly ChenSixUpper39
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorPrimeBands
open Chen39SquareRootBand
open scoped Classical Topology
noncomputable section

open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

def marked (S P : Finset ℕ) (j : ℕ) : Finset ℕ := S.filter (fun q => ∃ r ∈ P, r ∣ q+j)

set_option maxHeartbeats 800000 in
theorem marked_upper {T B w j : ℕ} (hj : j ≤ 7) {S P : Finset ℕ}
    (hS : S ⊆ sifted (rightRoots T) w 0 B)
    (hP : ∀ r ∈ P, r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B) :
    ((marked S P j).card:ℝ) ≤
      8*(B:ℝ)*density (rightRoots T) w*(∑ r ∈ P,1/(r:ℝ)) +
        (P.card:ℝ)*(((w^(8*(256+2)):ℕ):ℝ)^2) := by
  let V := density (rightRoots T) w
  let G := (((w^(8*(256+2)):ℕ):ℝ)^2)
  let A := fun r : ℕ => S.filter (fun q => r ∣ q+j)
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun r hr => (rightRoots_local T r hr).2)
  have hEach (r : ℕ) (hr : r ∈ P) : ((A r).card:ℝ) ≤ 8*(B:ℝ)*V*(1/(r:ℝ))+G := by
    obtain ⟨hp,hw,h7,hB⟩ := hP r hr
    have hC := hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hw) (hp.dvd_primorial_iff.mp h))
    have hSub : A r ⊆ (sifted (rightRoots T) w 0 B).filter (fun q => q ≡ r-j [MOD r]) := by
      intro q hq
      obtain ⟨hBase,hD⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hS hBase,?_⟩
      apply Nat.ModEq.add_right_cancel' j
      rw [Nat.sub_add_cancel (by omega : j ≤ r)]
      exact (Nat.modEq_zero_iff_dvd.mpr hD).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)).symm
    have hDiv : (↑(B/r):ℝ)+1 ≤ 2*((B:ℝ)/(r:ℝ)) := by
      have h := Nat.cast_div_le (α:=ℝ) (m:=B) (n:=r)
      have h₁ : (1:ℝ) ≤ (B:ℝ)/(r:ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hp.pos)).mpr (Nat.cast_le.mpr hB)
      linarith only [h,h₁]
    calc
      _ ≤ _ := Nat.cast_le.mpr (card_le_card hSub)
      _ ≤ _ := sifted_progression_coprime_six (rightRoots T) w B (r-j) r hC (rightRoots_local T)
      _ ≤ (4*(2*((B:ℝ)/(r:ℝ))))*V+G :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiv (by norm_num)) hV) (le_refl _)
      _ = _ := by ring
  have heq : marked S P j = P.biUnion A := by
    ext q
    simp only [marked,A,mem_filter,mem_biUnion]
    tauto
  calc
    _ ≤ ∑ r ∈ P,((A r).card:ℝ) := by rw [heq]; exact_mod_cast card_biUnion_le (s:=P) (t:=A)
    _ ≤ _ := sum_le_sum hEach
    _ = _ := by simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,V,G]

def allMarked (S P : Finset ℕ) : Finset ℕ := marked S P 0 ∪ marked S P 2 ∪ marked S P 6

theorem eventually_delete_three {c : ℝ} (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/24 ∧ ∀ᶠ X : ℕ in atTop, ∀ T Z w : ℕ, w ≤ Z →
      w ≤ powerFloor X (1/33024) → ∀ S : Finset ℕ, S ⊆ fullSquarefreeChen X T Z w →
        c*(X:ℝ)*density (rightRoots T) w ≤ (S.card:ℝ) →
        let P := factorBand X (1/2-e) (1/2+e)
        let G := S \ allMarked S P
        (S.card:ℝ)/2 ≤ (G.card:ℝ) ∧
          (c/2)*(X:ℝ)*density (rightRoots T) w ≤ (G.card:ℝ) := by
  obtain ⟨e,he,he',hBudget⟩ := eventually_budget (show 0 < c/3 by positivity)
  refine ⟨e,he,he',?_⟩
  filter_upwards [hBudget] with X hBudget T Z w hw hwCap S hS hMass P G
  obtain ⟨hPrime,hCost⟩ := hBudget T w hwCap
  have hSupport := hS.trans (full_squarefree_subset_sifted hw (show 2*scale X ≤ 3*scale X by omega))
  have hOne (j : ℕ) (hj : j ≤ 7) := (marked_upper hj hSupport hPrime).trans hCost
  have hCard : ((allMarked S P).card:ℝ) ≤ ((marked S P 0).card:ℝ)+((marked S P 2).card:ℝ)+((marked S P 6).card:ℝ) := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hSub : allMarked S P ⊆ S := union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..)
  have hPart : (G.card:ℝ)+((allMarked S P).card:ℝ) = (S.card:ℝ) := by exact_mod_cast card_sdiff_add_card_eq_card hSub
  have h₀ := hOne 0 (by decide)
  have h₂ := hOne 2 (by decide)
  have h₆ := hOne 6 (by decide)
  constructor <;> linarith only [h₀,h₂,h₆,hPart,hCard,hMass]

#print axioms marked_upper
#print axioms eventually_delete_three

end
end Chen39ThreeMarks
