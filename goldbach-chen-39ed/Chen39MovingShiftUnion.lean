import Chen39MovingRightRows
import ChenFiniteShiftAmplification
import Mathlib.Algebra.Order.Chebyshev

/-! Second moments for a family of genuine right endpoints that may change
with the scale. Each translate uses its own original left Chen sample. -/
namespace Chen39MovingShiftUnion

open Finset Filter ChenSquareSample Chen39NextPositive ChenCommonRoughLeft
open Chen39MovingRightRows ChenFiniteShiftCounting Sol39ChenObstruction
open scoped Classical Topology
noncomputable section

def targets (X k q : ℕ) : Finset ℕ :=
  (rightBlockSupport (leftScale X q) k).image (fun p => p+q)

theorem genuine_moving_family :
    ∃ k : ℕ, 0<ChenSquareSample.ChenMinor.rankAlpha k ∧ ∃ c : ℝ, 0<c ∧
      ∃ X₀ : ℕ, ∀ X≥X₀, ∀ q≤X, q∈validRightEndpoints →
        let N := leftScale X q
        rightBlockSupport N k ⊆ rightRoughChens N (ChenSquareSample.ChenMinor.rankAlpha k) ∧
        targets X k q ⊆ RightWindowHits X ∧ c*(X:ℝ)/scaleLog X^2 ≤ ((targets X k q).card:ℝ) := by
  obtain ⟨k,hα,c,hc,N₀,h⟩ := right_genuine_block_log_two
  refine ⟨k,hα,c/3,by positivity,2*N₀+10,?_⟩
  intro X hX q hqX hq N
  have hn : N₀≤N ∧ N≤X ∧ X≤3*N := by dsimp only [N,leftScale]; omega
  obtain ⟨hrough,hmass⟩ := h N hn.1
  obtain ⟨hq6,hqC,hqr⟩ := hq
  refine ⟨hrough,?_,?_⟩
  · intro n hmem
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hmem
    obtain ⟨hwin,hC,h6,_⟩ := mem_rightRoughChens.mp (hrough hp)
    have hi := mem_Icc.mp hwin
    dsimp only [N,leftScale] at hi
    change p+q∈RightWindowHits X
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,p,mem_range.mpr (by omega),hC,?_⟩
    simpa only [Nat.add_sub_cancel_left] using And.intro hqC hqr
  · have hl : scaleLog N ≤ scaleLog X := by
      unfold scaleLog
      apply add_le_add le_rfl
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show 3*N+1≤3*X+1 by omega)
    have hXr : (X:ℝ)≤3*N := by exact_mod_cast hn.2.2
    have hnum : (c/3)*(X:ℝ)≤c*N := by nlinarith only [mul_le_mul_of_nonneg_left hXr hc.le]
    have he : (targets X k q).card = (rightBlockSupport N k).card :=
      Finset.card_image_of_injOn (fun _ _ _ _ he => Nat.add_right_cancel he)
    rw [he]
    exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos N))
      (pow_le_pow_left₀ (scale_log_pos N).le hl 2)).trans
      ((div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans hmass)

private def mark (S : Finset ℕ) (n : ℕ) : ℝ := if n∈S then 1 else 0

private theorem sum_mark {U S : Finset ℕ} (hs : S⊆U) : (∑ n∈U,mark S n)=(S.card:ℝ) := by
  have hfilter : U.filter (·∈S) = S := by ext n; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hs h,h⟩⟩
  simp only [mark,←Finset.sum_filter,hfilter,Finset.sum_const,nsmul_eq_mul,mul_one]

private theorem sum_mark_two {U S T : Finset ℕ} (hs : S⊆U) :
    (∑ n∈U,mark S n*mark T n)=((S∩T).card:ℝ) := by
  rw [←sum_mark (inter_subset_left.trans hs)]
  apply sum_congr rfl
  intro n _
  by_cases h : n∈S <;> by_cases g : n∈T <;> simp [mark,h,g]

/-- A diagonal-plus-off-diagonal bound for distinct actual targets.
Only the off-diagonal intersections are charged the upper bound B. -/
theorem finite_family_bound (F : Finset ℕ) (S : ℕ → Finset ℕ) {A B : ℝ}
    (ha : 0≤A) (hb : 0≤B) (hl : ∀ q∈F, A≤((S q).card:ℝ))
    (hu : ∀ q∈F, ∀ r∈F, q≠r → ((S q ∩ S r).card:ℝ)≤B) :
    (F.card:ℝ)*A^2 ≤ ((F.biUnion S).card:ℝ)*(A+(F.card:ℝ)*B) := by
  let U := F.biUnion S
  let m : ℝ := F.card
  let T : ℝ := ∑ q∈F, ((S q).card:ℝ)
  let V : ℕ → ℝ := fun n => ∑ q∈F,mark (S q) n
  have hsub (q : ℕ) (hq : q∈F) : S q⊆U := fun _ h => mem_biUnion.mpr ⟨q,hq,h⟩
  have hsum : (∑ n∈U,V n)=T := by
    dsimp only [V,T]
    rw [sum_comm]
    exact sum_congr rfl (fun q hq => sum_mark (hsub q hq))
  have hfull : (∑ n∈U,(V n)^2) = ∑ q∈F,∑ r∈F,((S q∩S r).card:ℝ) := by
    simp only [V,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_comm]
    exact sum_congr rfl (fun r _ => sum_mark_two (hsub q hq))
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hu' (q : ℕ) (hq : q∈F) : (∑ r∈F,((S q∩S r).card:ℝ)) ≤ ((S q).card:ℝ) + m*B := by
    rw [←sum_erase_add _ _ hq,inter_self]
    have h : (∑ r∈F.erase q,((S q∩S r).card:ℝ)) ≤ ∑ _∈F.erase q,B :=
      sum_le_sum (fun r hr => hu q hq r (mem_erase.mp hr).2 (mem_erase.mp hr).1.symm)
    have hcard : (((F.erase q).card):ℝ) ≤ m := Nat.cast_le.mpr (card_le_card (erase_subset ..))
    simp only [sum_const,nsmul_eq_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_right hcard hb]
  have hdiag : (∑ n∈U,(V n)^2) ≤ T+m^2*B := calc
    _ = _ := hfull
    _ ≤ ∑ q∈F, (((S q).card:ℝ) + m*B) := sum_le_sum hu'
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; dsimp only [T,m]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s:=U) (f:=V)
  rw [hsum] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _))
  have hT : m*A≤T := by
    have h := sum_le_sum hl
    simpa only [sum_const,nsmul_eq_mul,m,T] using h
  have hU : 0≤(U.card:ℝ) := Nat.cast_nonneg _
  by_cases hpos : 0 < m
  · apply le_of_mul_le_mul_left (a:=m) _ hpos
    change m*(m*A^2) ≤ m*((U.card:ℝ)*(A+m*B))
    by_cases hsmall : m*A ≤ (U.card:ℝ)
    · nlinarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hm ha),
        mul_nonneg hU (mul_nonneg (sq_nonneg m) hb)]
    · have hh : (T-m*A)*(T+m*A-(U.card:ℝ))≥0 :=
        mul_nonneg (sub_nonneg.mpr hT) (by linarith only [hT,lt_of_not_ge hsmall,mul_nonneg hm ha])
      nlinarith only [hbound,hh]
  · have he : m=0 := le_antisymm (le_of_not_gt hpos) hm
    change m*A^2 ≤ (U.card:ℝ)*(A+m*B)
    rw [he,zero_mul,zero_mul,add_zero]
    exact mul_nonneg hU ha

#print axioms genuine_moving_family
#print axioms finite_family_bound

end
end Chen39MovingShiftUnion
