import Chen39RightInventoryGrowth

/-! Distinct genuine targets in a prescribed residue class, witnessed by a
specified subset of genuine right endpoints. -/
namespace Chen39HardInventoryGrowth

open Finset ChenSquareSample Chen39NextPositive ChenCommonRoughLeft
open Chen39MovingRightRows Chen39RightInventoryGrowth Chen39UniformShiftOverlap Sol39ChenObstruction
open scoped Classical
noncomputable section

def witnessed (X d t : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (RightWindowHits X).filter fun n => n%d=t ∧
    ∃ q∈F, q≤n ∧ IsChen (n-q) ∧ IsChen q ∧ IsChen (q+6)

theorem progression_of_supply {d a b N₀ : ℕ} {α c : ℝ} (hα : 0<α) (hc : 0<c)
    (supply : ∀ N≥N₀, c*(N:ℝ)/scaleLog N^2 ≤
      (((rightRoughChens N α).filter (fun p => p%d=a)).card:ℝ)) :
    ∃ K : ℝ, 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
      ∀ F⊆(inventory X).filter (fun q => q%d=b),
      (c/3)*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2) ≤
        ((witnessed X d ((a+b)%d) F).card:ℝ) := by
  obtain ⟨K,hK,T,hKern⟩ := pooled_rows (c:=c/3) hα (by positivity)
  refine ⟨K,hK,max T (2*N₀+10),?_⟩
  intro X hX F hF
  let P := fun q => (rightRoughChens (leftScale X q) α).filter (fun p => p%d=a)
  apply hKern X ((le_max_left ..).trans hX) F P
  intro q hq
  obtain ⟨hInv,hb⟩ := mem_filter.mp (hF hq)
  obtain ⟨hrange,htrue⟩ := mem_filter.mp hInv
  obtain ⟨hq6,hqChen,hqShift⟩ := htrue
  have hqX := Nat.le_of_lt_succ (mem_range.mp hrange)
  let N := leftScale X q
  have hT : 2*N₀+10≤X := (le_max_right ..).trans hX
  have hs : N₀≤N ∧ N≤X ∧ X≤3*N := by dsimp only [N,leftScale]; omega
  refine ⟨hqX,hq6,filter_subset ..,?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hr,ha⟩ := mem_filter.mp hp
    obtain ⟨hwin,hChen,h6,_⟩ := mem_rightRoughChens.mp hr
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hwin
    dsimp only [leftScale] at hlo hhi
    have hgood : p+q∈RightWindowHits X := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,p,mem_range.mpr (by omega),hChen,?_⟩
      simpa only [Nat.add_sub_cancel_left] using And.intro hqChen hqShift
    have hmod : (p+q)%d=(a+b)%d := by rw [Nat.add_mod,ha,hb]
    exact mem_filter.mpr ⟨hgood,hmod,q,hq,by omega,by simpa only [Nat.add_sub_cancel] using hChen,hqChen,hqShift⟩
  · have he : (translates P q).card=(P q).card :=
      card_image_of_injOn (fun _ _ _ _ he => Nat.add_right_cancel he)
    have hlog : scaleLog N ≤ scaleLog X := by
      unfold scaleLog
      apply add_le_add le_rfl
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show 3*N+1≤3*X+1 by omega)
    have hx : (X:ℝ)≤3*N := by exact_mod_cast hs.2.2
    have hnum : (c/3)*(X:ℝ)≤c*N := by nlinarith only [mul_le_mul_of_nonneg_left hx hc.le]
    rw [he]
    exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos N))
      (pow_le_pow_left₀ (scale_log_pos N).le hlog 2)).trans
      ((div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (supply N hs.1))

def firstEndpoints (F : Finset ℕ) : Finset ℕ := F.image (fun j => 30*j+17)

theorem firstEndpoints_card (F : Finset ℕ) : (firstEndpoints F).card=F.card :=
  card_image_of_injOn (fun _ _ _ _ he => by omega)

theorem firstEndpoint_true {j : ℕ} (hj : FirstTriple j) :
    30*j+17∈ChenFiniteShiftCounting.validRightEndpoints := by
  obtain ⟨h17,h23,h5,h19⟩ := hj
  have hlen := (Nat.perm_primeFactorsList_mul (by decide : (5:ℕ)≠0) h5.ne_zero).length_eq
  have hP2 : P2 (5*(6*j+5)) := by
    simpa [P2,Nat.primeFactorsList_prime (by decide : Nat.Prime 5),Nat.primeFactorsList_prime h5]
      using le_of_eq hlen
  refine ⟨by omega,⟨h17,?_⟩,⟨?_,?_⟩⟩
  · exact h19
  · exact h23
  · rw [show 30*j+17+6+2=5*(6*j+5) by omega]
    exact hP2

theorem firstEndpoints_mem {X : ℕ} {F : Finset ℕ}
    (h : ∀ j∈F,30*j+17≤X ∧ FirstTriple j) :
    firstEndpoints F ⊆ (inventory X).filter (fun q => q%30=17) := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨hX,hj'⟩ := h j hj
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),firstEndpoint_true hj'⟩,by omega⟩

theorem first_patterns_of_supply {α c : ℝ} {N₀ : ℕ} (hα : 0<α) (hc : 0<c)
    (supply : ∀ N≥N₀, c*(N:ℝ)/scaleLog N^2 ≤
      (((rightRoughChens N α).filter (fun p => p%30=29)).card:ℝ)) :
    ∃ K : ℝ, 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ F : Finset ℕ,
      (∀ j∈F,30*j+17≤X ∧ FirstTriple j) →
      (c/3)*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2) ≤
        ((witnessed X 30 16 (firstEndpoints F)).card:ℝ) := by
  obtain ⟨K,hK,X₀,h⟩ := progression_of_supply (b:=17) hα hc supply
  refine ⟨K,hK,X₀,?_⟩
  intro X hX F hF
  simpa only [firstEndpoints_card] using h X hX (firstEndpoints F) (firstEndpoints_mem hF)

#print axioms progression_of_supply
#print axioms firstEndpoint_true
#print axioms first_patterns_of_supply

/-- An actual family of A triples gives distinct targets in the hard row 16.
All constants, including the threshold, are independent of the family. -/
theorem first_patterns_hard_targets :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ F : Finset ℕ,
      (∀ j∈F,30*j+17≤X ∧ FirstTriple j) →
      c*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2) ≤
        ((witnessed X 30 16 (firstEndpoints F)).card:ℝ) := by
  obtain ⟨α,c,hα,hc,N₀,h⟩ := Chen39LocalResidueHits.right_rough_chens_log_two_mod30_29
  obtain ⟨K,hK,X₀,h'⟩ := first_patterns_of_supply hα hc h
  exact ⟨c/3,K,by positivity,hK,X₀,h'⟩

theorem first_patterns_four_targets :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ F : Finset ℕ,
      (∀ j∈F,30*j+17≤X ∧ FirstTriple j) →
      c*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2) ≤
        ((witnessed X 30 4 (firstEndpoints F)).card:ℝ) := by
  obtain ⟨α,c,hα,hc,N₀,h⟩ := Chen39LocalResidueHits.fixed_class (d:=30) (a:=17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨K,hK,X₀,h'⟩ := progression_of_supply (b:=17) hα hc h
  refine ⟨c/3,K,by positivity,hK,X₀,?_⟩
  intro X hX F hF
  simpa only [firstEndpoints_card] using h' X hX (firstEndpoints F) (firstEndpoints_mem hF)

#print axioms first_patterns_hard_targets
#print axioms first_patterns_four_targets

end
end Chen39HardInventoryGrowth
