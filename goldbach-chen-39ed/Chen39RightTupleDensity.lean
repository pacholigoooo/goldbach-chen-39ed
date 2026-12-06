import Chen39TrueRightRoughTransfer
import Chen39CofactorBrunWeights

/-! The correct local law for a true right array before sieving the two
reflected left forms. A left root coinciding with a forbidden right root
costs no second factor. -/

namespace Chen39RightTupleDensity

open Finset ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment
open scoped Classical
noncomputable section

def anchor (p : ℕ) : Finset (ZMod p) :=
  if 7 < p then {0,-2,-6,-8} else ∅

def extra (T p : ℕ) := rightRoots T p \ anchor p

def conditionalMass (T p : ℕ) : ℝ := ((extra T p).card:ℝ) / ((p:ℝ) - (anchor p).card)

theorem anchor_card {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : (anchor p).card = 4 := by
  have hp₈ : 8 < p := by
    by_contra! h
    have he : p = 8 := by omega
    exact (by decide : ¬Nat.Prime 8) (he ▸ hp)
  let K : Finset ℕ := {0,2,6,8}
  have hK {i : ℕ} (hi : i ∈ K) : i < p := by
    simp only [K,mem_insert,mem_singleton] at hi
    omega
  let f := fun i : ℕ => -(i:ZMod p)
  have hI : Set.InjOn f K := by
    intro i hi j hj he
    have he' : (i:ZMod p) = (j:ZMod p) := neg_inj.mp he
    have hVal := congrArg ZMod.val he'
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (hK hi),Nat.mod_eq_of_lt (hK hj)] using hVal
  have hImage : K.image f = anchor p := by
    simp [K,f,anchor,h7]
  rw [← hImage,card_image_of_injOn hI]
  decide

theorem anchor_sub (T p : ℕ) : anchor p ⊆ rightRoots T p := by
  by_cases h : 7 < p
  · intro v hv
    simp only [anchor,h,ite_true,mem_insert,mem_singleton] at hv
    simp only [rightRoots,h,ite_true,ChenSixRoughWindow.rawRoots,mem_insert,mem_singleton]
    tauto
  · simp [anchor,rightRoots,h]

theorem counts (T p : ℕ) :
    (rightRoots T p).card = (extra T p).card + (anchor p).card ∧
    (anchor p).card ≤ 4 ∧ (extra T p).card ≤ 2 := by
  refine ⟨(card_sdiff_add_card_eq_card (anchor_sub T p)).symm,?_⟩
  by_cases h : 7 < p
  · have hsub : extra T p ⊆ {(T:ZMod p), (T:ZMod p)+2} := by
      intro v hv
      simp only [extra,rightRoots,anchor,h,ite_true,ChenSixRoughWindow.rawRoots,
        mem_sdiff,mem_insert,mem_singleton] at hv ⊢
      tauto
    have ha₁ := card_insert_le (0:ZMod p) ({-2,-6,-8}:Finset (ZMod p))
    have ha₂ := card_insert_le (-2:ZMod p) ({-6,-8}:Finset (ZMod p))
    have ha₃ := card_insert_le (-6:ZMod p) ({-8}:Finset (ZMod p))
    have he := (card_le_card hsub).trans (card_insert_le ..)
    simp only [card_singleton] at ha₃ he
    simp only [anchor,h,ite_true]
    omega
  · simp [anchor,extra,rightRoots,h]

theorem conditional_bounds {T p : ℕ} (hp : p.Prime) :
    0 ≤ conditionalMass T p ∧ conditionalMass T p ≤ 4 / 5 ∧ conditionalMass T p ≤ 4 / (p:ℝ) := by
  by_cases h : 7 < p
  · obtain ⟨_,ha,he⟩ := counts T p
    have h₁ : ((anchor p).card:ℝ) ≤ 4 := by exact_mod_cast ha
    have h₂ : ((extra T p).card:ℝ) ≤ 2 := by exact_mod_cast he
    have h₈ : (8:ℝ) ≤ p := by exact_mod_cast (show 8 ≤ p by omega)
    have hd : 0 < (p:ℝ) - (anchor p).card := by linarith only [h₁,h₈]
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    unfold conditionalMass
    refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).mpr ?_, (div_le_div_iff₀ hd hp').mpr ?_⟩
    · linarith only [h₁,h₂,h₈]
    · calc
        _ ≤ 2 * (p:ℝ) := mul_le_mul_of_nonneg_right h₂ hp'.le
        _ ≤ _ := by linarith only [h₁,h₈]
  · simp [conditionalMass,extra,anchor,rightRoots,h]
    constructor <;> positivity

theorem factor (T p : ℕ) (hp : p.Prime) :
    (1-localMass anchor p) * (1-conditionalMass T p) = 1-localMass (rightRoots T) p := by
  by_cases h : 7 < p
  · obtain ⟨hc,ha,_⟩ := counts T p
    have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h₁ : ((anchor p).card:ℝ) ≤ 4 := by exact_mod_cast ha
    have h₂ : (7:ℝ) < p := by exact_mod_cast h
    have hd : (p:ℝ) - (anchor p).card ≠ 0 := by linarith only [h₁,h₂]
    rw [localMass,localMass,conditionalMass,hc,Nat.cast_add]
    field_simp [hp',hd]
    ring
  · simp [conditionalMass,extra,anchor,rightRoots,h,localMass]

theorem euler (T Z : ℕ) :
    density anchor Z * (∏ p ∈ Z.primesLE, (1-conditionalMass T p)) = density (rightRoots T) Z := by
  unfold density
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => factor T p (Nat.prime_of_mem_primesLE hp))

#print axioms counts
#print axioms anchor_card
#print axioms conditional_bounds
#print axioms euler

end
end Chen39RightTupleDensity
