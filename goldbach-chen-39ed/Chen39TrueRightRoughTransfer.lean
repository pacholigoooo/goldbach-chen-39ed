import Chen39CofactorChenTransfer
import Chen39OneDimensionalTransfer

/-! A lower count on an actual right set against just the two rough
left forms suffices. The positive mass may fail on a power exceptional set. -/

namespace Chen39TrueRightRoughTransfer

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open Chen39CofactorChenCore Chen39CofactorChenTransfer
open scoped Classical Topology
noncomputable section

def trueRights (X Z : ℕ) := (Ioc (scale X) (2 * scale X)).filter fun q =>
  Chen39OneDimensionalTransfer.IsTrueRight q ∧ RightClean Z q

def enoughRough (X : ℕ) (η a : ℝ) := (ChenPowerRows.window X).filter fun T =>
  let Z := powerFloor X η
  a * (X : ℝ) * density (rightRoots T) Z ≤ ((roughFiber X T Z (trueRights X Z)).card : ℝ)

def RoughTrueSupply (η : ℝ) : Prop :=
  ∃ a σ C : ℝ, 0 < a ∧ 0 < σ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (((ChenPowerRows.window X) \ enoughRough X η a).card : ℝ) ≤ C * (X : ℝ) ^ (1-σ)

private theorem density_pos (T w : ℕ) : 0 < density (rightRoots T) w := by
  apply prod_pos
  intro p hp
  linarith only [(rightRoots_local T p (Nat.prime_of_mem_primesLE hp)).2]

theorem frozen_of_rough_true_supply {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (h : RoughTrueSupply η) : FrozenRightBound := by
  obtain ⟨a,σ,C,ha,hσ,hC,hBad⟩ := h
  let G := fun X => enoughRough X η a
  have hInputs : RelativeRoughSupply η G trueRights := by
    exact ⟨a,ha,Eventually.of_forall fun _ _ hT => (mem_filter.mp hT).2⟩
  have hTargets : ∀ X T, T ∈ G X → T ≤ 2*X :=
    fun _ _ hT => (mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
  have hR : ∀ X Z w q, w ≤ Z → q ∈ trueRights X Z → RightClean w q := by
    intro X Z w q hw hq p hp h7
    exact (mem_filter.mp hq).2.2 p (Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans hw,Nat.prime_of_mem_primesLE hp⟩) h7
  obtain ⟨Q,c,ρ,_,hc,hρ,hρ₁,hLift⟩ := chen_fibers_of_relative_supply hη hη₁ hTargets
    (fun _ _ => filter_subset ..) hR hInputs
  let δ := min ρ σ
  have hd : 0 < δ := lt_min hρ hσ
  have hd₁ : δ < 1 := (min_le_left ..).trans_lt hρ₁
  refine ⟨δ,C+1,hd,hd₁,by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hLift,hBad,eventually_ge_atTop (1:ℕ)] with X hLift hBad hX
  let Z := powerFloor X η
  let w := smallCut (3*scale X) Q
  obtain ⟨_,_,E,hE,hCount⟩ := hLift
  let Bad := (Icc (X+X/2+1) (2*X)).filter fun T => T%6=4 ∧ ¬HasRepresentation T
  have hSub : Bad ⊆ (ChenPowerRows.window X \ G X) ∪ E := by
    intro T hT
    obtain ⟨hi,h6,hNo⟩ := mem_filter.mp hT
    have hWin : T ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hi,h6⟩
    by_cases hG : T ∈ G X
    · apply mem_union_right
      by_contra he
      have hPos : 0 < c*(X:ℝ)*density (rightRoots T) w :=
        mul_pos (mul_pos hc (Nat.cast_pos.mpr (by omega))) (density_pos ..)
      have hCard : (0:ℝ) < (chenFiber X T w (trueRights X Z)).card := hPos.trans_le (hCount T hG he)
      obtain ⟨q,hq⟩ := card_pos.mp (Nat.cast_pos.mp hCard)
      obtain ⟨hqR,hqT,_,hp,_,_⟩ := mem_filter.mp hq
      apply hNo
      refine ⟨T-q,mem_range.mpr (by omega),hp,?_⟩
      rw [Nat.sub_sub_self hqT]
      exact (mem_filter.mp hqR).2.1
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hWin,hG⟩)
  have hFin : (Bad.card:ℝ) ≤ ((ChenPowerRows.window X \ G X).card:ℝ) + (E.card:ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_union_le ..)
  have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hl := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right ρ σ) 1)
  have hr := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ρ σ) 1)
  exact hFin.trans ((add_le_add (hBad.trans (mul_le_mul_of_nonneg_left hl hC.le))
    (hE.trans hr)).trans_eq (by dsimp only [δ]; ring))

#print axioms frozen_of_rough_true_supply

end
end Chen39TrueRightRoughTransfer
