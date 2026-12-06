import Chen39RightTupleSieve
import Chen39FourRowCover

/-! Reduction of 39ed to a single-variable distribution estimate for
actual Chen pairs of gap six in four chosen progressions. -/

namespace Chen39TrueRightProgressions

open Filter Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39WideWheel Chen39CofactorChenCore
open Chen39TrueRightRoughTransfer Chen39RightTupleDensity Chen39RightTupleSieve Chen39FourRowCover
open scoped Classical Topology
noncomputable section

open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff from QuantRowsToJoint39FourMoment

def inventory (X Z r : ℕ) := (trueRights X Z).filter fun q =>
  q ∈ Ioc (5*X/6) (7*X/8) ∧ q%1050=r

def lowerDensity (Z : ℕ) := ∏ p ∈ Z.primesLE, if 7<p then 1-6/(p:ℝ) else 1

private theorem lower_density_le (T Z : ℕ) : lowerDensity Z ≤ density (rightRoots T) Z := by
  apply prod_le_prod₀
  · intro p _
    split_ifs with h
    · have hp : (7:ℝ) < p := by exact_mod_cast h
      apply sub_nonneg.mpr
      exact (div_le_one (by linarith only [hp])).mpr (by linarith only [hp])
    · exact zero_le_one
  · intro p hp
    by_cases h : 7<p
    · simp only [h,ite_true]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (rightRoots_local T p (Nat.prime_of_mem_primesLE hp)).1) (Nat.cast_nonneg p)) 1
    · simp [rightRoots,localMass,h]

private theorem avoid_anchor {Z p q : ℕ} (hp : p ∈ Z.primesLE) (h7 : 7<p)
    (h : QuantRowsToJoint39Auxiliary.RightClean Z q) : (q:ZMod p) ∉ anchor p := by
  obtain ⟨h₀,h₂,h₆,h₈⟩ := h p hp h7
  have hit (j : ℕ) (hf : (q:ZMod p) = -(j:ZMod p)) : p ∣ q+j := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_add,hf,neg_add_cancel]
  simp only [anchor,h7,ite_true,mem_insert,mem_singleton,not_or]
  exact ⟨fun z => h₀ ((ZMod.natCast_eq_zero_iff q p).mp z),
    fun z => h₂ (hit 2 z),fun z => h₆ (hit 6 z),fun z => h₈ (hit 8 z)⟩

theorem survivors_are_rough {X T Z r : ℕ} (hX : 120 ≤ X) (hT : T ∈ ChenPowerRows.window X)
    (hr : compatibleRow T r) :
    survivors (inventory X Z r) T Z ⊆ roughFiber X T Z (trueRights X Z) := by
  intro q hq
  obtain ⟨hqA,hSurv⟩ := mem_filter.mp hq
  obtain ⟨hqTrue,hqI,hMod⟩ := mem_filter.mp hqA
  obtain ⟨hqt0,hqt1⟩ := mem_Ioc.mp hqI
  obtain ⟨ht0,ht1⟩ := mem_Icc.mp (mem_filter.mp hT).1
  have hqT : q ≤ T := by omega
  have hpI : T-q ∈ Ioc (scale X) (2*scale X) := mem_Ioc.mpr ⟨by unfold scale; omega,by unfold scale; omega⟩
  have hsmall := (row_data hr hqT hMod).2.2.2.2
  have hlarge (p : ℕ) (hp : p ∈ Z.primesLE) (h7 : 7<p) : ¬p∣T-q ∧ ¬p∣T-q+2 := by
    have ha := avoid_anchor hp h7 (mem_filter.mp hqTrue).2.2
    have hn : (q:ZMod p) ∉ ChenSixRoughWindow.rawRoots T p := by
      intro hh
      apply hSurv p (mem_filter.mpr ⟨hp,h7⟩)
      exact mem_sdiff.mpr ⟨by simpa only [rightRoots,h7,ite_true] using hh,ha⟩
    exact ((QuantRowsToJoint39FourMoment.avoid_raw_roots_iff hqT).mp hn).2.2.2.2
  refine mem_filter.mpr ⟨hqTrue,hqT,hpI,?_,?_⟩
  · intro p hp
    by_cases h7 : 7<p
    · exact (hlarge p hp h7).1
    · exact hsmall.1 p (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primesLE hp⟩)
  · intro p hp
    by_cases h7 : 7<p
    · exact (hlarge p hp h7).2
    · exact hsmall.2 p (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primesLE hp⟩)

def RightProgressionSupply (η : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ X : ℕ in atTop,
    let Z := powerFloor X η
    let W := Z^(8*(256+2))
    ∃ S : Finset ℕ, Covers S ∧ S.card ≤ 4 ∧ ∀ r ∈ S,
      let A := inventory X Z r
      k*(X:ℝ)*density anchor Z ≤ (A.card:ℝ) ∧
      ∃ e : ℕ → ℝ, (∀ d, 0 ≤ e d) ∧ ProgressionErrors A Z W e ∧
        (1+2*(FareyBrun.blockCount Z:ℝ))*remainder W e ≤ k/4*(X:ℝ)*lowerDensity Z

set_option exponentiation.threshold 2100 in
theorem frozen_of_right_progressions {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : RightProgressionSupply η) : Sol39Chen.FrozenRightBound := by
  apply frozen_of_rough_true_supply hη hη1
  obtain ⟨k,hk,hLaw⟩ := h
  refine ⟨k/4,1/2,1,by positivity,by norm_num,by norm_num,?_⟩
  have hCut := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [hLaw,hCut,eventually_ge_atTop (120:ℕ)] with X hLaw hCut hX
  let Z := powerFloor X η
  have hz : 2 ≤ Z := Nat.le_floor hCut
  obtain ⟨S,hCover,_,hRows⟩ := hLaw
  have hGood : ChenPowerRows.window X ⊆ enoughRough X η (k/4) := by
    intro T hT
    obtain ⟨r,hr,hCompatible⟩ := hCover T (mem_filter.mp hT).2
    obtain ⟨hMass,e,he,hAP,hCost⟩ := hRows r hr
    let A := inventory X Z r
    let V := ∏ p ∈ Z.primesLE, (1-conditionalMass T p)
    have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr
      ((conditional_bounds (T:=T) (Nat.prime_of_mem_primesLE hp)).2.1.trans (by norm_num)))
    have hM : k*(X:ℝ)*density (rightRoots T) Z ≤ (A.card:ℝ)*V := by
      rw [← euler T Z,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMass hV
    have hE := hCost.trans (mul_le_mul_of_nonneg_left (lower_density_le T Z) (by positivity))
    have hS := (filtered_count A T Z hz e he hAP).trans
      (Nat.cast_le.mpr (card_le_card (survivors_are_rough hX hT hCompatible)))
    change (A.card:ℝ)*V/2 - _ ≤ _ at hS
    apply mem_filter.mpr ⟨hT,?_⟩
    change k/4*(X:ℝ)*density (rightRoots T) Z ≤ _
    linarith only [hM,hE,hS]
  rw [sdiff_eq_empty_iff_subset.mpr hGood,card_empty,Nat.cast_zero]
  positivity

#print axioms survivors_are_rough
#print axioms frozen_of_right_progressions

end
end Chen39TrueRightProgressions
