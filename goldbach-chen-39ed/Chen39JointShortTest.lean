import Chen39ThreeMarks
import Chen39ShortRightTest
import GapSixNecessary

namespace Chen39JointShortTest

open Filter Finset ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment Chen39CofactorChenCore Chen39CofactorChenSquarefree
open Chen39CofactorP4Hybrid Chen39ThreeFactorSquarefree Chen39CofactorPrimeBandsUniform
open Chen39CofactorP3HighLarge Chen39CofactorP3HighSquarefree Chen39CofactorP3HighResult
open Chen39CofactorP3HighRough Chen39CofactorPrimeBands Chen39ShortFactorPatterns Chen39ThreeMarks
open scoped Classical Topology
noncomputable section

def jointFamily (X T Z w : ℕ) (d e : ℝ) : Finset ℕ :=
  let R := highLargeWitnesses X T Z w d
  R \ allMarked R (factorBand X (1/2-e) (1/2+e))

def passes (L q : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ≤ L → ¬ r ∣ q) ∧
  (∀ r s : ℕ, r.Prime → s.Prime → r ≤ L → s ≤ L → ¬ r*s ∣ q+2) ∧
  (∀ r : ℕ, r.Prime → r ≤ L → ¬ r ∣ q+6)

private theorem square_cut_lt {X e0 : ℕ} {e : ℝ} (hX : 1 ≤ X) (hLow : X ≤ 2*e0)
    (hGrow : 2 < (X:ℝ)^(2*e)) : (powerFloor X (1/2-e))^2 < e0 := by
  let L := powerFloor X (1/2-e)
  have hX₀ : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hSq : (L:ℝ)^2 ≤ (X:ℝ)^(1-2*e) := calc
    _ ≤ ((X:ℝ)^(1/2-e))^2 := pow_le_pow_left₀ (Nat.cast_nonneg L) (Nat.floor_le (by positivity)) 2
    _ = _ := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num; ring_nf
  have hLt : 2*(X:ℝ)^(1-2*e) < (X:ℝ) := calc
    _ < (X:ℝ)^(2*e)*(X:ℝ)^(1-2*e) := mul_lt_mul_of_pos_right hGrow (Real.rpow_pos_of_pos hX₀ _)
    _ = _ := by rw [←Real.rpow_add hX₀,show 2*e+(1-2*e)=1 by ring,Real.rpow_one]
  have hLower : (X:ℝ) ≤ 2*(e0:ℝ) := by exact_mod_cast hLow
  have h : (L:ℝ)^2 < (e0:ℝ) := by linarith only [hSq,hLt,hLower]
  exact_mod_cast h

private theorem short_of_unmarked {X m : ℕ} {e : ℝ} (hX : 1 ≤ X) (he : 0 ≤ e)
    (hAvoid : ¬ ∃ r ∈ factorBand X (1/2-e) (1/2+e), r ∣ m) :
    shortDivisors X (powerFloor X (1/2-e)) m := by
  intro r hr hD hrX
  by_contra hLow
  have hSq := Nat.le_sqrt'.mp hrX
  have hReal : (r:ℝ) ≤ Real.sqrt (X:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hSq)
  rw [Real.sqrt_eq_rpow] at hReal
  have hUpper : r ≤ powerFloor X (1/2+e) := Nat.le_floor (hReal.trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith)))
  exact hAvoid ⟨r,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hUpper,hr⟩,
    fun h => hLow (Nat.mem_primesLE.mp h).1⟩,hD⟩

theorem exactly_the_two_right_endpoints {X T Z w q : ℕ} {d e : ℝ}
    (hX : 480 ≤ X) (he : 0 ≤ e) (hGrow : 2 < (X:ℝ)^(2*e))
    (hq : q ∈ jointFamily X T Z w d e) :
    q ∈ fullSquarefreeChen X T Z w ∧
      ((IsChen q ∧ IsChen (q+6)) ↔ passes (powerFloor X (1/2-e)) q) := by
  obtain ⟨hR,hOut⟩ := mem_sdiff.mp hq
  have hBase := (high_witness_membership (mem_filter.mp hR).1).1
  obtain ⟨_,_,_,_,hTwo,u,hu,_,hU⟩ := membership hBase
  obtain ⟨huL,huH⟩ := mem_Ioc.mp hu
  have hOne : 1 ≤ X := by omega
  have hqX : q+6 ≤ X := by omega
  have hql : X ≤ 2*q := by omega
  let L := powerFloor X (1/2-e)
  have hSq : L^2 < q := square_cut_lt hOne hql hGrow
  have hL : L < q := (by nlinarith only [sq_nonneg (L:ℤ)] : L ≤ L^2).trans_lt hSq
  let R := highLargeWitnesses X T Z w d
  let P := factorBand X (1/2-e) (1/2+e)
  have hUn (j : ℕ) (hj : j=0 ∨ j=2 ∨ j=6) : ¬ ∃ r ∈ P, r ∣ q+j := by
    intro h
    have hMark : q ∈ marked R P j := mem_filter.mpr ⟨hR,h⟩
    apply hOut
    rcases hj with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ hMark)
    · exact mem_union_left _ (mem_union_right _ hMark)
    · exact mem_union_right _ hMark
  have s₀ : shortDivisors X L q := by simpa only [Nat.add_zero] using short_of_unmarked hOne he (hUn 0 (by simp))
  have s₂ := short_of_unmarked hOne he (hUn 2 (by simp))
  have s₆ := short_of_unmarked hOne he (hUn 6 (by simp))
  have t₀ := prime_iff_one_mark (by omega : 1 < q) (by omega : q ≤ X) hL s₀
  have t₂ := p2_iff_two_marks (by omega : 1 < q+2) (by omega : q+2 ≤ X) (by omega : L^2 < q+2) s₂
  have t₆ := prime_iff_one_mark (by omega : 1 < q+6) hqX (by omega : L < q+6) s₆
  have hEight : (q+6+2).primeFactorsList.length ≤ 2 := by simpa only [Nat.add_assoc] using hTwo.le
  exact ⟨hBase,fun h => ⟨t₀.mp h.1.1,t₂.mp h.1.2,t₆.mp h.2.1⟩,
    fun h => ⟨⟨t₀.mpr h.1,t₂.mpr h.2.1⟩,⟨t₆.mpr h.2.2,hEight⟩⟩⟩

theorem abundant_joint_tests :
    ∃ (K Q : ℕ) (c ρ d e : ℝ), 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ 0 < e ∧ e ≤ 1/24 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3*scale X) Q
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧ ∀ T ∈ hardTargets X, T ∉ E →
          let S := jointFamily X T Z w d e
          c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (S.card:ℝ) ∧
          ((highLargeWitnesses X T Z w d).card:ℝ)/2 ≤ (S.card:ℝ) ∧
          ∀ q ∈ S, q ≤ T ∧ IsChen (T-q) ∧
            ((IsChen q ∧ IsChen (q+6)) ↔ passes (powerFloor X (1/2-e)) q) := by
  obtain ⟨K,hK,hC⟩ := ((eventually_lowExponent_le (by norm_num : (0:ℝ)<1/33024)).and eventually_charged).exists
  have hK₁ := hK.trans (by norm_num : (1:ℝ)/33024 ≤ 1)
  obtain ⟨Q,c,ρ,_,hc,hρ,hρ₁,hCount⟩ := squarefree_chen_fibers_of_relative_supply
    (lowExponent_pos K) hK₁ rightHigh_subset (relative_rough_supply_of_uniform_charged_mass K hC)
  obtain ⟨d,hd,_,hThin⟩ := eventually_thin_large_factor hc
  obtain ⟨e,he,he',hDel⟩ := eventually_delete_three (half_pos hc)
  obtain ⟨v,hv,hD⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have hGrow := ((tendsto_rpow_atTop (show 0 < 2*e by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 2
  refine ⟨K,Q,(c/2/2)*v,ρ,d,e,by positivity,hρ,hρ₁,hd,he,he',?_⟩
  filter_upwards [hCount,hThin,hDel,hLog,hGrow,eventually_ge_atTop (480:ℕ)] with X hCount hThin hDel hLog hGrow hX Z w
  obtain ⟨_,hw,E,hE,hCount⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hT hTE S
  let H := highWitnesses X T Z w
  let R := highLargeWitnesses X T Z w d
  have hH : H ⊆ fullSquarefreeChen X T Z w := fun _ hq => (high_witness_membership hq).1
  have hR : R ⊆ H := filter_subset ..
  have h₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hwCap := hw.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h₁ hK))
  have hZX : Z ≤ X := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ hK₁)
  obtain ⟨hMass,_,_⟩ := hThin T Z w hw hwCap H hH (hCount T hT hTE).1
  obtain ⟨hHalf,hSurvive⟩ := hDel T Z w hw hwCap R (hR.trans hH) hMass
  refine ⟨?_,hHalf,?_⟩
  · calc
      _ = ((c/2/2)*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hD X T w (by omega) (hw.trans hZX) hLog) (by positivity)).trans hSurvive
  · intro q hq
    obtain ⟨hBase,hTest⟩ := exactly_the_two_right_endpoints hX he.le hGrow hq
    have h := membership hBase
    exact ⟨h.1,h.2.1,hTest⟩

/-- A passing candidate gives the representation in the project's frozen definition. -/
theorem representation_of_pass {X T Z w q : ℕ} {d e : ℝ}
    (hX : 480 ≤ X) (he : 0 ≤ e) (hGrow : 2 < (X:ℝ)^(2*e))
    (hq : q ∈ jointFamily X T Z w d e) (hPass : passes (powerFloor X (1/2-e)) q) :
    Sol39Chen.HasRepresentation T := by
  obtain ⟨hBase,hTest⟩ := exactly_the_two_right_endpoints hX he hGrow hq
  obtain ⟨hT,hp,_,_,_,_⟩ := membership hBase
  obtain ⟨hLeft,hRight⟩ := hTest.mpr hPass
  refine ⟨T-q,mem_range.mpr (by omega),hp,?_⟩
  rw [Nat.sub_sub_self hT]
  exact ⟨hLeft,hRight⟩

#print axioms exactly_the_two_right_endpoints
#print axioms abundant_joint_tests
#print axioms representation_of_pass

end
end Chen39JointShortTest
