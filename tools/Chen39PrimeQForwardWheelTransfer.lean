import Chen39PrimeQForwardTransfer

/-! Preserve the exact 1050 class through the true left Chen transfer.
Each left convolution uses a fixed right support, chosen before n.
-/

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Chen39PrimeQForwardWheelTransfer

open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor (powerFloor smallCut)
open Chen39PrimeQForwardTransfer
open Chen39PrimeQWholeWindow
open Chen39CofactorChenCore Chen39CofactorCommonDensity
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open Chen39DHRSevenTransfer (squarefreeFiber squarefree_transfer_for_targets)
open scoped Classical Topology

noncomputable section

open private Chen39PrimeQWholeWindow.right_clean from Chen39PrimeQWholeWindow

def exactWheelTargets (b X : ℕ) : Finset ℕ :=
  (ChenPowerRows.window X).filter (fun n => rightWheel n=b)

def exactWheelSupport (K b X Z : ℕ) : Finset ℕ :=
  (rights (companionBound K) (91/1000) (companionExponent K) (fun _ _ => True) X Z).filter
    (fun q => q%1050=b)

def fixedWheelSupply (K : ℕ) : Prop :=
  RowSupply (companionExponent K) (companionBound K) (91/1000) (companionExponent K)
    (fun _ _ => True)

private theorem fixed_wheel_supply_of_all {K : ℕ} (h : fixedWheelSupply K) (b : ℕ) :
    RelativeRoughSupply (companionExponent K) (exactWheelTargets b) (exactWheelSupport K b) := by
  obtain ⟨c,hc,hb⟩ := h
  refine ⟨c,hc,hb.mono ?_⟩
  intro X hX n hn
  obtain ⟨hWin,hEq⟩ := mem_filter.mp hn
  let Z := powerFloor X (companionExponent K)
  let R := rights (companionBound K) (91/1000) (companionExponent K) (fun _ _=>True) X Z
  have hIdent : ((roughFiber X n Z R).filter (fun q => q%1050=rightWheel n)) =
      roughFiber X n Z (exactWheelSupport K b X Z) := by
    ext q
    simp only [roughFiber,exactWheelSupport,R,mem_filter,hEq]
    tauto
  have hBound := hX n hWin
  change c*(X:ℝ)*commonDensity n Z ≤
    (((roughFiber X n Z R).filter (fun q => q%1050=rightWheel n)).card:ℝ) at hBound
  rw [hIdent] at hBound
  exact hBound

/-- Fixed residue, true left Chen, exact q and q+6 factor budget. -/
theorem true_left_on_fixed_wheel {K : ℕ} (h : fixedWheelSupply K) (b : ℕ) :
    ∃ c ρ : ℝ, 0<c ∧ 0<ρ ∧ ρ<1 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, rightWheel n=b → n∉E →
          ∃ S : Finset ℕ, c*(X:ℝ)/Real.log X^6≤(S.card:ℝ) ∧
            ∀ q ∈ S, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧ q%1050=b ∧
              RightData (companionBound K) X (powerFloor X (companionExponent K)) q
                (91/1000) (companionExponent K) (fun _ _ => True) := by
  have hSmall := fixed_wheel_supply_of_all h b
  obtain ⟨Q,_,c,ρ,_,_,hc,hρ,hρ₁,hh⟩ := squarefree_transfer_for_targets
    (exponent_pos K) ((exponent_le K).trans (by norm_num))
    (targets:=exactWheelTargets b) (F:=exactWheelSupport K b)
    (fun _ => filter_subset ..)
    (fun _ _ => (filter_subset ..).trans (filter_subset ..))
    (fun _ _ _ _ hw hq => Chen39PrimeQWholeWindow.right_clean hw (mem_filter.mp hq).1)
    (fun _ _ _ hq => (mem_filter.mp (mem_filter.mp hq).1).2.squarefree)
    hSmall
  refine ⟨c,ρ,hc,hρ,hρ₁,hh.mono ?_⟩
  intro X hX
  obtain ⟨_,_,E,hE,hRows⟩ := hX
  refine ⟨E,hE,?_⟩
  intro n hn hRes hGood
  let Z := powerFloor X (companionExponent K)
  let w := smallCut (3*scale X) Q
  let S := squarefreeFiber X n w (exactWheelSupport K b X Z)
  have hnT : n∈exactWheelTargets b X := mem_filter.mpr ⟨hn,hRes⟩
  refine ⟨S,(hRows n hnT hGood).2.1,?_⟩
  intro q hq
  obtain ⟨hPair,hSF⟩ := mem_filter.mp hq
  obtain ⟨hSupp,hqn,_,hp,_,_⟩ := mem_filter.mp hPair
  obtain ⟨hR,hb⟩ := mem_filter.mp hSupp
  exact ⟨Nat.sub_add_cancel hqn,hp,hSF,hb,(mem_filter.mp hR).2⟩

private def wheelClasses : Finset ℕ := {11,311,347,647}

private theorem right_wheel_mem (n : ℕ) : rightWheel n ∈ wheelClasses := by
  unfold rightWheel
  split <;> split <;> decide

private theorem wheel_classes_card : wheelClasses.card=4 := by decide

/-- A single power-saving exceptional set for all original target classes,
while each counted q lies in the exact prescribed row for its target.
-/
theorem true_left_and_prime_q_p2_exact_wheel :
    ∃ (K : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, n∉E →
          ∃ S : Finset ℕ, c*(X:ℝ)/Real.log X^6≤(S.card:ℝ) ∧
            ∀ q ∈ S, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
              q%1050=rightWheel n ∧
              RightData (companionBound K) X (powerFloor X (companionExponent K)) q
                (91/1000) (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,hK⟩ := exists_row_supply
  let _ : Nonempty ↥wheelClasses := ⟨⟨11,by decide⟩⟩
  have hFix (b : ↥wheelClasses) := true_left_on_fixed_wheel hK b.val
  choose c ρ hc hρ hρ₁ hRows using hFix
  obtain ⟨iC,_,hMinC⟩ := Finset.exists_min_image (univ : Finset ↥wheelClasses) c univ_nonempty
  obtain ⟨iR,_,hMinR⟩ := Finset.exists_min_image (univ : Finset ↥wheelClasses) ρ univ_nonempty
  let r := ρ iR
  have hr : 0<r := hρ iR
  have hr₁ : r/2<1 := by have := hρ₁ iR; dsimp only [r]; linarith
  have hAll := Filter.eventually_all.mpr hRows
  have hSlack := ((tendsto_rpow_atTop (half_pos hr)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (4:ℝ)
  refine ⟨K,c iC,r/2,hc iC,half_pos hr,hr₁,?_⟩
  filter_upwards [hAll,hSlack,eventually_ge_atTop (2:ℕ)] with X hAll hSlack hX
  choose E hE hGood using hAll
  let U : Finset ℕ := (univ : Finset ↥wheelClasses).biUnion E
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ : (0:ℝ)<X := zero_lt_one.trans_le hX₁
  have hCard : (U.card:ℝ)≤(X:ℝ)^(1-r/2) := by
    calc
      _ ≤ ∑ b : ↥wheelClasses, ((E b).card:ℝ) := by
        exact_mod_cast card_biUnion_le (s:=univ) (t:=E)
      _ ≤ ∑ _b : ↥wheelClasses, (X:ℝ)^(1-r) := by
        apply sum_le_sum
        intro b _
        exact (hE b).trans (Real.rpow_le_rpow_of_exponent_le hX₁
          (sub_le_sub_left (hMinR b (mem_univ b)) 1))
      _ = (4:ℝ)*(X:ℝ)^(1-r) := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,wheel_classes_card]
        norm_num
      _ ≤ (X:ℝ)^(r/2)*(X:ℝ)^(1-r) :=
        mul_le_mul_of_nonneg_right hSlack (by positivity)
      _ = _ := by rw [←Real.rpow_add hX₀]; congr 1; ring
  refine ⟨U,hCard,?_⟩
  intro n hn hNU
  let b : ↥wheelClasses := ⟨rightWheel n,right_wheel_mem n⟩
  have hNE : n∉E b := fun h => hNU (mem_biUnion.mpr ⟨b,mem_univ _,h⟩)
  obtain ⟨S,hCount,hS⟩ := hGood b n hn rfl hNE
  refine ⟨S,?_,hS⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hMinC b (mem_univ b)) (Nat.cast_nonneg X)) (by positivity)).trans hCount

end

end Chen39PrimeQForwardWheelTransfer

#print axioms Chen39PrimeQForwardWheelTransfer.true_left_on_fixed_wheel
#print axioms Chen39PrimeQForwardWheelTransfer.true_left_and_prime_q_p2_exact_wheel

