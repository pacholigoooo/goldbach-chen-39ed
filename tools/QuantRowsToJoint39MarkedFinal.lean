import QuantRowsToJoint39MarkedGlobal
import QuantRowsToJoint39WideSquarefree

/-! Transfer of the genuine same-point double-failure supply to the exact
original target window, retaining the fully squarefree six-form witness. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter ChenSquareSample.ChenMinor
open QuantRowsToJoint39WideWheel QuantRowsToJoint39Intersection ChenNearRightProductSquarefree
open scoped Classical Topology

open private QuantRowsToJoint39WideWheel.jointRight_mono
  QuantRowsToJoint39WideWheel.jointRight_anchor_mono from QuantRowsToJoint39WideCount
open private QuantRowsToJoint39WideWheel.eventually_failure_half from QuantRowsToJoint39WideSquarefree

/-- One strictly positive debit credit on exactly the same wide reference
set and the original dyadic upper-half window. -/
theorem same_window_double_failure_count :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050^2*(X:ℝ)^(1-ρ) ∧
          ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T ∉ E →
            ∀ b, compatibleRow T b → b%30=17 →
              c*(X:ℝ)/(1+Real.log (X:ℝ))^6 ≤
                ((doubleFailure (wideSquarefreeFixedPowerRight X T γ b)).card:ℝ) := by
  obtain ⟨d,γ,ρ,w,hd,hγ,hρ,hρ₁,hMass⟩ := physical_double_failure_count
  let c := d/128
  have hc : 0 < c := by dsimp [c]; positivity
  have hScale : Tendsto (fun X : ℕ => 3*X/5) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with X hX
    omega
  refine ⟨c/2,γ,ρ,half_pos hc,hγ,hρ,hρ₁,?_⟩
  filter_upwards [hScale.eventually hMass,
    QuantRowsToJoint39WideWheel.eventually_failure_half hγ hc,
    eventually_ge_atTop (120:ℕ)] with X hBlock hLoss hX
  let N := 3*X/5
  let B := 3*N
  let Y := powerFloor X γ
  let L := Real.log (B:ℝ)
  let LX := 1+Real.log (X:ℝ)
  obtain ⟨hCut,E,hE,hCount⟩ := hBlock
  have hNX : N ≤ X := by dsimp [N]; omega
  have hE' : (N:ℝ)^(1-ρ) ≤ (X:ℝ)^(1-ρ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (sub_nonneg.mpr hρ₁)
  refine ⟨E,hE.trans (mul_le_mul_of_nonneg_left hE' (by positivity)),?_⟩
  intro T hlo hhi hGood b hb hbForced
  have hLo : 5*N ≤ 2*T := by dsimp [N]; omega
  have hHi : 2*T ≤ 7*N := by dsimp [N]; omega
  have hHX : X ≤ 2*N := by dsimp [N]; omega
  have hXB : X ≤ B := by dsimp [B,N]; omega
  have hBX : B ≤ 2*X := by dsimp [B,N]; omega
  have hXp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hBp : 0 < (B:ℝ) := Nat.cast_pos.mpr (by dsimp [B,N]; omega)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [B,N]; omega))
  have hLX : 0 < LX := by dsimp [LX]; linarith only [Real.log_natCast_nonneg X]
  have hLog : L ≤ 2*LX := by
    have hX₂ : (2:ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have hLog₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) hX₂
    have hComp := Real.log_le_log hBp (show (B:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast hBX)
    rw [Real.log_mul (by norm_num) hXp.ne'] at hComp
    dsimp [L,LX]
    linarith only [hLog₂,hComp]
  have hYB : Y ≤ powerFloor B γ :=
    Nat.floor_le_floor (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXB) hγ.le)
  have hSubset : wideJointRight N T (w N) (powerFloor B γ) b ⊆ wideFixedPowerRight X T γ b :=
    (QuantRowsToJoint39WideWheel.jointRight_mono (N := N) (T := T) (w := w N) (r := b) hYB).trans
      (QuantRowsToJoint39WideWheel.jointRight_anchor_mono (N := N) (T := T) (r := b) (hYB.trans hCut))
  let F := wideFixedPowerRight X T γ b
  let G := doubleFailure F
  have hG : d*(N:ℝ)/L^6 ≤ (G.card:ℝ) := by
    apply (hCount T hLo hHi hGood b hb hbForced).trans
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hSubset))
  have hXR : (X:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast hHX
  have hLoCount : c*(X:ℝ)/LX^6 ≤ (G.card:ℝ) := calc
    _ = d*((X:ℝ)/2)/(2*LX)^6 := by
      dsimp only [c]
      rw [mul_pow]
      field_simp [hLX.ne']
      ring
    _ ≤ d*(N:ℝ)/(2*LX)^6 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        (by simpa only [mul_comm] using hXR)) hd.le) (by positivity)
    _ ≤ d*(N:ℝ)/L^6 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL _)
        (pow_le_pow_left₀ hL.le hLog _)
    _ ≤ _ := hG
  have hBadSub : G.filter (fun q => ¬Squarefree (fullProduct T q)) ⊆
      F.filter (fun q => ¬Squarefree (fullProduct T q)) :=
    filter_subset_filter _ (filter_subset _ _)
  have hBad : (((G.filter (fun q => ¬Squarefree (fullProduct T q))).card):ℝ) ≤
      (c/2)*(X:ℝ)/LX^6 :=
    (Nat.cast_le.mpr (card_le_card hBadSub)).trans (hLoss T (by omega) hhi b)
  have hEq : G.filter (fun q => Squarefree (fullProduct T q)) =
      doubleFailure (wideSquarefreeFixedPowerRight X T γ b) := by
    ext q
    simp only [G,F,doubleFailure,wideSquarefreeFixedPowerRight,mem_filter]
    tauto
  have hPart : ((G.filter (fun q => Squarefree (fullProduct T q))).card:ℝ) +
      ((G.filter (fun q => ¬Squarefree (fullProduct T q))).card:ℝ) = (G.card:ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := G) (fun q => Squarefree (fullProduct T q))
  rw [hEq] at hPart
  change (c/2)*(X:ℝ)/LX^6 ≤ _
  rw [show c*(X:ℝ)/LX^6 = 2*((c/2)*(X:ℝ)/LX^6) by ring] at hLoCount
  linarith only [hBad,hPart,hLoCount]

#print axioms same_window_double_failure_count

end QuantRowsToJoint39MarkedOverlap
