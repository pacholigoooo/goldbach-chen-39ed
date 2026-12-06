import Chen39P2ForwardObserved
import Chen39P2MarkedRowBudget
import Chen39P2ForwardNetSupply

/-! Absorbing the observed forward remainders at one fixed rank. -/

namespace Chen39P2ForwardNetComplete

open Finset Filter FareyBrun
open Chen39P2ForwardObserved Chen39P2ForwardNetSupply Chen39P2SwitchMass
open Chen39P2MarkerIntegerLevel Chen39ReverseFareyBrun Chen39ReverseBlockWeights
open Chen39CofactorP4Hybrid Chen39CofactorP4Rank Chen39CofactorP3Mertens
open Chen39CofactorDensityScale Chen39CofactorCommonDensity
open Chen39CofactorChenCore Chen39AffineP2Transfer
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open scoped Classical Topology

open private Chen39CofactorRoughSupply.blockCount_le from Chen39CofactorRoughSupply
open private Chen39CofactorDensityScale.scaleLog Chen39CofactorDensityScale.scaleLog_pos
  from Chen39CofactorDensityScale

private theorem eventual_band_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∀ᶠ X : ℕ in atTop,
      c * lowExponent K ≤ bandDensity (sharedCut K X) (markCut X) := by
  obtain ⟨C, hC, hT⟩ := linearTail_lower
  refine ⟨C / 15, by positivity, ?_⟩
  intro K
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [shared_cut_eventually K, hLg.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (480 : ℕ)] with X hw hLog hX
  let w := sharedCut K X
  let Z := markCut X
  let L := Real.log (X : ℝ)
  let β := lowExponent K / 5
  have hβ : 0 < β := div_pos (lowExponent_pos K) (by norm_num)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hwZ : w < Z := hw.2.1.trans_le
    (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)))
  have hZX : Z ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (91 / 1000 : ℝ) ≤ 1 by norm_num))
  have hLow : β * L ≤ Chen39CofactorDensityScale.scaleLog w := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hXp β) (Nat.lt_floor_add_one ((X : ℝ) ^ β)).le
    rw [Real.log_rpow hXp] at h
    change β * L ≤ Real.log ((w : ℝ) + 1) at h
    unfold Chen39CofactorDensityScale.scaleLog
    linarith only [h]
  have hHigh : Chen39CofactorDensityScale.scaleLog (Z - 1) ≤ 3 * L := by
    have hN : Z - 1 + 1 ≤ 2 * X := by omega
    have h' : ((Z - 1 : ℕ) : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast hN
    have h := Real.log_le_log (by positivity : 0 < ((Z - 1 : ℕ) : ℝ) + 1) h'
    rw [Real.log_mul (by norm_num) hXp.ne'] at h
    unfold Chen39CofactorDensityScale.scaleLog
    have hLog' : 1 ≤ L := hLog
    linarith only [h, hLog', Real.log_two_lt_d9]
  have hRatio : β / 3 ≤ Chen39CofactorDensityScale.scaleLog w /
      Chen39CofactorDensityScale.scaleLog (Z - 1) := by
    apply (le_div_iff₀ (Chen39CofactorDensityScale.scaleLog_pos _)).mpr
    calc
      _ ≤ (β / 3) * (3 * L) := mul_le_mul_of_nonneg_left hHigh (by positivity)
      _ = β * L := by ring
      _ ≤ _ := hLow
  have hw₂ : 2 ≤ w := (by decide : 2 ≤ 7).trans hw.1
  rw [bandDensity_eq hw₂]
  calc
    _ = C * (β / 3) := by dsimp only [β]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRatio hC.le).trans (hT w (Z - 1) hw.1 (by omega))

private theorem shared_window_cut {K X : ℕ} (hX : 480 ≤ X)
    (hw : sharedCut K X < ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊) : sharedCut K X ≤ X / 6 := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow : (sharedCut K X : ℝ) ≤ (X : ℝ) ^ (1 / 11 : ℝ) :=
    (lt_of_not_ge fun h => (not_le_of_gt hw) (Nat.ceil_le.mpr h)).le
  have hsq : (sharedCut K X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hpow.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hSix : (6 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h36 : (36 : ℝ) ≤ X := by exact_mod_cast (show 36 ≤ X by omega)
    have h := Real.sqrt_le_sqrt h36
    norm_num at h
    exact h
  have hBound : (sharedCut K X : ℝ) * 6 ≤ X := calc
    _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
      mul_le_mul hsq hSix (by norm_num) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg X)]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by exact_mod_cast hBound)

private theorem raw_main_eq (K X n : ℕ) (hL : Real.log (X : ℝ) ≠ 0) :
    suzukiLowerSieveAmplitude *
      (fwdModel X n K (sharedCut K X) * bandDensity (sharedCut K X) (markCut X)) =
      Real.log (X : ℝ) * main K X n := by
  have hUnit : forwardWindowMass X / Real.log (X : ℝ) = windowUnit X := by
    unfold forwardWindowMass windowUnit
    rw [div_div]
  rw [amp_eq]
  unfold main fwdModel markCut
  dsimp only
  rw [← hUnit]
  field_simp [hL]

def BasicObservedBudget (K : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
    let w := sharedCut K X
    let E := C * (X : ℝ) / Real.log (X : ℝ) ^ 7
    let e := lowRankError K
    fwdBasicError X n K w ≤ E ∧ fwdGap X n K w ≤
      forwardWindowMass X * smallSiftDensity n w * (Real.exp e - 1 + e * Real.exp e) +
        (2 + 2 * (blockCount w : ℝ)) * E

set_option maxHeartbeats 2000000 in
theorem exists_forward_net_of_basic (hRows : ∀ K : ℕ, BasicObservedBudget K) :
    ∃ K : ℕ, ForwardNetInput K := by
  let A := suzukiLowerSieveAmplitude
  have hA : 0 < A := by dsimp only [A]; rw [amp_eq]; positivity
  let δ := A / 100000
  have hδ : 0 < δ := by positivity
  obtain ⟨cB, hcB, hBand⟩ := eventual_band_lower
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_rank_gap_le_lowExponent (show 0 < cB * A / 20000 by positivity))
  let e := lowRankError K
  let tail := Real.exp e - 1 + e * Real.exp e
  have hSmall : tail ≤ (cB * A / 20000) * lowExponent K := (hK K le_rfl).2
  obtain ⟨CB, hCB, hBasic⟩ := hRows K
  obtain ⟨CM, hCM, hMarked⟩ := Chen39P2MarkedRowBudget.actual_marked_row_budget K 7
  obtain ⟨c, hc, hMain⟩ := main_ge_common_density K
  obtain ⟨cV, hcV, hV⟩ := commonDensity_inverse_log_lower
  let C := 11 * CB + CM / 2
  let cRel := c * cV
  have hcRel : 0 < cRel := mul_pos hc hcV
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hWg := (tendsto_rpow_atTop (show 0 < lowExponent K / 5 from
    div_pos (lowExponent_pos K) (by norm_num))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨K, ?_⟩
  unfold ForwardNetInput
  filter_upwards [forward_net_ge_observed_main δ hδ, hBasic, hMarked, hMain, hBand K,
    shared_cut_eventually K, hLg.eventually_ge_atTop (max 1 (10000 * C / cRel)),
    hWg.eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (480 : ℕ)] with
    X hForward hBasicX hMarkedX hMainX hBandX hW hLog hWgrow hX n hn
  let w := sharedCut K X
  let Z := markCut X
  let Y := markUpper X
  let V := bandDensity w Z
  let H := forwardWindowMass X
  let B := forwardFareyModel n K w
  let L := Real.log (X : ℝ)
  let P := main K X n
  let EB := CB * (X : ℝ) / L ^ 7
  let EM := CM * (X : ℝ) / L ^ 7
  have hL₁ : 1 ≤ L := (le_max_left ..).trans hLog
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hw : 8 ≤ w := Nat.le_floor hWgrow
  have hwX : w ≤ X / 6 := shared_window_cut hX hW.2.1
  have hw₂ : 2 ≤ w := by omega
  have hH : 0 ≤ H := by
    unfold H forwardWindowMass
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show X / 6 ≤ 7 * X / 40 by omega)))
      (Nat.cast_nonneg _)
  have hBM : smallSiftDensity n w ≤ B := (common_farey_model_bounds n K w hw₂).1
  have hSmallD : 0 ≤ smallSiftDensity n w := small_density_nonneg n w
  have hRankSmall : tail ≤ A * V / 20000 := by
    calc
      _ ≤ (cB * A / 20000) * lowExponent K := hSmall
      _ = (A / 20000) * (cB * lowExponent K) := by ring
      _ ≤ (A / 20000) * V := mul_le_mul_of_nonneg_left hBandX (by positivity)
      _ = _ := by ring
  have hRank : H * smallSiftDensity n w * tail ≤ (1 / 20000) * (L * P) := by
    calc
      _ ≤ (H * B) * (A * V / 20000) := mul_le_mul (mul_le_mul_of_nonneg_left hBM hH) hRankSmall
        (by dsimp only [tail, e, lowRankError]
            exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity))
        (mul_nonneg hH (hSmallD.trans hBM))
      _ = (1 / 20000) * (A * (fwdModel X n K w * V)) := by dsimp only [H, B, A, fwdModel]; ring
      _ = _ := by rw [raw_main_eq K X n hL.ne']
  have hBaseErr : fwdBasicError X n K w ≤ EB := (hBasicX n).1
  have hGapErr : fwdGap X n K w ≤ H * smallSiftDensity n w * tail +
      (2 + 2 * (blockCount w : ℝ)) * EB := (hBasicX n).2
  have hMarkErr : fwdMarkedErrors X n K w ≤ EM := hMarkedX n
  have hBlocks := Chen39CofactorRoughSupply.blockCount_le hw₂ (by omega) hL₁
  have hPbase : cRel * (X : ℝ) / L ^ 6 ≤ P := by
    have hDen := hV X n w (by omega) (by omega) hL₁
    calc
      _ = (c * (X : ℝ)) * (cV / L ^ 6) := by dsimp only [cRel]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hDen (by positivity)).trans (hMainX n)
  have hPraw : cRel * (X : ℝ) / L ^ 5 ≤ L * P := by
    calc
      _ = L * (cRel * (X : ℝ) / L ^ 6) := by field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hPbase hL.le
  have hCV : C ≤ (1 / 10000) * cRel * L := by
    have h := (div_le_iff₀ hcRel).mp ((le_max_right ..).trans hLog)
    change 10000 * C ≤ L * cRel at h
    linarith only [h]
  have hAP : (3 + 2 * (blockCount w : ℝ)) * EB + EM / 2 ≤ (1 / 10000) * (L * P) := by
    calc
      _ ≤ (11 * L) * EB + L * (EM / 2) := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hBlocks, hL₁]) (by dsimp only [EB]; positivity))
        (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hL₁ (show 0 ≤ EM / 2 by dsimp only [EM]; positivity)))
      _ = C * (X : ℝ) / L ^ 6 := by dsimp only [C, EB, EM]; field_simp [hL.ne']
      _ ≤ ((1 / 10000) * cRel * L) * (X : ℝ) / L ^ 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCV (by positivity)) (by positivity)
      _ = (1 / 10000) * (cRel * (X : ℝ) / L ^ 5) := by field_simp [hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hPraw (by norm_num)
  have hAll : fwdBasicError X n K w + fwdGap X n K w + fwdMarkedErrors X n K w / 2 ≤
      (3 / 20000) * (L * P) := by
    calc
      _ ≤ H * smallSiftDensity n w * tail + ((3 + 2 * (blockCount w : ℝ)) * EB + EM / 2) := by
        linarith only [hBaseErr, hGapErr, hMarkErr]
      _ ≤ _ := by linarith only [hRank, hAP]
  have hObs := hForward n hn K w hw hwX
  change (21 / 400) * P ≤ Chen39P2SwitchApplication.forwardNet X n w Z Y
  apply le_trans _ hObs
  apply (le_div_iff₀ hL).mpr
  have hEq : (53 / 1000 * A - 3 * δ) * (fwdModel X n K w * V) =
      (5297 / 100000) * (L * P) := by
    dsimp only [δ]
    have h := raw_main_eq K X n hL.ne'
    change A * (fwdModel X n K w * V) = L * P at h
    linarith only [h]
  have hPos : 0 ≤ L * P := (by positivity : 0 ≤ cRel * (X : ℝ) / L ^ 5).trans hPraw
  change (21 / 400) * P * L ≤ (53 / 1000 * A - 3 * δ) * (fwdModel X n K w * V) -
    fwdBasicError X n K w - fwdGap X n K w - fwdMarkedErrors X n K w / 2
  rw [hEq]
  linarith only [hAll, hPos]

theorem exists_p2_supply_of_basic (hRows : ∀ K : ℕ, BasicObservedBudget K) : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
    RelativeRoughSupply β hardTargets p2Right := by
  obtain ⟨K, hK⟩ := exists_forward_net_of_basic hRows
  refine ⟨lowExponent K / 5, div_pos (lowExponent_pos K) (by norm_num), ?_, p2_supply_of_forward_net K hK⟩
  unfold lowExponent
  have hK₀ : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  apply (div_le_one (by norm_num : (0 : ℝ) < 5)).mpr
  apply (div_le_iff₀ (show 0 < (400 : ℝ) * (8 * ((K : ℝ) + 2)) by positivity)).mpr
  nlinarith only [hK₀]

#print axioms exists_forward_net_of_basic
#print axioms exists_p2_supply_of_basic

end Chen39P2ForwardNetComplete
