import Chen39PrimeQForwardObserved
import Chen39PrimeQReverseNormalize
import Chen39P2ForwardNetComplete

/-! Positive forward mass on the genuine prime q window. The rank loss is
absorbed relative to the actual density before choosing the scale threshold.
-/

set_option autoImplicit false
set_option maxRecDepth 6000

namespace Chen39PrimeQForwardPositive

open Finset Filter FareyBrun
open Chen39PrimeQForwardMarked Chen39PrimeQForwardObserved Chen39PrimeQReverseNormalize
open Chen39PrimeQForwardBasic (basic_row_budget)
open Chen39P2MarkerIntegerLevel Chen39ReverseFareyBrun Chen39ReverseBlockWeights
open Chen39CofactorP4Hybrid Chen39CofactorP4Rank Chen39CofactorP3Mertens
open Chen39CofactorCommonDensity
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open Chen39P2ForwardObserved (amp_eq)
open scoped Classical Topology

noncomputable section

open private Chen39P2ForwardNetComplete.eventual_band_lower from Chen39P2ForwardNetComplete
open private Chen39CofactorRoughSupply.blockCount_le from Chen39CofactorRoughSupply

theorem cutoff_le_scale (K : ℕ) : ∀ᶠ X : ℕ in atTop, sharedCut K X ≤ X := by
  filter_upwards [shared_cut_eventually K, eventually_ge_atTop (1 : ℕ)] with X hw hX
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact hw.2.1.le.trans (Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX' (show (1/11:ℝ) ≤ 1 by norm_num)))

/-- The real width, ignoring rounding, equals the cofactor width times the
ratio of the two wheel totients. -/
theorem main_unit_ge_common_density (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      c * (X:ℝ) * Real.log X * commonDensity n (sharedCut K X) ≤ mainUnit K X n := by
  obtain ⟨c, hc, hm⟩ := Chen39P2ForwardNetSupply.main_ge_common_density K
  let A := suzukiLowerSieveAmplitude
  have hA : 0 < A := by dsimp only [A]; rw [amp_eq]; positivity
  refine ⟨c/(2*A), by positivity, ?_⟩
  filter_upwards [hm, shared_cut_eventually K, eventually_ge_atTop (480:ℕ)] with X hm hw hX n
  let w := sharedCut K X
  let B := forwardFareyModel n K w
  let V := bandDensity w (markCut X)
  let L := Real.log (X:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hB : 0 ≤ B := common_farey_model_nonneg n K w (by omega : 2 ≤ w)
  have hV : 0 ≤ V := (bandDensity_pos _ _).le
  have hUpper : (((7*X/40:ℕ):ℝ) - (X/6:ℕ)) ≤ (X:ℝ)/60 := by
    have h₁ : 40*((7*X/40:ℕ):ℝ) ≤ 7*(X:ℝ) := by
      exact_mod_cast (show 40*(7*X/40) ≤ 7*X by omega)
    have h₂ : (X:ℝ) ≤ 6*(((X/6:ℕ):ℝ)+1) := by
      exact_mod_cast (show X ≤ 6*(X/6+1) by omega)
    have h₃ : (480:ℝ) ≤ X := by exact_mod_cast hX
    linarith only [h₁,h₂,h₃]
  have hφ210 : ((210:ℕ).totient:ℝ)=48 := by exact_mod_cast (by decide : (210:ℕ).totient=48)
  have hφ1050 : ((1050:ℕ).totient:ℝ)=240 := by exact_mod_cast (by decide : (1050:ℕ).totient=240)
  have hRaw : L * Chen39P2ForwardNetSupply.main K X n =
      A * (((7*X/40:ℕ):ℝ) - (X/6:ℕ)) / (210:ℕ).totient * B * V := by
    dsimp only [Chen39P2ForwardNetSupply.main, Chen39P2SwitchMass.windowUnit, B, V, markCut, w, L]
    rw [show 2 * Real.exp Real.eulerMascheroniConstant = A from amp_eq.symm]
    have hLog : Real.log (X:ℝ) ≠ 0 := hL.ne'
    field_simp [hLog, hφ210]
  have hComp : L * Chen39P2ForwardNetSupply.main K X n ≤ 2 * A * mainUnit K X n := by
    rw [hRaw, hφ210]
    calc
      _ ≤ A * ((X:ℝ)/60) / 48 * B * V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper hA.le) (by norm_num))
          hB) hV
      _ = _ := by
        change _ = 2 * A * (((X:ℝ)/24)/(1050:ℕ).totient * B * V)
        rw [hφ1050]
        ring
  have hBound := (mul_le_mul_of_nonneg_left (hm n) hL.le).trans hComp
  have hb := div_le_div_of_nonneg_right hBound (show 0 ≤ 2*A by positivity)
  calc
    _ = (L * (c * (X:ℝ) * commonDensity n w))/(2*A) := by ring
    _ ≤ (2*A*mainUnit K X n)/(2*A) := hb
    _ = _ := by rw [mul_div_cancel_left₀ _ (show 2*A ≠ 0 by positivity)]

/-- The floor endpoints have a relative cost at most 1/10000. -/
theorem window_mass_lower {X : ℕ} (hX : 240000 ≤ X) :
    (9999/10000:ℝ) * (((X:ℝ)/24)/(1050:ℕ).totient) ≤ windowMass X := by
  have h₁ : 40*(((7*(5*X)/40:ℕ):ℝ)+1) ≥ 7*(5*(X:ℝ)) := by
    exact_mod_cast (show 7*(5*X) ≤ 40*(7*(5*X)/40+1) by omega)
  have h₂ : 6*(((5*X)/6:ℕ):ℝ) ≤ 5*(X:ℝ) := by
    exact_mod_cast (show 6*((5*X)/6) ≤ 5*X by omega)
  have h₃ : (240000:ℝ) ≤ X := by exact_mod_cast hX
  unfold windowMass
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h₁,h₂,h₃]) (Nat.cast_nonneg _)

set_option maxHeartbeats 2800000 in
theorem exists_forward_net_lower :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      (1055/10000:ℝ) * Real.exp Real.eulerMascheroniConstant * mainUnit K X n ≤
        forwardNet X n (sharedCut K X) (markCut X) (markUpper X) := by
  let A := suzukiLowerSieveAmplitude
  have hA : 0 < A := by dsimp only [A]; rw [amp_eq]; positivity
  let δ := A / 100000
  have hδ : 0 < δ := by positivity
  obtain ⟨cB, hcB, hBand⟩ := Chen39P2ForwardNetComplete.eventual_band_lower
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (eventually_rank_gap_le_lowExponent (show 0 < cB * A / 20000 by positivity))
  let e := lowRankError K
  let tail := Real.exp e - 1 + e * Real.exp e
  have hSmall : tail ≤ (cB * A / 20000) * lowExponent K := (hK K le_rfl).2
  obtain ⟨CB, hCB, hBasic⟩ := basic_row_budget K 7
  obtain ⟨CM, hCM, hMarked⟩ := actual_marked_row_budget K 7
  obtain ⟨c, hc, hMain⟩ := main_unit_ge_common_density K
  obtain ⟨cV, hcV, hV⟩ := commonDensity_inverse_log_lower
  let C := 11 * CB + CM / 2
  let cRel := c * cV
  have hcRel : 0 < cRel := by positivity
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨K, ?_⟩
  filter_upwards [forward_net_ge_observed_main δ hδ, hBasic, hMarked, hMain, hBand K,
    shared_cut_eventually K, cutoff_le_scale K, hLg.eventually_ge_atTop (max 1 (10000*C/(A*cRel))),
    eventually_ge_atTop (240000:ℕ)] with
    X hForward hBasicX hMarkedX hMainX hBandX hW hwX hLog hX n
  let w := sharedCut K X
  let V := bandDensity w (markCut X)
  let H := windowMass X
  let B := forwardFareyModel n K w
  let L := Real.log (X : ℝ)
  let P := mainUnit K X n
  let EB := CB * (X : ℝ) / L ^ 7
  let EM := CM * (X : ℝ) / L ^ 7
  have hL₁ : 1 ≤ L := (le_max_left ..).trans hLog
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hw₂ : 2 ≤ w := by omega
  have hH : 0 ≤ H := by
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast
      (show (5*X)/6 ≤ 7*(5*X)/40 by omega))) (Nat.cast_nonneg _)
  have hBM : smallSiftDensity n w ≤ B := (common_farey_model_bounds n K w hw₂).1
  have hSmallD : 0 ≤ smallSiftDensity n w := small_density_nonneg n w
  have hRankSmall : tail ≤ A * V / 20000 := by
    calc
      _ ≤ (cB * A / 20000) * lowExponent K := hSmall
      _ = (A / 20000) * (cB * lowExponent K) := by ring
      _ ≤ (A / 20000) * V := mul_le_mul_of_nonneg_left hBandX (by positivity)
      _ = _ := by ring
  have hRank : H * smallSiftDensity n w * tail ≤ A * (fwdModel X n K w * V) / 20000 := by
    calc
      _ ≤ (H * B) * (A * V / 20000) := mul_le_mul (mul_le_mul_of_nonneg_left hBM hH) hRankSmall
        (by dsimp only [tail, e, lowRankError]
            exact add_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity))
        (mul_nonneg hH (hSmallD.trans hBM))
      _ = _ := by dsimp only [H, B, fwdModel]; ring
  have hBaseErr : fwdBasicError X n K w ≤ EB := (hBasicX n).1
  have hGapErr : fwdGap X n K w ≤ H * smallSiftDensity n w * tail +
      (2 + 2 * (blockCount w : ℝ)) * EB := (hBasicX n).2
  have hMarkErr : markedRowError X n K w (markCut X) (markUpper X) (markLevel X) ≤ EM := hMarkedX n
  have hBlocks := Chen39CofactorRoughSupply.blockCount_le hw₂ hwX hL₁
  have hPbase : cRel * (X : ℝ) / L ^ 5 ≤ P := by
    have hDen := hV X n w (by omega) hwX hL₁
    calc
      _ = (c * (X : ℝ) * L) * (cV / L ^ 6) := by dsimp only [cRel]; field_simp [hL.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hDen (by positivity)).trans (hMainX n)
  have hCV : C ≤ (A/10000)*cRel*L := by
    have h := (div_le_iff₀ (show 0 < A*cRel by positivity)).mp ((le_max_right ..).trans hLog)
    change 10000*C ≤ L*(A*cRel) at h
    linarith only [h]
  have hAP : (3 + 2 * (blockCount w : ℝ)) * EB + EM / 2 ≤ A * P / 10000 := by
    calc
      _ ≤ (11 * L) * EB + L * (EM / 2) := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [hBlocks, hL₁]) (by dsimp only [EB]; positivity))
        (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hL₁ (show 0 ≤ EM / 2 by dsimp only [EM]; positivity)))
      _ = C * (X : ℝ) / L ^ 6 := by dsimp only [C, EB, EM]; field_simp [hL.ne']
      _ ≤ ((A/10000)*cRel*L) * (X : ℝ) / L ^ 6 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCV (by positivity)) (by positivity)
      _ = (A/10000) * (cRel * (X : ℝ) / L ^ 5) := by field_simp [hL.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hPbase (by positivity : 0 ≤ A/10000)).trans_eq (by ring)
  have hActual : (9999/10000:ℝ)*A*P ≤ A*(fwdModel X n K w * V) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (window_mass_lower hX) (hSmallD.trans hBM))
      (bandDensity_pos w (markCut X)).le) hA.le
    simpa only [fwdModel, P, mainUnit, w, B, V, markCut, mul_assoc, mul_left_comm, mul_comm] using h
  have hObs := hForward n K w hw₂
  dsimp only at hObs
  change (53/1000*A - 3*δ)*(fwdModel X n K w*V) - fwdBasicError X n K w -
      fwdGap X n K w - markedRowError X n K w (markCut X) (markUpper X) (markLevel X)/2 ≤ _ at hObs
  have hAP0 : 0 ≤ A*P := mul_nonneg hA.le ((by positivity : 0 ≤ cRel * (X:ℝ)/L^5).trans hPbase)
  have hCoef : (1055/10000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n =
      (1055/20000:ℝ)*A*P := by
    dsimp only [A,P]
    rw [amp_eq]
    ring
  rw [hCoef]
  dsimp only [δ] at hObs
  linarith only [hObs,hRank,hBaseErr,hGapErr,hMarkErr,hActual,hAP,hAP0]

end

end Chen39PrimeQForwardPositive

#print axioms Chen39PrimeQForwardPositive.main_unit_ge_common_density
#print axioms Chen39PrimeQForwardPositive.exists_forward_net_lower

