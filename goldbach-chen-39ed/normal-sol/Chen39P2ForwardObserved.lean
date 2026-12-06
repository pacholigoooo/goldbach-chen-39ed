import Chen39P2ForwardCarrierBridge
import Chen39P2SwitchApplication
import Chen39P2ForwardSieveMain
import Chen39ReverseFareyBrun
import Chen39P2MarkedCapApplied
import Chen39P2MarkerIntegerLevel

/-! The forward sieve with its literal observed remainders. -/

namespace Chen39P2ForwardObserved

open Finset Filter GoldbachRoughFifth FareyBrun ErdosStraus.BrunHooley
open Chen39CofactorBVRows Chen39CofactorBrunWeights Chen39CofactorP4Hybrid
open Chen39P2SwitchDebit Chen39P2SwitchApplication Chen39P2ForwardCarrierBridge
open Chen39TripleSwitch (sevenClass)
open Chen39TripleSwitchBV (lowPrimes)
open Chen39CofactorChenCore (hardTargets)
open Chen39MarkedBandUpper (error)
open Chen39ReverseFareyBrun Chen39CofactorP3Mertens
open Chen39P2ForwardSieveMain Chen39P2MarkerIntegerLevel
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval

open private Chen39CofactorRoughSupply.roots from Chen39CofactorRoughSupply
open private Chen39CofactorP4Supply.accepts from Chen39CofactorP4Supply

def forwardRow (X n : ℕ) : Finset ℕ := wheelRow 210 (sevenClass n) (X / 6) (7 * X / 40)

noncomputable def forwardWindowMass (X : ℕ) : ℝ :=
  (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / (210 : ℕ).totient

noncomputable def fwdFareyWeight (n K w u : ℕ) : ℝ :=
  FareyBrun.box (fareyBlocks w) (fun p =>
    if (u : ZMod p) ∈ Chen39CofactorRoughSupply.roots n p then 1 else 0) (evenRank K w)

noncomputable def fwdModel (X n K w : ℕ) : ℝ := forwardWindowMass X * forwardFareyModel n K w

noncomputable def fwdWeight (n K w u : ℕ) : ℝ := bvPrimeWeight u * fwdFareyWeight n K w u

noncomputable def fwdBasicError (X n K w : ℕ) : ℝ :=
  error w (markCut X) (markCut X ^ 4) (forwardRow X n) (fwdWeight n K w) (fwdModel X n K w)

noncomputable def fwdGap (X n K w : ℕ) : ℝ :=
  smallGap (forwardRow X n) bvPrimeWeight (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w)

noncomputable def fwdMarkedErrors (X n K w : ℕ) : ℝ :=
  ∑ r ∈ lowPrimes (markCut X) (markUpper X),
    error w (markCut X) (markLevel X r)
      ((forwardRow X n).filter (fun u => r ∣ switchValue u)) (fwdWeight n K w)
      (fwdModel X n K w * progressionDensity r)

set_option maxHeartbeats 1000000 in
theorem fwd_farey_majorizes {n K w : ℕ} (hw : 2 ≤ w) (u : ℕ) :
    smallIndicator (Chen39CofactorP4Supply.accepts n w) u ≤ fwdFareyWeight n K w u := by
  let hit (p : ℕ) : Prop := (u : ZMod p) ∈ Chen39CofactorRoughSupply.roots n p
  let upper := FareyBrun.box (fareyBlocks w)
    (fun p => @ite ℝ (hit p) (Classical.propDecidable (hit p)) 1 0) (evenRank K w)
  have hCover : univ.biUnion (fareyBlocks w) = FareyBrun.good 210 w := block_cover 210 w hw
  have hGood : (∀ j p, p ∈ fareyBlocks w j → ¬ hit p) ↔ Chen39CofactorP4Supply.accepts n w u := by
    unfold Chen39CofactorP4Supply.accepts
    rw [← hCover]
    simp only [mem_biUnion, mem_univ, true_and, hit]
    grind
  have hEq : upper = fwdFareyWeight n K w u := by
    dsimp only [upper, fwdFareyWeight]
    congr 1
    funext p
    by_cases h : hit p
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  rw [← hEq]
  simpa only [smallIndicator, hGood, upper, FareyBrun.box, evenRank] using
    sift_indicator_le_weight (fareyBlocks w) hit (fun j => FareyBrun.rank K j.val)

private theorem nonnegative_prime_weight (u : ℕ) : 0 ≤ bvPrimeWeight u := by
  unfold bvPrimeWeight
  split_ifs <;> positivity

private theorem fwd_prime_weight_nonnegative {n K w : ℕ} (hw : 2 ≤ w) (u : ℕ) :
    0 ≤ fwdWeight n K w u := by
  have h : 0 ≤ smallIndicator (Chen39CofactorP4Supply.accepts n w) u := by
    unfold smallIndicator
    split_ifs <;> norm_num
  exact mul_nonneg (nonnegative_prime_weight u) (h.trans (fwd_farey_majorizes hw u))

private theorem fwd_model_nonnegative {X n K w : ℕ} (hX : 480 ≤ X) (hw : 2 ≤ w) :
    0 ≤ fwdModel X n K w := by
  have hLen : X / 6 ≤ 7 * X / 40 := by omega
  refine mul_nonneg ?_ (common_farey_model_nonneg n K w hw)
  unfold forwardWindowMass
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hLen)) (Nat.cast_nonneg _)

private theorem fwd_mark_le_upper {X n K w Z r : ℕ} (hw : 2 ≤ w) :
    (∑ u ∈ forwardSifted X n w Z with r ∣ switchValue u, bvPrimeWeight u) ≤
      ∑ u ∈ (forwardRow X n).filter (fun u => r ∣ switchValue u),
        if Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (5 * u - 2) then
          fwdWeight n K w u else 0 := by
  let U := (forwardRow X n).filter (fun u => r ∣ switchValue u)
  have he : (forwardSifted X n w Z).filter (fun u => r ∣ switchValue u) =
      U.filter (fun u => Chen39CofactorP4Supply.accepts n w u ∧
        Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (5 * u - 2)) := by
    ext u
    simp only [forwardSifted, survivors, U, forwardRow, mem_filter]
    tauto
  rw [he, sum_filter]
  apply sum_le_sum
  intro u _
  by_cases hLarge : Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (5 * u - 2)
  · by_cases hSmall : Chen39CofactorP4Supply.accepts n w u
    · have hUp := fwd_farey_majorizes (n := n) (K := K) hw u
      simp only [smallIndicator, hSmall, ite_true] at hUp
      rw [ite_eq_left ⟨hSmall, hLarge⟩, ite_eq_left hLarge, fwdWeight]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hUp (nonnegative_prime_weight u)
    · rw [ite_eq_right (fun h => hSmall h.1), ite_eq_left hLarge]
      exact fwd_prime_weight_nonnegative hw u
  · rw [ite_eq_right (fun h => hLarge h.2), ite_eq_right hLarge]

private theorem marked_density_sum_le_four :
    ∀ᶠ X : ℕ in atTop, (∑ r ∈ lowPrimes (markCut X) (markUpper X), progressionDensity r) ≤ 4 := by
  have hm := Chen39P2MarkedPrimeLimit.eventually_weighted_marked_reciprocal_le
    (a := 91 / 1000) (b := 1 / 3) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
  filter_upwards [hm] with X hX
  have he : (∫ h in (91 / 1000 : ℝ)..1 / 3, 1 / h) = Real.log ((1 / 3) / (91 / 1000)) :=
    integral_one_div_of_pos (by norm_num : (0 : ℝ) < 91 / 1000) (by norm_num)
  rw [he] at hX
  have hLog := Real.log_le_sub_one_of_pos (by norm_num : 0 < ((1 / 3) / (91 / 1000) : ℝ))
  refine le_trans ?_ (hX.trans (by linarith only [hLog]))
  apply le_of_eq
  apply sum_congr rfl
  intro r hr
  exact progressionDensity_prime (mem_filter.mp hr).2

theorem amp_eq : suzukiLowerSieveAmplitude = 2 * Real.exp Real.eulerMascheroniConstant :=
  suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract

/-- The remaining observed terms are one basic AP remainder, the full
small-prime gap, and one sum of marked AP remainders. -/
theorem forward_net_ge_observed_main (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X, ∀ K w : ℕ, 8 ≤ w → w ≤ X / 6 →
      let V := bandDensity w (markCut X)
      ((53 / 1000 * suzukiLowerSieveAmplitude - 3 * δ) * (fwdModel X n K w * V) -
        fwdBasicError X n K w - fwdGap X n K w - fwdMarkedErrors X n K w / 2) /
        Real.log (X : ℝ) ≤ forwardNet X n w (markCut X) (markUpper X) := by
  obtain ⟨z₀, hLower⟩ := cofactor_hybrid_lower_four hδ
  obtain ⟨D₀, hUpper⟩ := cofactor_upper_by_depth hδ
  have hZG := (tendsto_rpow_atTop (show 0 < (91 / 1000 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hZbig : ∀ᶠ X : ℕ in atTop, max 2 z₀ ≤ markCut X :=
    (tendsto_nat_ceil_atTop.comp hZG).eventually_ge_atTop _
  filter_upwards [hZbig, eventually_marked_level_ge D₀, marked_density_sum_le_four,
    Chen39P2MarkedCapApplied.eventually_normalized_marked_main_lt,
    eventually_ge_atTop (480 : ℕ)] with X hZ hD hDs hCap hX n hn K w hw hwX
  let Z := markCut X
  let Y := markUpper X
  let marks := lowPrimes Z Y
  let M := fwdModel X n K w
  let V := bandDensity w Z
  let S := forwardSifted X n w Z
  let markSum := ∑ r ∈ marks, ∑ u ∈ S with r ∣ switchValue u, bvPrimeWeight u
  let baseSum := ∑ u ∈ S, bvPrimeWeight u
  let L := Real.log (X : ℝ)
  have hX₁ : 1 < X := by omega
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hX₁)
  have hw₂ : 2 ≤ w := by omega
  have hV : 0 ≤ V := (bandDensity_pos w Z).le
  have hM : 0 ≤ M := fwd_model_nonnegative hX hw₂
  have hAmp : 0 < suzukiLowerSieveAmplitude := by rw [amp_eq]; positivity
  have hBase : M * ((suzukiLowerSieveAmplitude * (1098 / 4000) - δ) * V) -
      fwdBasicError X n K w - fwdGap X n K w ≤ baseSum :=
    hLower Z ((le_max_right ..).trans hZ) w (forwardRow X n) bvPrimeWeight
      (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w) M
      nonnegative_prime_weight (fwd_farey_majorizes hw₂) hM
  have hEach (r : ℕ) (hr : r ∈ marks) :
      (∑ u ∈ S with r ∣ switchValue u, bvPrimeWeight u) ≤
        (M * progressionDensity r) * ((suzukiContinuousUpperFactor (markDepth X r) + δ) * V) +
        error w Z (markLevel X r) ((forwardRow X n).filter (fun u => r ∣ switchValue u))
          (fwdWeight n K w) (M * progressionDensity r) := by
    obtain ⟨hr₁, hrP⟩ := mem_filter.mp hr
    obtain ⟨hrz, hry⟩ := mem_Ico.mp hr₁
    obtain ⟨hLo, hHi, hLevel, hRoot, _⟩ := marked_integer_level X r hX₁ hrz hry
    have hrNonneg : 0 ≤ progressionDensity r := by
      rw [progressionDensity_prime hrP]
      have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hrP.two_le
      exact div_nonneg (by norm_num) (by linarith)
    exact (fwd_mark_le_upper hw₂).trans (hUpper (markLevel X r) (hD r hrz hry)
      (markDepth X r) hLo hHi w Z ((le_max_left ..).trans hZ) hLevel hRoot.symm
      ((forwardRow X n).filter (fun u => r ∣ switchValue u)) (fwdWeight n K w)
      (M * progressionDensity r) (fwd_prime_weight_nonnegative hw₂) (mul_nonneg hM hrNonneg))
  have hCoeff : (∑ r ∈ marks, progressionDensity r * (suzukiContinuousUpperFactor (markDepth X r) + δ)) ≤
      suzukiLowerSieveAmplitude * (443 / 1000) + 4 * δ := by
    simp_rw [mul_add]
    rw [sum_add_distrib, ← sum_mul]
    have hf : (∑ r ∈ marks, progressionDensity r * suzukiContinuousUpperFactor (markDepth X r)) =
        suzukiLowerSieveAmplitude *
        ∑ r ∈ marks, Chen39P2MarkedCapApplied.normalizedUpper (markDepth X r) / ((r : ℝ) - 1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [progressionDensity_prime (mem_filter.mp hr).2, Chen39P2MarkedCapApplied.normalizedUpper]
      calc
        _ = suzukiContinuousUpperFactor (markDepth X r) / ((r : ℝ) - 1) := by ring
        _ = _ := by rw [← mul_div_assoc, mul_div_cancel₀ _ hAmp.ne']
    rw [hf]
    exact add_le_add (mul_le_mul_of_nonneg_left hCap.le hAmp.le)
      (mul_le_mul_of_nonneg_right hDs hδ.le)
  have hMarks : markSum ≤ (M * V) * (suzukiLowerSieveAmplitude * (443 / 1000) + 4 * δ) +
      fwdMarkedErrors X n K w := by
    refine (sum_le_sum hEach).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ le_rfl
    calc
      _ = (M * V) * ∑ r ∈ marks, progressionDensity r * (suzukiContinuousUpperFactor (markDepth X r) + δ) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hM hV)
  have hNetEq : forwardNet X n w Z Y = (baseSum - markSum / 2) / L := by
    dsimp only [forwardNet, markedTotal]
    rw [forward_base_eq_scaled_sieve hX hn hwX]
    simp_rw [forward_mark_eq_scaled_sieve hX hn hwX]
    rw [← sum_div]
    dsimp only [baseSum, markSum, L, S, marks]
    ring
  rw [hNetEq]
  apply div_le_div_of_nonneg_right _ hL.le
  linarith only [hBase, hMarks]

#print axioms fwd_farey_majorizes
#print axioms forward_net_ge_observed_main

end Chen39P2ForwardObserved
