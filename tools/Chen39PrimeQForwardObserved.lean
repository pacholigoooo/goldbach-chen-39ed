import Chen39PrimeQForwardBasic
import Chen39PrimeQForwardSieve
import Chen39P2ForwardObserved

/-! The true-prime carrier with its literal observed errors. -/

set_option autoImplicit false

namespace Chen39PrimeQForwardObserved

open Finset Filter GoldbachRoughFifth FareyBrun ErdosStraus.BrunHooley
open Chen39CofactorBrunWeights Chen39LinearSieveAudit
open Chen39CofactorP4Hybrid (smallIndicator smallGap bandDensity)
open Chen39TripleSwitchBV (lowPrimes)
open Chen39ReverseFareyBrun Chen39CofactorP3Mertens
open Chen39PrimeQForwardMarked Chen39PrimeQForwardSieve Chen39PrimeQForwardBasic
open Chen39PrimeQForwardRemainders (lowRoots)
open Chen39P2MarkerIntegerLevel
open Chen39P2ForwardObserved (amp_eq)
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Classical Topology Interval

noncomputable section

def fwdModel (X n K w : ℕ) : ℝ := windowMass X * forwardFareyModel n K w

def fwdWeight (n K w q : ℕ) : ℝ := bvPrimeWeight q * fwdFareyWeight n K w q

def fwdBasicError (X n K w : ℕ) : ℝ :=
  bandError w (markCut X) (markCut X ^ 4) (forwardRow X n) (fwdWeight n K w) (fwdModel X n K w)

def fwdGap (X n K w : ℕ) : ℝ :=
  smallGap (forwardRow X n) bvPrimeWeight (fwdFareyWeight n K w) (accepts n w)

def forwardSifted (X n w Z : ℕ) : Finset ℕ := survivors w Z (forwardRow X n) (accepts n w)

def forwardNet (X n w Z Y : ℕ) : ℝ :=
  let S := forwardSifted X n w Z
  (∑ q ∈ S, bvPrimeWeight q) -
    (∑ r ∈ lowPrimes Z Y, ∑ q ∈ S with r ∣ q+6, bvPrimeWeight q) / 2


set_option maxHeartbeats 1000000 in
theorem fwd_farey_majorizes {n K w : ℕ} (hw : 2 ≤ w) (u : ℕ) :
    smallIndicator (accepts n w) u ≤ fwdFareyWeight n K w u := by
  let hit (p : ℕ) : Prop := (u : ZMod p) ∈ lowRoots n p
  let upper := FareyBrun.box (fareyBlocks w)
    (fun p => @ite ℝ (hit p) (Classical.propDecidable (hit p)) 1 0) (evenRank K w)
  have hCover : univ.biUnion (fareyBlocks w) = FareyBrun.good 210 w := block_cover 210 w hw
  have hGood : (∀ j p, p ∈ fareyBlocks w j → ¬ hit p) ↔ accepts n w u := by
    unfold accepts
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

theorem nonnegative_prime_weight (u : ℕ) : 0 ≤ bvPrimeWeight u := by
  unfold bvPrimeWeight
  split_ifs <;> positivity

private theorem fwd_prime_weight_nonnegative {n K w : ℕ} (hw : 2 ≤ w) (u : ℕ) :
    0 ≤ fwdWeight n K w u := by
  have h : 0 ≤ smallIndicator (accepts n w) u := by
    unfold smallIndicator
    split_ifs <;> norm_num
  exact mul_nonneg (nonnegative_prime_weight u) (h.trans (fwd_farey_majorizes hw u))

theorem fwd_model_nonnegative {X n K w : ℕ} (hX : 480 ≤ X) (hw : 2 ≤ w) :
    0 ≤ fwdModel X n K w := by
  have hLen : (5 * X) / 6 ≤ 7 * (5*X) / 40 := by omega
  refine mul_nonneg ?_ (common_farey_model_nonneg n K w hw)
  unfold windowMass
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hLen)) (Nat.cast_nonneg _)

private theorem fwd_mark_le_upper {X n K w Z r : ℕ} (hw : 2 ≤ w) :
    (∑ u ∈ forwardSifted X n w Z with r ∣ (u+6), bvPrimeWeight u) ≤
      ∑ u ∈ (forwardRow X n).filter (fun u => r ∣ (u+6)),
        if Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (u+6) then
          fwdWeight n K w u else 0 := by
  let U := (forwardRow X n).filter (fun u => r ∣ (u+6))
  have he : (forwardSifted X n w Z).filter (fun u => r ∣ (u+6)) =
      U.filter (fun u => accepts n w u ∧
        Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (u+6)) := by
    ext u
    simp only [forwardSifted, survivors, U, forwardRow, mem_filter]
    tauto
  rw [he, sum_filter]
  apply sum_le_sum
  intro u _
  by_cases hLarge : Nat.Coprime (Chen39LinearSieveAudit.bandProduct w Z) (u+6)
  · by_cases hSmall : accepts n w u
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

/-- The remaining observed terms are one basic AP remainder, the full
small-prime gap, and one sum of marked AP remainders. -/
theorem forward_net_ge_observed_main (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n K w : ℕ, 2 ≤ w →
      let V := bandDensity w (markCut X)
      (53 / 1000 * suzukiLowerSieveAmplitude - 3 * δ) * (fwdModel X n K w * V) -
        fwdBasicError X n K w - fwdGap X n K w -
        markedRowError X n K w (markCut X) (markUpper X) (markLevel X) / 2 ≤
          forwardNet X n w (markCut X) (markUpper X) := by
  obtain ⟨z₀, hLower⟩ := shifted_hybrid_lower_four hδ
  obtain ⟨D₀, hUpper⟩ := shifted_upper_by_depth hδ
  have hZG := (tendsto_rpow_atTop (show 0 < (91 / 1000 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hZbig : ∀ᶠ X : ℕ in atTop, max 2 z₀ ≤ markCut X :=
    (tendsto_nat_ceil_atTop.comp hZG).eventually_ge_atTop _
  filter_upwards [hZbig, eventually_marked_level_ge D₀, marked_density_sum_le_four,
    Chen39P2MarkedCapApplied.eventually_normalized_marked_main_lt,
    eventually_ge_atTop (480 : ℕ)] with X hZ hD hDs hCap hX n K w hw
  let Z := markCut X
  let Y := markUpper X
  let marks := lowPrimes Z Y
  let M := fwdModel X n K w
  let V := bandDensity w Z
  let S := forwardSifted X n w Z
  let markSum := ∑ r ∈ marks, ∑ u ∈ S with r ∣ (u+6), bvPrimeWeight u
  let baseSum := ∑ u ∈ S, bvPrimeWeight u
  have hX₁ : 1 < X := by omega
  have hV : 0 ≤ V := (bandDensity_pos w Z).le
  have hM : 0 ≤ M := fwd_model_nonnegative hX hw
  have hAmp : 0 < suzukiLowerSieveAmplitude := by rw [amp_eq]; positivity
  have hBase : M * ((suzukiLowerSieveAmplitude * (1098 / 4000) - δ) * V) -
      fwdBasicError X n K w - fwdGap X n K w ≤ baseSum :=
    hLower Z ((le_max_right ..).trans hZ) w (forwardRow X n) bvPrimeWeight
      (fwdFareyWeight n K w) (accepts n w) M
      nonnegative_prime_weight (fwd_farey_majorizes hw) hM
  have hEach (r : ℕ) (hr : r ∈ marks) :
      (∑ u ∈ S with r ∣ (u+6), bvPrimeWeight u) ≤
        (M * progressionDensity r) * ((suzukiContinuousUpperFactor (markDepth X r) + δ) * V) +
        bandError w Z (markLevel X r) ((forwardRow X n).filter (fun u => r ∣ (u+6)))
          (fwdWeight n K w) (M * progressionDensity r) := by
    obtain ⟨hr₁, hrP⟩ := mem_filter.mp hr
    obtain ⟨hrz, hry⟩ := mem_Ico.mp hr₁
    obtain ⟨hLo, hHi, hLevel, hRoot, _⟩ := marked_integer_level X r hX₁ hrz hry
    have hrNonneg : 0 ≤ progressionDensity r := by
      rw [progressionDensity_prime hrP]
      have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hrP.two_le
      exact div_nonneg (by norm_num) (by linarith)
    exact (fwd_mark_le_upper hw).trans (hUpper (markLevel X r) (hD r hrz hry)
      (markDepth X r) hLo hHi w Z ((le_max_left ..).trans hZ) hLevel hRoot.symm
      ((forwardRow X n).filter (fun u => r ∣ (u+6))) (fwdWeight n K w)
      (M * progressionDensity r) (fwd_prime_weight_nonnegative hw) (mul_nonneg hM hrNonneg))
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
      markedRowError X n K w Z Y (markLevel X) := by
    refine (sum_le_sum hEach).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ le_rfl
    calc
      _ = (M * V) * ∑ r ∈ marks, progressionDensity r * (suzukiContinuousUpperFactor (markDepth X r) + δ) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hM hV)
  change _ ≤ baseSum - markSum / 2
  linarith only [hBase, hMarks]

end

end Chen39PrimeQForwardObserved

#print axioms Chen39PrimeQForwardObserved.forward_net_ge_observed_main
