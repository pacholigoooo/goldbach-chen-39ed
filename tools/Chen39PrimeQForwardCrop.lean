import Chen39PrimeQForwardObserved
import Chen39PrimeQForwardSupport

/-! Removing the one possible cube-root endpoint and t-square pollution.
All weights and candidates stay on the literal original q window.
-/

set_option autoImplicit false

namespace Chen39PrimeQForwardCrop

open Finset Filter ChenSquareSample.BrunCut
open Chen39PrimeQForwardSieve (survivors)
open Chen39PrimeQForwardObserved
open Chen39PrimeQForwardSupport
open Chen39PrimeQForwardBasic (accepts)
open Chen39PrimeQForwardMarked (forwardRow)
open Chen39PrimeQReverseNormalize (anchored)
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open Chen39CofactorBVRows (wheelRow)
open GoldbachRoughFifth (bvPrimeWeight)
open Chen39P2MarkerIntegerLevel Chen39ReverseFareyBrun Chen39LinearSieveAudit
open ChenSquareSample.ChenMinor (powerFloor)
open Chen39TripleSwitchBV (lowPrimes)
open ChenSquareTailLarge
open QuantRowsToJoint39OneSideP2 (cubeMarks)
open scoped Classical Topology

noncomputable section

def primeSet (K X n : ℕ) : Finset ℕ :=
  (forwardSifted X n (sharedCut K X) (markCut X)).filter Nat.Prime

def candidates (K X n : ℕ) : Finset ℕ :=
  (primeSet K X n).filter (fun q => ¬markUpper X∣q+6 ∧ Squarefree (q+6))

def netWeight (X q : ℕ) : ℝ := bvPrimeWeight q * (1-((rowMarks X q).card:ℝ)/2)

private theorem forward_net_eq_sum (X n w : ℕ) :
    forwardNet X n w (markCut X) (markUpper X) =
      ∑ q ∈ forwardSifted X n w (markCut X), netWeight X q := by
  let S := forwardSifted X n w (markCut X)
  have hMarks : (∑ r ∈ lowPrimes (markCut X) (markUpper X), ∑ q ∈ S with r∣q+6,
      bvPrimeWeight q) = ∑ q ∈ S, ((rowMarks X q).card:ℝ)*bvPrimeWeight q := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [← sum_filter, sum_const,nsmul_eq_mul]
    rfl
  change (∑ q ∈ S,bvPrimeWeight q) - _/2 = _
  rw [hMarks,sum_div,←sum_sub_distrib]
  exact sum_congr rfl fun q _ => by unfold netWeight; ring

private theorem forward_net_eq_prime_sum (K X n : ℕ) :
    forwardNet X n (sharedCut K X) (markCut X) (markUpper X) =
      ∑ q ∈ primeSet K X n, netWeight X q := by
  rw [forward_net_eq_sum,primeSet,sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.Prime
  · rw [ite_eq_left hq]
  · simp [netWeight,bvPrimeWeight,hq]

theorem true_shape {K X n q : ℕ} (hq : q∈primeSet K X n) :
    q.Prime ∧ q∈primeWindow X ∧ q%1050=rightWheel n ∧
      accepts n (sharedCut K X) q ∧ (bandProduct (sharedCut K X) (markCut X)).Coprime (q+6) := by
  obtain ⟨h,qP⟩ := mem_filter.mp hq
  obtain ⟨h',hAccept,hBand⟩ := mem_filter.mp h
  obtain ⟨hW,hRow⟩ := mem_filter.mp h'
  exact ⟨qP,hW,hRow,hAccept,hBand⟩

theorem anchored_prime_set {K X n q : ℕ} (_hX : 480 ≤ X) (hw : 2 ≤ sharedCut K X)
    (hwX : sharedCut K X≤X/6) (hn : n∈ChenPowerRows.window X) (hq : q∈primeSet K X n) :
    anchored K X n q := by
  obtain ⟨hqP,hqW,hqRow,hAccept,hBand⟩ := true_shape hq
  obtain ⟨hLo,hHi⟩ := mem_Ioc.mp hqW
  obtain ⟨hnW,hnM⟩ := mem_filter.mp hn
  have hnL := (mem_Icc.mp hnW).1
  change (5*X)/6<q at hLo
  change q≤7*(5*X)/40 at hHi
  have hqn : q≤n := by omega
  have hWq : sharedCut K X<q := by omega
  obtain ⟨hqC,hv,ht,hu,hp,hp₂⟩ := low_gates hnM hqn hqRow hqP hWq hAccept
  exact ⟨hqW,hqP,hqRow,hqn,hqC,hv,hu,hp,hp₂,clean_t_of_band ht hBand hw⟩

theorem anchored_candidates {K X n q : ℕ} (hX : 480 ≤ X) (hw : 2 ≤ sharedCut K X)
    (hwX : sharedCut K X≤X/6) (hn : n∈ChenPowerRows.window X) (hq : q∈candidates K X n) :
    anchored K X n q ∧ Squarefree (q+6) :=
  ⟨anchored_prime_set hX hw hwX hn (mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩

theorem finite_crop (K X n : ℕ) (hX : 480 ≤ X) (hw : 2 ≤ sharedCut K X) (hwX : sharedCut K X ≤ X/6)
    (hR : 0 < powerFloor X (91/1000)) (hY : 0 < markUpper X) (hn : n∈ChenPowerRows.window X) :
    forwardNet X n (sharedCut K X) (markCut X) (markUpper X) -
        Real.log X * (((X+6:ℕ):ℝ) / (markUpper X:ℝ) + ((X+6:ℕ):ℝ) / (powerFloor X (91/1000):ℝ)) ≤
      ∑ q ∈ candidates K X n, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) := by
  let P := primeSet K X n
  let F := candidates K X n
  let L := Real.log (X:ℝ)
  let R := powerFloor X (91/1000)
  let Y := markUpper X
  let T := (range (X+1)).filter (fun q => Y∣q+6)
  have hL : 0≤L := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hFP : F ⊆ P := filter_subset ..
  have hqX {q : ℕ} (hq : q∈P) : q≤X := by
    have hh := (mem_Ioc.mp (true_shape hq).2.1).2
    change q≤7*(5*X)/40 at hh
    omega
  have hSub : P \ F ⊆ T∪largeSquareTail X 6 R := by
    intro q hq
    obtain ⟨hqP,hqF⟩ := mem_sdiff.mp hq
    have hRange : q∈range (X+1) := mem_range.mpr (Nat.lt_succ_of_le (hqX hqP))
    by_cases hD : Y∣q+6
    · exact mem_union_left _ (mem_filter.mpr ⟨hRange,hD⟩)
    · have hns : ¬Squarefree (q+6) := fun hh => hqF (mem_filter.mpr ⟨hqP,hD,hh⟩)
      have hEx : ∃ r : ℕ, ∃ _ : r.Prime, r*r∣q+6 := by
        simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_imp, not_not] using hns
      obtain ⟨r,hr,hrD⟩ := hEx
      have ht := (anchored_prime_set hX hw hwX hn hqP).2.2.2.2.2.2.2.2.2
      have hrR : R<r := by
        by_contra! h
        exact ht r (Nat.mem_primesLE.mpr ⟨h,hr⟩) ((dvd_mul_right r r).trans hrD)
      exact mem_union_right _ (mem_filter.mpr ⟨hRange,r,hrR,by rwa [pow_two]⟩)
  have hCard : ((P \ F).card:ℝ) ≤ ((X+6:ℕ):ℝ)/Y+((X+6:ℕ):ℝ)/R := by
    calc
      _ ≤ (T.card:ℝ) + (largeSquareTail X 6 R).card := by
        exact_mod_cast (card_le_card hSub).trans (card_union_le ..)
      _ ≤ _ := by
        apply add_le_add _ (large_square_tail_card_le (by decide) hR)
        refine (Nat.cast_le.mpr (shifted_multiples_card_le X 6 Y (by decide))).trans ?_
        apply (le_div_iff₀ (Nat.cast_pos.mpr hY)).mpr
        exact_mod_cast Nat.div_mul_le_self (X+6) Y
  have hPoint {q : ℕ} (hq : q∈P) : netWeight X q≤L := by
    have hqP := (true_shape hq).1
    have hW : 0≤bvPrimeWeight q := nonnegative_prime_weight q
    have hBound : bvPrimeWeight q ≤ L := by
      rw [bvPrimeWeight,ite_eq_left hqP]
      exact Real.log_le_log (by exact_mod_cast hqP.pos) (by exact_mod_cast hqX hq)
    have hOne : 1-((rowMarks X q).card:ℝ)/2 ≤ 1 :=
      sub_le_self _ (by positivity)
    exact (mul_le_of_le_one_right hW hOne).trans hBound
  have hSum : (∑ q ∈ P\F, netWeight X q) ≤ L*(((X+6:ℕ):ℝ)/Y+((X+6:ℕ):ℝ)/R) := by
    calc
      _ ≤ ∑ _q ∈ P\F, L := sum_le_sum (fun q hq => hPoint (mem_sdiff.mp hq).1)
      _ = L*((P\F).card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCard hL
  have hFsum : (∑ q ∈ F, netWeight X q) =
      ∑ q ∈ F, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hP,hTop,_⟩ := mem_filter.mp hq
    have ht := (anchored_prime_set hX hw hwX hn hP).2.2.2.2.2.2.2.2.2
    rw [netWeight,bvPrimeWeight,ite_eq_left (true_shape hP).1,row_marks_eq_cube_marks ht hTop]
  rw [forward_net_eq_prime_sum,←hFsum]
  have hSplit := sum_sdiff hFP (f:=netWeight X)
  change _ ≤ ∑ q ∈ F, netWeight X q
  change (∑ q ∈ P\F,netWeight X q) + (∑ q ∈ F,netWeight X q) = ∑ q ∈ P,netWeight X q at hSplit
  change (∑ q ∈ P,netWeight X q)-L*(((X+6:ℕ):ℝ)/Y+((X+6:ℕ):ℝ)/R) ≤ _
  linarith only [hSplit,hSum]

end

end Chen39PrimeQForwardCrop

#print axioms Chen39PrimeQForwardCrop.anchored_candidates
#print axioms Chen39PrimeQForwardCrop.finite_crop

