import Chen39PrimeQEarlyBand
import Chen39PrimeQForwardSupport

/-! A same-point positive Chen weight after excluding actual early marks. -/

set_option autoImplicit false

namespace Chen39PrimeQEarlyBandP2

open Finset Filter GoldbachRoughFifth ChenSquareSample.BrunCut
open Chen39PrimeQForwardP2 Chen39PrimeQForwardPositive Chen39PrimeQForwardCrop
open Chen39PrimeQForwardObserved Chen39PrimeQForwardSupport Chen39PrimeQReverseNormalize
open Chen39PrimeQEarlyBand Chen39P2MarkerIntegerLevel Chen39P2MarkedPrimeLimit
open Chen39ReverseFareyBrun Chen39CofactorCommonDensity
open Chen39TripleSwitchBV (lowPrimes)
open ChenSquareSample.ChenMinor (powerFloor)
open QuantRowsToJoint39OneSideP2 (cubeMarks SwitchedTriple)
open scoped Classical Topology

noncomputable section

open private Chen39P2ForwardNetComplete.shared_window_cut from Chen39P2ForwardNetComplete

def prunedP2 (K X n : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (candidates K X n).filter (fun q => (q+6).primeFactorsList.length≤2 ∧ ¬hasMark R q)

theorem pruned_p2_shape {K X n : ℕ} {R : Finset ℕ} {q : ℕ}
    (hX : 480≤X) (hw : 2 ≤ sharedCut K X) (hwX : sharedCut K X ≤ X/6)
    (hn : n∈ChenPowerRows.window X) (hq : q∈prunedP2 K X n R) :
    anchored K X n q ∧ Squarefree (q+6) ∧ (q+6).primeFactorsList.length≤2 ∧ ¬hasMark R q := by
  obtain ⟨hF,hΩ,hNo⟩ := mem_filter.mp hq
  obtain ⟨hA,hSq⟩ := anchored_candidates hX hw hwX hn hF
  exact ⟨hA,hSq,hΩ,hNo⟩

/-- An excluded point has at least one of the original Chen marks. Its
contribution to the old forward-minus-reverse sum is at most half of log q. -/
theorem switched_net_le_pruned {K X n : ℕ} {R : Finset ℕ} (hX : 480≤X)
    (hw : 2 ≤ sharedCut K X) (hwX : sharedCut K X ≤ X/6) (hn : n∈ChenPowerRows.window X)
    (hR : R ⊆ lowPrimes (markCut X) (markUpper X)) :
    (∑ q ∈ candidates K X n, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2)) -
        (∑ q ∈ candidates K X n with SwitchedTriple X (q+6), Real.log q)/2 ≤
      (∑ q ∈ prunedP2 K X n R, Real.log q) +
        (∑ q ∈ candidates K X n with hasMark R q, Real.log q)/2 := by
  unfold prunedP2
  rw [sum_filter,sum_div,←sum_sub_distrib,sum_filter,sum_filter,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  obtain ⟨hAnchor,hsf⟩ := anchored_candidates hX hw hwX hn hq
  obtain ⟨hWin,hQP,_,_,_,_,_,_,_,hHigh⟩ := hAnchor
  have hI := (mem_Ioc.mp hWin).2
  have hqX : q+6≤X := by
    change q≤7*(5*X)/40 at hI
    omega
  have hlog : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hQP.one_lt.le)
  by_cases hMark : hasMark R q
  · have hcard : 1 ≤ (cubeMarks X (q+6)).card := by
      obtain ⟨r,hr,hd⟩ := hMark
      have hrM : r∈rowMarks X q := mem_filter.mpr ⟨hR hr,hd⟩
      rw [row_marks_eq_cube_marks hHigh (mem_filter.mp hq).2.1] at hrM
      exact Finset.card_pos.mpr ⟨r,hrM⟩
    have hcard' : (1:ℝ) ≤ (cubeMarks X (q+6)).card := by exact_mod_cast hcard
    have hCoeff : 1-((cubeMarks X (q+6)).card:ℝ)/2 ≤ 1/2 := by linarith only [hcard']
    have hs : 0 ≤ if SwitchedTriple X (q+6) then Real.log (q:ℝ) else 0 := by
      split_ifs <;> first | exact hlog | norm_num
    have hNoP : ¬((q+6).primeFactorsList.length≤2 ∧ ¬hasMark R q) := fun h => h.2 hMark
    rw [ite_eq_right hNoP,ite_eq_left hMark,zero_add]
    calc
      _ ≤ Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) :=
        sub_le_self _ (div_nonneg hs (by norm_num))
      _ ≤ _ := (mul_le_mul_of_nonneg_left hCoeff hlog).trans_eq (by ring)
  · have hf := mul_le_mul_of_nonneg_left
      (Chen39CofactorParityP2.switch_weight_le_indicator hqX hsf) hlog
    by_cases hT : SwitchedTriple X (q+6) <;>
      by_cases hP : (q+6).primeFactorsList.length≤2 <;>
      simp only [hT,hP,hMark,not_false_eq_true,and_true,ite_true,ite_false] at hf ⊢ <;>
      linarith only [hf]

set_option maxHeartbeats 2700000 in
/-- The exponent cap on a set of removed labels is specified on the prime
factor variable. Each target may use any such set in this raw count. -/
theorem relative_pruned_p2 :
    ∃ (K : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ R : Finset ℕ,
      R ⊆ earlyPrimes X → (∑ r ∈ R, progressionDensity r) ≤ 1/80 →
      ∀ n ∈ ChenPowerRows.window X,
        c*(X:ℝ)*commonDensity n (sharedCut K X) ≤ ((prunedP2 K X n R).card:ℝ) ∧
        ∀ q ∈ prunedP2 K X n R, anchored K X n q ∧ Squarefree (q+6) ∧
          (q+6).primeFactorsList.length≤2 ∧ ¬hasMark R q := by
  obtain ⟨K,hForward⟩ := exists_forward_net_lower
  obtain ⟨cM,hcM,hM⟩ := main_unit_ge_common_density K
  obtain ⟨cV,hcV,hV⟩ := commonDensity_inverse_log_lower
  let G := Real.exp Real.eulerMascheroniConstant
  let ε := G*cM*cV/10000
  have hε : 0<ε := by dsimp [ε,G]; positivity
  let c := (5/10000:ℝ)*G*cM
  refine ⟨K,c,by dsimp [c,G]; positivity,?_⟩
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hForward,hM,normalized_pointwise_debit K hε,eventually_crop_loss hε,
    eventually_early_mark_log_fee K hε,shared_cut_eventually K,cutoff_le_scale K,
    hLg.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (480:ℕ)] with
    X hForward hM hReverse hCrop hFee hw hwXX hLog hX R hR hRsum n hn
  let L := Real.log (X:ℝ)
  let P := mainUnit K X n
  let F := candidates K X n
  let E := ε*(X:ℝ)/L^5
  have hw2 : 2 ≤ sharedCut K X := by omega
  have hwX := Chen39P2ForwardNetComplete.shared_window_cut hX hw.2.1
  have hL : 0<L := zero_lt_one.trans_le hLog
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hPA : cM*cV*(X:ℝ)/L^5 ≤ P := by
    have hD := hV X n (sharedCut K X) (by omega) hwXX hLog
    calc
      _ = (cM*(X:ℝ)*L)*(cV/L^6) := by field_simp [hL.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans (hM n)
  have hP0 : 0≤G*P := mul_nonneg (Real.exp_pos _).le ((by positivity : 0≤cM*cV*(X:ℝ)/L^5).trans hPA)
  have hErr : (5/2:ℝ)*E ≤ (25/100000:ℝ)*G*P := by
    calc
      _ = (25/100000:ℝ)*G*(cM*cV*(X:ℝ)/L^5) := by dsimp only [ε,E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPA (by dsimp only [G]; positivity)
  have hFor := hForward n
  have hCropF := finite_crop K X n hX hw2 hwX hCrop.2.1 hCrop.1 hn
  have hRev := hReverse n F (fun q hq => (anchored_candidates hX hw2 hwX hn hq).1)
  have hPoint := switched_net_le_pruned hX hw2 hwX hn (hR.trans (early_subset_marks hX₁))
  have hMarked := hFee n F R (filter_subset ..) hR hRsum
  have hRaw : (1055/10000:ℝ)*G*P - E ≤
      ∑ q ∈ F, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) :=
    (sub_le_sub hFor hCrop.2.2).trans hCropF
  have hMass : (5/10000:ℝ)*G*P ≤ ∑ q ∈ prunedP2 K X n R, Real.log q := by
    have hShaved := sub_le_sub (sub_le_sub hRaw hRev)
      (div_le_div_of_nonneg_right hMarked (by norm_num : 0≤(2:ℝ)))
    have hP := (sub_le_iff_le_add).mpr hPoint
    have hGt : (5/10000:ℝ)*G*P ≤ ((1055/10000:ℝ)*G*P - E) -
        ((101/1000:ℝ)*G*P + E) - (((72/10000:ℝ)*G*P + E)/2) := by
      ring_nf at hErr hP0 ⊢
      linarith only [hErr,hP0]
    exact hGt.trans (hShaved.trans hP)
  have hUpper : (∑ q ∈ prunedP2 K X n R, Real.log q) ≤ L*((prunedP2 K X n R).card:ℝ) := by
    calc
      _ ≤ ∑ _q ∈ prunedP2 K X n R, L := by
        apply sum_le_sum
        intro q hq
        have hA := (pruned_p2_shape hX hw2 hwX hn hq).1
        have hI := (mem_Ioc.mp hA.1).2
        change q≤7*(5*X)/40 at hI
        exact Real.log_le_log (by exact_mod_cast hA.2.1.pos)
          (by exact_mod_cast (show q≤X by omega))
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨?_,fun q hq => pruned_p2_shape hX hw2 hwX hn hq⟩
  apply le_of_mul_le_mul_left ?_ hL
  calc
    _ = ((5/10000:ℝ)*G)*(cM*(X:ℝ)*L*commonDensity n (sharedCut K X)) := by
      dsimp only [c]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hM n) (by dsimp only [G]; positivity)).trans
      (hMass.trans hUpper)

private theorem upper_endpoint_ne_prime (X p : ℕ) (hp : p.Prime) :
    (X:ℝ)^(921/10000:ℝ) ≠ (p:ℝ) := by
  intro h
  have hReal : (X:ℝ)^(921:ℕ)=(p:ℝ)^(10000:ℕ) := by
    rw [← h,← Real.rpow_mul_natCast (Nat.cast_nonneg X),
      show (921/10000:ℝ)*((10000:ℕ):ℝ)=((921:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hNat : X^921=p^10000 := by exact_mod_cast hReal
  have hf := congrArg (fun k : ℕ => k.factorization p) hNat
  change (X^921).factorization p=(p^10000).factorization p at hf
  rw [Nat.factorization_pow X 921,Nat.factorization_pow_self hp,Finsupp.smul_apply,smul_eq_mul] at hf
  omega

theorem clean_improved {X q : ℕ} (hClean : Clean (powerFloor X (91/1000)) (q+6))
    (hNo : ¬hasMark (excisedPrimes X) q) :
    Clean (powerFloor X (921/10000)) (q+6) := by
  intro r hr hd
  obtain ⟨hrU,hrP⟩ := Nat.mem_primesLE.mp hr
  have hu : (r:ℝ) ≤ (X:ℝ)^(921/10000:ℝ) := (Nat.le_floor_iff (by positivity)).mp hrU
  have hl : (X:ℝ)^(91/1000:ℝ) < r := by
    by_contra! h
    exact hClean r (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hrP⟩) hd
  exact hNo ⟨r,mem_markedBand.mpr ⟨hrP,hl.le,hu.lt_of_ne (upper_endpoint_ne_prime X r hrP).symm⟩,hd⟩

theorem relative_improved_p2 :
    ∃ (K : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
      c*(X:ℝ)*commonDensity n (sharedCut K X) ≤
        ((prunedP2 K X n (excisedPrimes X)).card:ℝ) ∧
      ∀ q ∈ prunedP2 K X n (excisedPrimes X), anchored K X n q ∧ Squarefree (q+6) ∧
        (q+6).primeFactorsList.length≤2 ∧ Clean (powerFloor X (921/10000)) (q+6) := by
  obtain ⟨K,c,hc,hh⟩ := relative_pruned_p2
  refine ⟨K,c,hc,?_⟩
  filter_upwards [hh,eventually_excised_density,eventually_ge_atTop (1:ℕ)] with X hh hD hX n hn
  have hX' : (1:ℝ)≤X := by exact_mod_cast hX
  obtain ⟨hCount,hShape⟩ := hh (excisedPrimes X) (excised_subset_early hX') hD n hn
  refine ⟨hCount,?_⟩
  intro q hq
  obtain ⟨hA,hS,hP,hNo⟩ := hShape q hq
  have hHigh := hA.2.2.2.2.2.2.2.2.2
  exact ⟨hA,hS,hP,clean_improved hHigh hNo⟩

end

end Chen39PrimeQEarlyBandP2

#print axioms Chen39PrimeQEarlyBandP2.switched_net_le_pruned
#print axioms Chen39PrimeQEarlyBandP2.relative_pruned_p2
#print axioms Chen39PrimeQEarlyBandP2.relative_improved_p2

