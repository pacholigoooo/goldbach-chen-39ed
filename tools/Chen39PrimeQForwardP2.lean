import Chen39PrimeQForwardPositive
import Chen39PrimeQForwardCrop

/-! The positive forward true-prime weight after deducting the paid reverse
term. The squarefree P₂ witnesses stay on the original wheel and window.
-/

set_option autoImplicit false

namespace Chen39PrimeQForwardP2

open Finset Filter
open Chen39PrimeQForwardPositive Chen39PrimeQForwardCrop Chen39PrimeQForwardObserved
open Chen39PrimeQReverseNormalize
open Chen39ReverseFareyBrun Chen39CofactorCommonDensity
open Chen39P2MarkerIntegerLevel
open ChenSquareSample.ChenMinor (powerFloor)
open QuantRowsToJoint39OneSideP2 (cubeMarks SwitchedTriple)
open scoped Classical Topology

noncomputable section

open private Chen39P2ForwardNetComplete.shared_window_cut from Chen39P2ForwardNetComplete

theorem eventually_crop_loss {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, 0 < markUpper X ∧ 0 < powerFloor X (91/1000) ∧
      Real.log X * (((X+6:ℕ):ℝ) / (markUpper X:ℝ) + ((X+6:ℕ):ℝ) / (powerFloor X (91/1000):ℝ)) ≤
        ε*(X:ℝ)/Real.log X^5 := by
  let a := (91/1000:ℝ)
  have ha : 0<a := by norm_num [a]
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hPow := ((tendsto_rpow_atTop ha).comp hNat).eventually_ge_atTop (2:ℝ)
  have hLittle := hNat.eventually ((isLittleO_log_rpow_rpow_atTop (6:ℝ) ha).bound
    (show 0<ε/6 by positivity))
  filter_upwards [hPow,hLittle,eventually_ge_atTop (6:ℕ)] with X hPow hLittle hX
  let R := powerFloor X a
  let Y := markUpper X
  let T := (X:ℝ)^a
  let L := Real.log (X:ℝ)
  have hT : 2≤T := hPow
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hR : T/2 ≤ (R:ℝ) := by
    have h : T<(R:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hT,h]
  have hY : T≤(Y:ℝ) := (Real.rpow_le_rpow_of_exponent_le hX₁
    (show a≤1/3 by norm_num [a])).trans (Nat.le_ceil _)
  have hRpos : 0<(R:ℝ) := (show 0<T/2 by linarith only [hT]).trans_le hR
  have hYpos : 0<(Y:ℝ) := (show 0<T by linarith only [hT]).trans_le hY
  have hTpos : 0<T := by linarith only [hT]
  refine ⟨by exact_mod_cast hYpos,by exact_mod_cast hRpos,?_⟩
  have hNum : ((X+6:ℕ):ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (show X+6≤2*X by omega)
  have hStep : L * (((X+6:ℕ):ℝ)/(Y:ℝ)+((X+6:ℕ):ℝ)/(R:ℝ)) ≤ 6*(X:ℝ)*L/T := by
    calc
      _ ≤ L*(2*(X:ℝ)/T + 2*(X:ℝ)/(T/2)) := mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div₀ (by positivity) hNum hTpos hY)
          (div_le_div₀ (by positivity) hNum (by positivity) hR)) hL.le
      _ = _ := by ring
  have hLt : L^6 ≤ (ε/6)*T := by
    change ‖L^(6:ℝ)‖ ≤ (ε/6)*‖T‖ at hLittle
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),Real.norm_of_nonneg hTpos.le,
      show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast] at hLittle
    exact hLittle
  refine hStep.trans ?_
  apply (div_le_div_iff₀ hTpos (pow_pos hL 5)).mpr
  calc
    _ = 6*(X:ℝ)*L^6 := by ring
    _ ≤ 6*(X:ℝ)*((ε/6)*T) := mul_le_mul_of_nonneg_left hLt (by positivity)
    _ = _ := by ring

def p2Candidates (K X n : ℕ) : Finset ℕ :=
  (candidates K X n).filter (fun q => (q+6).primeFactorsList.length≤2)

/-- Pointwise original Chen switch, evaluated on the exact finite candidate pool. -/
theorem switched_net_le_p2 {K X n : ℕ} (hX : 480≤X)
    (hw : 2 ≤ sharedCut K X) (hwX : sharedCut K X ≤ X/6) (hn : n∈ChenPowerRows.window X) :
    (∑ q ∈ candidates K X n, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2)) -
        (∑ q ∈ candidates K X n with SwitchedTriple X (q+6), Real.log q)/2 ≤
      ∑ q ∈ p2Candidates K X n, Real.log q := by
  unfold p2Candidates
  rw [sum_filter,sum_div,←sum_sub_distrib,sum_filter]
  apply sum_le_sum
  intro q hq
  obtain ⟨hAnchor,hsf⟩ := anchored_candidates hX hw hwX hn hq
  have hI := (mem_Ioc.mp hAnchor.1).2
  have hqX : q+6≤X := by
    change q≤7*(5*X)/40 at hI
    omega
  have hlog : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hAnchor.2.1.one_lt.le)
  have hf := mul_le_mul_of_nonneg_left (Chen39CofactorParityP2.switch_weight_le_indicator hqX hsf) hlog
  by_cases hT : SwitchedTriple X (q+6) <;>
    by_cases hP : (q+6).primeFactorsList.length≤2 <;>
    simp only [hT,hP,ite_true,ite_false] at hf ⊢ <;> linarith only [hf]

/-- True q and squarefree q+6 with at most two factors, at relative order
X times the six-root density, on every sufficiently large physical row. -/
theorem relative_true_prime_q_p2 :
    ∃ (K : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
      c*(X:ℝ)*commonDensity n (sharedCut K X) ≤ ((p2Candidates K X n).card:ℝ) ∧
      ∀ q ∈ p2Candidates K X n, anchored K X n q ∧ Squarefree (q+6) ∧
        (q+6).primeFactorsList.length≤2 := by
  obtain ⟨K,hForward⟩ := exists_forward_net_lower
  obtain ⟨cM,hcM,hM⟩ := main_unit_ge_common_density K
  obtain ⟨cV,hcV,hV⟩ := commonDensity_inverse_log_lower
  let G := Real.exp Real.eulerMascheroniConstant
  let ε := G*cM*cV/2000
  have hε : 0<ε := by dsimp [ε,G]; positivity
  let c := (3/1000:ℝ)*G*cM
  refine ⟨K,c,by dsimp [c,G]; positivity,?_⟩
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hForward,hM,normalized_pointwise_debit K hε,eventually_crop_loss hε,
    shared_cut_eventually K,cutoff_le_scale K,hLg.eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (480:ℕ)] with X hForward hM hReverse hCrop hw hwXX hLog hX n hn
  let L := Real.log (X:ℝ)
  let P := mainUnit K X n
  let F := candidates K X n
  have hw2 : 2 ≤ sharedCut K X := by omega
  have hwX := Chen39P2ForwardNetComplete.shared_window_cut hX hw.2.1
  have hL : 0<L := zero_lt_one.trans_le hLog
  have hPA : cM*cV*(X:ℝ)/L^5 ≤ P := by
    have hD := hV X n (sharedCut K X) (by omega) hwXX hLog
    calc
      _ = (cM*(X:ℝ)*L)*(cV/L^6) := by field_simp [hL.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans (hM n)
  have hP0 : 0≤G*P := mul_nonneg (Real.exp_pos _).le ((by positivity : 0≤cM*cV*(X:ℝ)/L^5).trans hPA)
  have hErr : 2*ε*(X:ℝ)/L^5 ≤ (1/1000:ℝ)*G*P := by
    calc
      _ = (1/1000:ℝ)*G*(cM*cV*(X:ℝ)/L^5) := by dsimp only [ε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPA (by dsimp only [G]; positivity)
  have hFor := hForward n
  have hCropF := finite_crop K X n hX hw2 hwX hCrop.2.1 hCrop.1 hn
  have hRev := hReverse n F (fun q hq => (anchored_candidates hX hw2 hwX hn hq).1)
  have hPoint := switched_net_le_p2 (K:=K) hX hw2 hwX hn
  have hMass : (3/1000:ℝ)*G*P ≤ ∑ q ∈ p2Candidates K X n, Real.log q := by
    let E := ε*(X:ℝ)/L^5
    have hErr' : 2*E ≤ (1/1000:ℝ)*G*P := by
      calc
        _ = 2*ε*(X:ℝ)/L^5 := by dsimp only [E]; ring
        _ ≤ _ := hErr
    have hRaw : (1055/10000:ℝ)*G*P - E ≤
        ∑ q ∈ F, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) :=
      (sub_le_sub hFor hCrop.2.2).trans hCropF
    calc
      _ ≤ ((1055/10000:ℝ)*G*P - E) - ((101/1000:ℝ)*G*P + E) := by
        ring_nf at hErr' hP0 ⊢
        linarith only [hErr',hP0]
      _ ≤ _ := (sub_le_sub hRaw hRev).trans hPoint
  have hUpper : (∑ q ∈ p2Candidates K X n, Real.log q) ≤ L*((p2Candidates K X n).card:ℝ) := by
    calc
      _ ≤ ∑ _q ∈ p2Candidates K X n, L := by
        apply sum_le_sum
        intro q hq
        have hA := (anchored_candidates hX hw2 hwX hn (mem_filter.mp hq).1).1
        have hI := (mem_Ioc.mp hA.1).2
        change q≤7*(5*X)/40 at hI
        exact Real.log_le_log (by exact_mod_cast hA.2.1.pos)
          (by exact_mod_cast (show q≤X by omega))
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  refine ⟨?_,?_⟩
  · apply le_of_mul_le_mul_left ?_ hL
    calc
      _ = ((3/1000:ℝ)*G)*(cM*(X:ℝ)*L*commonDensity n (sharedCut K X)) := by
        dsimp only [c]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hM n) (by dsimp only [G]; positivity)).trans
        (hMass.trans hUpper)
  · intro q hq
    obtain ⟨hF,hP⟩ := mem_filter.mp hq
    exact ⟨(anchored_candidates hX hw2 hwX hn hF).1,(anchored_candidates hX hw2 hwX hn hF).2,hP⟩

end

end Chen39PrimeQForwardP2

#print axioms Chen39PrimeQForwardP2.relative_true_prime_q_p2

