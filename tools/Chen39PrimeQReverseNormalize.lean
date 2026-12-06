import Chen39PrimeQReversePointwise
import Chen39SwitchDensityRatio

/-! Normalize the paid switched debit against the literal forward prime-row main unit. -/

namespace Chen39PrimeQReverseNormalize

open Finset Filter GoldbachRoughFifth ChenSquareSample.BrunCut
open Chen39ReverseFareyBrun Chen39ReverseBlockWeights Chen39CofactorP4Hybrid
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenSquareSample.ChenMinor (powerFloor)
open QuantRowsToJoint39OneSideP2 (SwitchedTriple cubeMarks)
open ChenAllResidueRows (stripFive)
open scoped Classical Topology
noncomputable section

open private Chen39ReverseBlockWeights.large_band_eq from Chen39ReverseBlockWeights

theorem large_density_eq {w S : ℕ} (hw : 7 ≤ w) :
    largeSiftDensity w S = bandDensity w S := by
  have hs := Chen39ReverseBlockWeights.large_band_eq w S
  rw [max_eq_right hw] at hs
  unfold largeSiftDensity bandDensity
  rw [hs]
  apply prod_congr rfl
  intro p hp
  rw [progressionDensity_prime (mem_largePrimes.mp hp).1]

def mainUnit (K X n : ℕ) : ℝ :=
  ((X:ℝ)/24)/(1050:ℕ).totient * forwardFareyModel n K (sharedCut K X) *
    bandDensity (sharedCut K X) ⌈(X:ℝ)^(91/1000:ℝ)⌉₊

def anchored (K X n q : ℕ) : Prop :=
  let w := sharedCut K X
  q ∈ primeWindow X ∧ q.Prime ∧ q%1050=rightWheel n ∧ q≤n ∧
    Clean w q ∧ Clean w (q+2) ∧ Clean w (stripFive (q+8)) ∧
    Clean w (n-q) ∧ Clean w (n-q+2) ∧
    Clean (powerFloor X (91/1000)) (q+6)

/-- A complete unconditional payment for the switched term in the original
pointwise P₂ weight, on any subset of the genuine prime forward row. -/
theorem normalized_pointwise_debit (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ∀ F : Finset ℕ, (∀ q ∈ F, anchored K X n q) →
      (∑ q ∈ F with SwitchedTriple X (q+6), Real.log q)/2 ≤
        (101/1000:ℝ)*Real.exp Real.eulerMascheroniConstant * mainUnit K X n +
          ε*(X:ℝ)/Real.log X^(5:ℕ) := by
  let G := Real.exp Real.eulerMascheroniConstant
  let a : ℝ := 91/1000
  let c : ℝ := 249/1000
  let δ : ℝ := 1/10000
  let η := G/1000
  have hG : 0 < G := Real.exp_pos _
  have hη : 0 < η := div_pos hG (by norm_num)
  have hBound := Chen39PrimeQReversePointwise.pointwise_debit K hε hη
  have hRatio := Chen39SwitchDensityRatio.eventually_bandDensity_le_mul
    (a:=a) (c:=c) (ε:=δ) (by norm_num [a]) (by norm_num [a,c]) (by norm_num [δ])
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hP := (tendsto_rpow_atTop (show 0 < a by norm_num [a])).comp hNat
  have hQ := (tendsto_rpow_atTop (show 0 < c-a by norm_num [a,c])).comp hNat
  have hSmall := hNat.eventually ((isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : 0<(1:ℝ))).bound
    (show 0 < ε/12 by positivity))
  filter_upwards [hBound,hRatio,shared_cut_eventually K,hP.eventually_ge_atTop (3:ℝ),
    hQ.eventually_ge_atTop (2:ℝ),hSmall,eventually_ge_atTop (480:ℕ)]
    with X hBoundX hRatioX hK hP₀ hQ₀ hTail hX
  intro n F hF
  let w := sharedCut K X
  let S := ⌊(X:ℝ)^c⌋₊
  let Z := ⌈(X:ℝ)^a⌉₊
  let L := Real.log (X:ℝ)
  let A := ((X:ℝ)/24)/(1050:ℕ).totient * forwardFareyModel n K w
  change (3:ℝ) ≤ (X:ℝ)^a at hP₀
  change (2:ℝ) ≤ (X:ℝ)^(c-a) at hQ₀
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ := zero_lt_one.trans_le hX₁
  obtain ⟨hw,hwZ,_,_⟩ := hK
  have hwZ' : w < Z := hwZ.trans_le
    (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num [a] : (1/11:ℝ)≤a)))
  have hZF : (X:ℝ)^a ≤ (Z:ℝ) := Nat.le_ceil _
  have hZ₃ : 2<Z := by
    have h : (3:ℝ)≤Z := hP₀.trans hZF
    have hh : 3≤Z := by exact_mod_cast h
    omega
  have hZS : Z≤S := by
    apply Nat.le_floor
    have hCeil : (Z:ℝ) ≤ (X:ℝ)^a+1 :=
      (Nat.ceil_lt_add_one (Real.rpow_nonneg hX₀.le a)).le
    calc
      _ ≤ (X:ℝ)^a+1 := hCeil
      _ ≤ 2*(X:ℝ)^a := by linarith only [hP₀]
      _ ≤ (X:ℝ)^(c-a)*(X:ℝ)^a := mul_le_mul_of_nonneg_right hQ₀ (Real.rpow_nonneg hX₀.le _)
      _ = _ := by rw [← Real.rpow_add hX₀,sub_add_cancel]
  have hDensity : largeSiftDensity w S ≤ (a/c+δ)*bandDensity w Z := by
    rw [large_density_eq hw]
    exact hRatioX w Z S hZ₃ hwZ' hZS le_rfl le_rfl
  have hV : 0 ≤ bandDensity w Z := (Chen39CofactorP3Mertens.bandDensity_pos _ _).le
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (by positivity) (common_farey_model_nonneg n K w (by omega))
  have hTail' : 6*L ≤ (ε/2)*(X:ℝ)/L^5 := by
    have hh : L^6 ≤ (ε/12)*(X:ℝ) := by
      change ‖L^(6:ℝ)‖ ≤ (ε/12)*‖(X:ℝ)^(1:ℝ)‖ at hTail
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hL.le (6:ℝ)),
        Real.rpow_one,abs_of_pos hX₀] at hTail
      rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hTail
      exact hTail
    apply (le_div_iff₀ (pow_pos hL 5)).mpr
    calc
      _ = 6*L^6 := by ring
      _ ≤ 6*((ε/12)*(X:ℝ)) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = _ := by ring
  have hMain : (548263/2000000:ℝ)*A*((G+η)*largeSiftDensity w S) ≤
      (101/1000:ℝ)*G*(A*bandDensity w Z) := by
    calc
      _ ≤ (548263/2000000:ℝ)*A*((G+η)*((a/c+δ)*bandDensity w Z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDensity (add_nonneg hG.le hη.le))
          (mul_nonneg (by norm_num) hA)
      _ = ((548263/2000000:ℝ)*(1+1/1000)*(a/c+δ))*G*(A*bandDensity w Z) := by
        dsimp [η]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num [a,c,δ]) hG.le) (mul_nonneg hA hV)
  have hUpper := hBoundX n F hF
  change (∑ q ∈ F with SwitchedTriple X (q+6), Real.log q)/2 ≤
    L/2*(((548263/1000000:ℝ)/24*(X:ℝ)/L)/(1050:ℕ).totient *
      forwardFareyModel n K w * ((G+η)*largeSiftDensity w S) +
      ε*(X:ℝ)/L^(6:ℝ)+12) at hUpper
  have hRearrange : ((548263/1000000:ℝ)/24*(X:ℝ)/L)/(1050:ℕ).totient *
      forwardFareyModel n K w = (548263/1000000:ℝ)*A/L := by
    dsimp [A]
    ring
  rw [hRearrange,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hUpper
  calc
    _ ≤ _ := hUpper
    _ = (548263/2000000:ℝ)*A*((G+η)*largeSiftDensity w S) +
      (ε/2)*(X:ℝ)/L^5 + 6*L := by
      field_simp [hL.ne']
      ring
    _ ≤ _ := by
      change _ ≤ (101/1000:ℝ)*G*(A*bandDensity w Z) + ε*(X:ℝ)/L^5
      exact (add_le_add (add_le_add hMain le_rfl) hTail').trans_eq (by ring)

/-- Once the forward net is assembled, the already paid reverse term leaves
the exact positive coefficient below on the true P₂ subfamily of the same row. -/
theorem p2_weight_of_forward_net (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ∀ F : Finset ℕ,
      (∀ q ∈ F, anchored K X n q ∧ Squarefree (q+6)) →
      (106/1000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n -
        ε*(X:ℝ)/Real.log X^(5:ℕ) ≤
          ∑ q ∈ F, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2) →
      (5/1000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n -
        2*ε*(X:ℝ)/Real.log X^(5:ℕ) ≤
          ∑ q ∈ F with (q+6).primeFactorsList.length ≤ 2, Real.log q := by
  filter_upwards [normalized_pointwise_debit K hε,eventually_ge_atTop (480:ℕ)]
    with X hReverse hX
  intro n F hF hFor
  have hD := hReverse n F (fun q hq => (hF q hq).1)
  have hPoint :
      (∑ q ∈ F, Real.log q * (1-((cubeMarks X (q+6)).card:ℝ)/2)) -
        (∑ q ∈ F with SwitchedTriple X (q+6), Real.log q)/2 ≤
      ∑ q ∈ F with (q+6).primeFactorsList.length ≤ 2, Real.log q := by
    rw [sum_filter, sum_div, ← sum_sub_distrib, sum_filter]
    apply sum_le_sum
    intro q hq
    obtain ⟨hAnchor,hsf⟩ := hF q hq
    have hI := (mem_Ioc.mp hAnchor.1).2
    have hqX : q+6≤X := by
      change q ≤ 7*(5*X)/40 at hI
      omega
    have hlog : 0≤Real.log (q:ℝ) := Real.log_nonneg
      (by exact_mod_cast hAnchor.2.1.one_lt.le)
    have hf := mul_le_mul_of_nonneg_left
      (Chen39CofactorParityP2.switch_weight_le_indicator hqX hsf) hlog
    by_cases hT : SwitchedTriple X (q+6) <;>
      by_cases hP : (q+6).primeFactorsList.length≤2 <;>
      simp only [hT,hP,ite_true,ite_false] at hf ⊢ <;> linarith only [hf]
  calc
    _ = ((106/1000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n -
        ε*(X:ℝ)/Real.log X^(5:ℕ)) -
        ((101/1000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n +
        ε*(X:ℝ)/Real.log X^(5:ℕ)) := by ring
    _ ≤ _ := sub_le_sub hFor hD
    _ ≤ _ := hPoint

#print axioms normalized_pointwise_debit
#print axioms p2_weight_of_forward_net

end
end Chen39PrimeQReverseNormalize
