import QuantRowsToJoint39MarkedScale
import QuantRowsToJoint39MarkedRank
import QuantRowsToJoint39MarkedRounding
import QuantRowsToJoint39Final

/-! Strictly positive common double-failure count on a forced-five row, using
the actual anchored Chen weight and the same Fourier error in both terms. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter ChenSquareSample ChenSquareSample.WindowModel ChenSquareSample.RoughModel
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open QuantRowsToJoint39WideWheel QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39MarkedModel QuantRowsToJoint39Intersection QuantRowsToJoint39MarkerBands
open scoped Classical BigOperators Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Final.debit_eq from QuantRowsToJoint39Final
open private QuantRowsToJoint39WideWheel.selected_subset_joint from QuantRowsToJoint39WideCount
open private ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions

private theorem normalize_mark_model {N T a b : ℕ} {R S : Finset ℕ} {K : ℝ} (m f : ℕ → ℝ)
    (hout : ∀ q, q ∉ Ioc N (2*N) → m q = 0) :
    rowPair T 1050 a b m (fun q => m q * (f q * normalizedMarks N R S K q)) =
      (rowPair T 1050 a b m (fun q => m q * (f q * markCount R S q))) / K := by
  unfold rowPair pairValue
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro p _
  unfold ChenPrescribedProgressions.mask
  by_cases h : Nat.mod (T-p) 1050 = b
  · by_cases hp : T-p ∈ Ioc N (2*N)
    · simp only [ite_eq_left h,normalizedMarks,ite_eq_left hp,div_eq_mul_inv]
      ring
    · simp [h,normalizedMarks,hp,hout (T-p) hp]
  · simp [h]

/-- The double-failure overlap is already of order N/log⁶ N on every
compatible forced-five row outside one common power-saving target set. -/
theorem physical_double_failure_count :
    ∃ c γ ρ : ℝ, ∃ w : ℕ → ℕ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ N : ℕ in atTop, powerFloor (3*N) γ ≤ w N ∧ ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050^2*(N:ℝ)^(1-ρ) ∧
        ∀ T : ℕ, 5*N ≤ 2*T → 2*T ≤ 7*N → T ∉ E →
          ∀ b, compatibleRow T b → b % 30 = 17 →
            c*(N:ℝ)/Real.log ((3*N:ℕ):ℝ)^6 ≤
              ((doubleFailure (wideJointRight N T (w N) (powerFloor (3*N) γ) b)).card:ℝ) := by
  let HH : ℝ := (Real.log (3/2)/2)*(Real.log (5/4)/2)
  let M₀ := HH/33600
  have hHH : 0 < HH := by
    exact mul_pos (half_pos (Real.log_pos (by norm_num))) (half_pos (Real.log_pos (by norm_num)))
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨C₁,C₂,D₁,D₂,hC₁,hC₂,hFinite⟩ := canonical_finite_debit_wide
  obtain ⟨η,τ,c₀,Cw,c,A₀,s,K,_,_,_,_,hc₀,hCw,hc,hA₀,hRank⟩ := ranked_physical_blocks
  let j := D₁+3
  let j' := D₂+1
  have hFee := eventually_rank_debit_cost_for_marks hC₁ hC₂ hCw hc hc₀ hA₀
    (show 0 < M₀/12 by positivity) s j' D₁ D₂
  obtain ⟨Q,hRankQ,hFeeQ⟩ := ((hRank j).and hFee).exists
  let C := A₀*(Q:ℝ)^s
  let δ := rankError Cw c Q
  have hRankQ' : 1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2*rankAlpha Q < 1/262144 ∧
      1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q j W K η τ c₀ C δ := hRankQ
  obtain ⟨_,hα,hαsmall,hC,hδ,hδ₁,W,hBlocks⟩ := hRankQ'
  let γ := maskExponent (rankAlpha Q) Q j'
  let κ := savingExponent (rankAlpha Q)
  let ρ := κ/4
  let ζ := γ/4
  let P := (c₀*rankAlpha Q^2)^2
  have hP : 0 < P := by dsimp only [P]; positivity
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hαsmall]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hγ : 0 < γ := by dsimp only [γ,maskExponent]; positivity
  have hκ : 0 < κ := by dsimp only [κ,savingExponent]; positivity
  have hκ₁ : κ ≤ 1 := by
    dsimp only [κ,savingExponent]
    apply (div_le_one (by positivity)).mpr
    exact hα₁.trans (by norm_num)
  have hγK : γ ≤ κ/4096 := by
    dsimp only [γ,κ,maskExponent,savingExponent]
    have hSum : (1:ℝ) ≤ (Q:ℝ)+j'+1 := by
      exact le_add_of_nonneg_left (by positivity)
    calc
      _ ≤ rankAlpha Q / (2:ℝ)^40 := div_le_div_of_nonneg_left hα.le (by positivity)
        (le_mul_of_one_le_right (by positivity) hSum)
      _ = _ := by rw [div_div]; norm_num
  have hγ₀ : γ ≤ 1/64 := by linarith only [hγK,hκ₁]
  have hκγ : 8*γ < κ/4 := by linarith only [hγK,hκ]
  obtain ⟨A,hA,hDen⟩ := eventually_density_log
  let h := M₀*γ^2*P*A/6
  have hh : 0 < h := by dsimp only [h]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by dsimp only [ρ]; linarith only [hκ₁]
  have hPower := eventually_power_exceptions (half_pos hκ) hh (show 0 ≤ 5*C^3 by positivity)
  have hGeo := eventually_marker_geometry hγ hγ₀
  have hFour := eventually_marker_fourier hγ (hγ₀.trans (by norm_num)) hκγ
  have hAux := ranked_block_auxiliary_fourier hα hα₁ Q j'
  have hHarm := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_valid_harmonics hγ)
  have hRound := eventually_rounding_after_marks hγ₀ hM₀
  let ε := M₀*γ^2*P/(12*(1+5*C^3))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hSq := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_six hε)
  refine ⟨h,γ,ρ,(fun N => smallCut (3*N) Q),hh,hγ,hρ,hρ₁,?_⟩
  filter_upwards [hBlocks,hFinite,hAux,hGeo,hFour,hHarm,hRound,hSq,hDen,hPower,
    eventually_ge_atTop (120:ℕ)] with N hBlock hFinite hAux hG hFour hHarm hRound hSq hDen hPower hN
  let B := 3*N
  let w := smallCut B Q
  let Y := powerFloor B γ
  let L := Real.log (B:ℝ)
  let t := h*(N:ℝ)/L^4
  let R := firstMarks N γ
  let S := secondMarks N γ
  let g := normalizedMarks N R S (markerCap γ)
  let f := exactSelector Y
  let U := QuantRowsToJoint39Auxiliary.upper Y Q j'
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q j η τ
  let v := canonicalDebit N Q j η C δ
  let m₀ := modelScalar B Q η τ
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [B]; omega))
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp [B]; omega)
  have hMP : c₀*rankAlpha Q^2*L ≤ m₀ := hBlock.positive_model
  have hm₀ : 0 ≤ m₀ := (by positivity : 0 ≤ c₀*rankAlpha Q^2*L).trans hMP
  have hmCap : m₀ ≤ (5*C^3)*L := by
    dsimp only [m₀,L,B]
    linarith only [hBlock.core.scalar,hL]
  have hmZero (q : ℕ) (hq : q ∉ Ioc N (2*N)) : m q = 0 := by
    change m₀ * roughWeight (2*N) w q = 0
    rw [rough_on_block,onBlock,ite_eq_right hq,mul_zero]
  have hrange (q : ℕ) : 0 ≤ m q ∧ m q ≤ (5*C^3)*L := by
    have hmG := rough_weight_bounds (2*N) w q
    exact ⟨mul_nonneg hm₀ hmG.1,
      ((mul_le_mul_of_nonneg_left hmG.2 hm₀).trans_eq (mul_one _)).trans hmCap⟩
  have hUOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : u q = 0 := ite_eq_right hq
  have hνOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : ν q = 0 := ite_eq_right hq
  have hvOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : v q = 0 := ite_eq_right hq
  obtain ⟨hY,hYw,hζ,hζ₁,hYlog,hFupper⟩ := hAux
  have hK : 0 < markerCap γ := by unfold markerCap; positivity
  have hfg (q : ℕ) : 0 ≤ f q*g q ∧ f q*g q ≤ 1 := by
    have hf₀ := selector_unit_interval Y q
    have hg₀ := normalized_range hK hG.cap q
    exact ⟨mul_nonneg hf₀.1 hg₀.1,
      (mul_le_mul hf₀.2 hg₀.2 hg₀.1 (by norm_num)).trans_eq (by norm_num)⟩
  have hFour' : FourierBound (Ioc N (2*N)) (fun q => u q*(U q*g q)) ((N:ℝ)^(1-κ/4)) := by
    apply (hFour (fun q => u q*U q) hG (hFupper j W K η τ c₀ C δ hBlock)).congr
    intro q _
    ring
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have huκ : FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-κ/2)) :=
    hBlock.fourier.mono (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hκ]))
  have hFκ : FourierBound (Ioc N (2*N)) (fun q => u q*(U q*g q)) ((N:ℝ)^(1-(κ/2)/2)) := by
    rw [show (1:ℝ)-(κ/2)/2 = 1-κ/4 by ring]
    exact hFour'
  refine ⟨hYw, exceptions N 1050 ν m u (fun q => f q*g q) (fun q => U q*g q) t, ?_, ?_⟩
  · have hCard := hPower 1050 ν m u (fun q => f q*g q) (fun q => U q*g q) (by decide)
      hνOut hmZero hUOut
      (fun q _ => (abs_of_nonneg (canonical_genuine_bounds N Q q).1).trans_le
        (canonical_genuine_bounds N Q q).2)
      (fun q _ => (abs_of_nonneg (hrange q).1).trans_le (hrange q).2)
      (fun q _ => (abs_of_nonneg (hfg q).1).trans_le (hfg q).2) huκ hFκ
    simpa only [ρ,Nat.cast_ofNat, show (κ/2)/2=κ/4 by ring] using hCard
  intro T hLo hHi hGood bRow hRow hForced
  let a := leftSlot T bRow
  let V := density (rightRoots T) w
  let R' := R.filter (fun r => ¬r ∣ T+6 ∧ ¬r ∣ T+8)
  let S' := S.filter (fun s => ¬s ∣ T+8 ∧ ¬s ∣ T+10)
  have hV : A/L^6 ≤ V := hDen T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A/L^6).trans hV
  have hHarm' := hHarm T (by dsimp [B]; nlinarith only [hHi,hN] : T+10 ≤ B^2)
  have hH₁ : Real.log (3/2)/2 ≤ ∑ r ∈ R', 1/(r:ℝ) := hHarm'.1
  have hH₂ : Real.log (5/4)/2 ≤ ∑ s ∈ S', 1/(s:ℝ) := hHarm'.2
  have hH : HH ≤ (∑ r ∈ R', 1/(r:ℝ))*(∑ s ∈ S', 1/(s:ℝ)) :=
    mul_le_mul hH₁ hH₂
      (show 0 ≤ Real.log (5/4)/2 from (half_pos (Real.log_pos (by norm_num))).le)
      (sum_nonneg (fun _ _ => by positivity))
  have hCards : (R'.card:ℝ)*S'.card ≤ (B:ℝ)^(8*γ) :=
    (mul_le_mul (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_le.mpr (card_filter_le _ _))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (marker_card_product_le N γ (by omega))
  have hRounding : (R'.card:ℝ)*S'.card*sixRounding w ≤ M₀*(N:ℝ)*V :=
    (mul_le_mul_of_nonneg_right hCards (by unfold sixRounding; positivity)).trans
      (hRound T w hw hBlock.small.cutoffB)
  have hRaw := summed_mark_model hLo hHi hw hYw hm₀ hRow hG.separated hG.first hG.second hG.modulus
  have hSeed : m₀^2*(M₀*(N:ℝ)*V) ≤
      rowPair T 1050 a bRow m (fun q => m q*(f q*markCount R S q)) := by
    apply le_trans _ hRaw
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hMass := mul_le_mul_of_nonneg_left hH
      (show 0 ≤ (N:ℝ)/16800 * V by positivity)
    change M₀*(N:ℝ)*V ≤ (N:ℝ)/16800*V*((∑ r ∈ R',1/(r:ℝ))*(∑ s ∈ S',1/(s:ℝ))) - _
    dsimp only [M₀] at hRounding ⊢
    linarith only [hMass,hRounding]
  have hModel : M₀*γ^2*P*(N:ℝ)*L^2*V ≤
      rowPair T 1050 a bRow m (fun q => m q*(f q*g q)) := by
    rw [normalize_mark_model m f hmZero]
    calc
      _ = ((c₀*rankAlpha Q^2*L)^2 * (M₀*(N:ℝ)*V)) / markerCap γ := by
        dsimp only [markerCap,P]
        field_simp [hγ.ne']
      _ ≤ (m₀^2 * (M₀*(N:ℝ)*V)) / markerCap γ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hMP 2) (by positivity)) hK.le
      _ ≤ _ := div_le_div_of_nonneg_right hSeed hK.le
  let Aline := rowLine N T 1050 a bRow
  have hPhys : widePhysicalLine N T Aline := by
    intro q hq
    obtain ⟨hqT,hqI,hpI,hqR,_⟩ := mem_rowLine.mp hq
    exact ⟨hqT,hqI,hpI,(row_data hRow hqT hqR).2.1⟩
  have hFee' : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤
      (M₀/12)*γ^2*P := hFeeQ
  let z := roughCut B η
  have hB₁ : (1:ℝ) ≤ B := Nat.one_le_cast.mpr (by dsimp [B]; omega)
  have hz : (B:ℝ)^(1/16:ℝ) ≤ z :=
    (Real.rpow_le_rpow_of_exponent_le hB₁ (by norm_num)).trans hBlock.levels.rough_lo
  have hSquare : (1+5*C^3)*L^2*((B/z:ℕ):ℝ) ≤
      (M₀/12)*γ^2*P*(B:ℝ)*L^2*V := calc
    _ ≤ (1+5*C^3)*L^2*(ε*(B:ℝ)*V) :=
      mul_le_mul_of_nonneg_left (hSq T w z hwB hz) (by positivity)
    _ = _ := by
      dsimp only [ε]
      field_simp [show 1+5*C^3 ≠ 0 by positivity]
  have hBudget : totalDebit T Aline ν m u v f U ≤ M₀*γ^2*P*(N:ℝ)*L^2*V/2 := by
    rw [QuantRowsToJoint39Final.debit_eq]
    calc
      _ ≤ _ := hFinite T Q j W K Y Q j' η τ c₀ C δ ζ Aline hBlock hPhys hc₀.le hC₀ hδ hδ₁
        hY hYw (le_refl _) (by dsimp only [j']; omega) hζ hζ₁ hYlog
      _ ≤ (M₀/12)*γ^2*P*(B:ℝ)*L^2*V+(M₀/12)*γ^2*P*(B:ℝ)*L^2*V :=
        add_le_add (by gcongr) hSquare
      _ = _ := by dsimp only [B]; push_cast; ring
  have hT : T ≤ 4*N := by omega
  have hMargin : 3*t ≤ rowPair T 1050 a bRow m (fun q => m q*(f q*g q)) -
      totalDebit T Aline ν m u v f U := calc
    _ = M₀*γ^2*P*(N:ℝ)*L^2*(A/L^6)/2 := by
      dsimp only [t,h]
      field_simp [hL.ne']
      ring
    _ ≤ M₀*γ^2*P*(N:ℝ)*L^2*V/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
    _ ≤ _ := by linarith only [hModel,hBudget]
  have hFinal := genuine_overlap_of_marked_margin hK rfl hT hRow hForced
    hG.first_proper hG.second_proper hG.cap (canonical_genuine_bounds N Q) (fun q => (hrange q).1)
    (fun _ => canonical_debit_nonneg hC₀ hδ) (selector_unit_interval Y)
    (fun q => (selector_bounds hY Q j' q).2) hνOut hmZero hUOut hvOut (canonical_lower hBlock)
    (QuantRowsToJoint39WideWheel.selected_subset_joint
      (fun q hq hres => (row_data hRow hq hres).2.1))
    hGood hMargin
  have hCount := (div_le_iff₀ (sq_pos_of_pos hL)).mpr hFinal
  change t/L^2 ≤ _ at hCount
  dsimp only [t,L] at hCount
  rw [div_div, ← pow_add] at hCount
  exact hCount

#print axioms physical_double_failure_count

end QuantRowsToJoint39MarkedOverlap
