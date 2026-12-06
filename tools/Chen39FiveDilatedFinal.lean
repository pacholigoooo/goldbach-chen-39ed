import Chen39FiveDilatedBudgets
import Chen39FiveDilatedDensity

/-! A positive same-pair count with a genuine right prime at the long scale. -/
namespace Chen39FiveDilatedFinal

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment Chen39FiveDilatedMasks Chen39FiveDilatedScale
open Chen39FiveDilatedBox Chen39FiveDilatedBudgets Chen39FiveDilatedDensity
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Assembly QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39Auxiliary (savingExponent maskExponent)
open Chen39FiveNormalizedBox (pair_left_index)
open Chen39FiveNormalizedMain (roughRowFor)
open scoped Classical BigOperators Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem costs_as_rows {N S a b Y H j : ℕ} {νR mL eL eR dL dR : ℕ → ℝ}
    (hνR : ∀ u, u ∉ Ioc N (2*N) → νR (rightValue u)=0)
    (hmL : ∀ v, v ∉ Ioc N (2*N) → mL v=0)
    (heL : ∀ v, v ∉ Ioc N (2*N) → eL v=0) (heR : ∀ u, u ∉ Ioc N (2*N) → eR (rightValue u)=0)
    (hdL : ∀ v, v ∉ Ioc N (2*N) → dL v=0) (hdR : ∀ u, u ∉ Ioc N (2*N) → dR (rightValue u)=0) :
    let A := rowLine N S 210 b a
    let fL := exactMask false Y
    let fR := exactMask true Y
    let UL := upperMask false Y H j
    let UR := upperMask true Y H j
    rowPair S 210 a b (fun v => dL v*fL v) (fun u => νR (rightValue u)*fR (rightValue u)) +
      rowPair S 210 a b (fun v => mL v*fL v) (fun u => dR (rightValue u)*fR (rightValue u)) +
      rowPair S 210 a b (fun v => |eL v| * (UL v-fL v)) (fun u => νR (rightValue u)*fR (rightValue u)) +
      rowPair S 210 a b (fun v => mL v*fL v) (fun u => |eR (rightValue u)| * (UR (rightValue u)-fR (rightValue u))) =
    oldTerm S Y A false dL νR + oldTerm S Y A true dR mL +
      gapTerm S Y H j A false eL νR + gapTerm S Y H j A true eR mL := by
  intro A fL fR UL UR
  have hνR' (u : ℕ) (hu : u∉Ioc N (2*N)) : νR (rightValue u)*fR (rightValue u)=0 := by rw [hνR u hu,zero_mul]
  have hmL' (v : ℕ) (hv : v∉Ioc N (2*N)) : mL v*fL v=0 := by rw [hmL v hv,zero_mul]
  have hdL' (v : ℕ) (hv : v∉Ioc N (2*N)) : dL v*fL v=0 := by rw [hdL v hv,zero_mul]
  have hdR' (u : ℕ) (hu : u∉Ioc N (2*N)) : dR (rightValue u)*fR (rightValue u)=0 := by rw [hdR u hu,zero_mul]
  have heL' (v : ℕ) (hv : v∉Ioc N (2*N)) : |eL v| * (UL v-fL v)=0 := by rw [heL v hv,abs_zero,zero_mul]
  have heR' (u : ℕ) (hu : u∉Ioc N (2*N)) : |eR (rightValue u)| * (UR (rightValue u)-fR (rightValue u))=0 := by
    rw [heR u hu,abs_zero,zero_mul]
  rw [pair_left_index hdL' hνR',pair_left_index hmL' hdR',pair_left_index heL' hνR',pair_left_index hmL' heR']
  simp only [oldTerm,gapTerm,endpoint,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,A,fL,fR,UL,UR,mul_comm]

private theorem old_rescale (C C₁ δ ζ : ℝ) (Q D : ℕ) :
    originalRankCost C C₁ δ (ζ/2) Q D = originalRankCost C (2^D*C₁) δ ζ Q D := by
  unfold originalRankCost
  rw [div_pow,div_div_eq_mul_div]
  ring

private theorem gap_rescale (C C₂ ζ : ℝ) (Q D : ℕ) :
    auxiliaryRankCost C C₂ (ζ/2) Q D = auxiliaryRankCost C (2^D*C₂) ζ Q D := by
  unfold auxiliaryRankCost
  rw [show (2 : ℝ)/(ζ/2)=2*(2/ζ) by ring,mul_pow]
  ring

theorem double_count_at_ranks :
    ∃ (c₀ A₁ : ℝ) (j : ℕ), 0 < c₀ ∧ 0 < A₁ ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q j
        let ρ := savingExponent (rankAlpha Q)/4
        let P := (c₀*rankAlpha Q^2)^2
        let c := min (P/26880) (P*A₁/26880)
        1 ≤ Q ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
          ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
            let Y := powerFloor (3*N) γ
            let B := 3*long N
            let w := smallCut B Q
            (P/26880)*(N : ℝ)*density (roots S) w ≤ ((witnesses N S Y).card : ℝ) ∧
            c*(N : ℝ)/Real.log (B : ℝ)^7 ≤ ((witnesses N S Y).card : ℝ) := by
  obtain ⟨C₁,D₁,hC₁,hOld⟩ := old_cost
  obtain ⟨C₂,D₂,hC₂,hGap⟩ := gap_cost
  obtain ⟨A₁,hA₁,hDensity⟩ := eventually_density_log_seven
  obtain ⟨η,τ,c₀,Cw,cRate,A₀,r,K,_,_,_,_,hc₀,hCw,hRate,hA₀,hRanks⟩ := ranked_physical_blocks
  let b := D₁+3
  let j := D₂+1
  have hRankCost := eventually_rank_debit_cost (show 0 < 2^D₁*C₁ by positivity)
    (show 0 < 2^D₂*(2*C₂) by positivity) hCw hRate hc₀ hA₀ (show (0 : ℝ)<1/483840 by norm_num) r j D₁ D₂
  refine ⟨c₀,A₁,j,hc₀,hA₁,?_⟩
  filter_upwards [hRanks b,hRankCost] with Q hRankQ hRankCostQ
  let C := A₀*(Q : ℝ)^r
  let δ := rankError Cw cRate Q
  have hRQ : 1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2*rankAlpha Q < 1/262144 ∧
      1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := hRankQ
  obtain ⟨hQ,hα,hα',hC,hδ,hδ₁,W,hBlocks⟩ := hRQ
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hα']
  have hC₀ := zero_le_one.trans hC
  let γ := maskExponent (rankAlpha Q) Q j
  let ζ := γ/8
  let κ := savingExponent (rankAlpha Q)
  let P := (c₀*rankAlpha Q^2)^2
  let c := min (P/26880) (P*A₁/26880)
  let cE := P*A₁/(64*53760)
  let G := 1+5*C^3
  let ε := P/(483840*G)
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hκ : 0 < κ := by unfold κ savingExponent; positivity
  have hκ₁ : κ/4 ≤ 1 := by unfold κ savingExponent; linarith only [hα₁]
  have hP : 0 < P := by dsimp only [P]; positivity
  have hc : 0 < c := by unfold c; exact lt_min (by positivity) (by positivity)
  have hG : 0 < G := by dsimp only [G]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hCE : 0 < cE := by dsimp only [cE]; positivity
  have hRank : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C (2*C₂) ζ Q D₂ ≤ P/483840 := by
    rw [show ζ=(γ/4)/2 by dsimp only [ζ]; ring,old_rescale,gap_rescale]
    change _ ≤ (1/483840 : ℝ)*P at hRankCostQ
    linarith only [hRankCostQ]
  have hSq := (ChenSquareSample.ChenMinor.tendsto_triple_nat.comp long_tendsto).eventually
    (eventually_square_density_seven hε)
  have hFour := simultaneous_masks hα hα₁ Q j
  have hTail := Chen39TwoMaskedAssembly.eventual_power_exceptions (half_pos hκ) hCE
    (show 0 < 2*G by positivity)
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (ChenSquareSample.ChenMinor.tendsto_triple_nat.comp long_tendsto))).eventually_ge_atTop 1
  refine ⟨hQ,hγ,by positivity,hκ₁,?_⟩
  filter_upwards [hBlocks,long_tendsto.eventually hBlocks,hOld,hGap,long_tendsto.eventually hDensity,hSq,hFour,hTail,
    rough_row_count,hLog,eventually_ge_atTop (3 : ℕ)] with N hBL hBR hOld hGap hDensity hSq hFour hTail hRows hLog hN
  let M := long N
  let B := 3*M
  let LL := Real.log ((3*N : ℕ) : ℝ)
  let L := Real.log (B : ℝ)
  let t := cE*(N : ℝ)/LL^6
  let wL := smallCut (3*N) Q
  let wR := smallCut B Q
  let Y := powerFloor (3*N) γ
  let νL := canonicalGenuine N Q
  let νR := canonicalGenuine M Q
  let mL := canonicalModel N Q η τ
  let mR := canonicalModel M Q η τ
  let eL := canonicalU N Q b η τ
  let eR := canonicalU M Q b η τ
  let dL := canonicalDebit N Q b η C δ
  let dR := canonicalDebit M Q b η C δ
  let fL := exactMask false Y
  let fR := exactMask true Y
  let UL := upperMask false Y Q j
  let UR := upperMask true Y Q j
  let resL (v : ℕ) := eL v*UL v
  let resR (u : ℕ) := eR (rightValue u)*UR (rightValue u)
  have hLL : 0 < LL := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hL₁ : 1 ≤ L := hLog
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hLs := logs (by omega : 2 ≤ N)
  have hνL := canonical_genuine_bounds N Q
  have hνR := canonical_genuine_bounds M Q
  have hmL := canonical_model_bounds hBL hc₀.le
  have hmR := canonical_model_bounds hBR hc₀.le
  have hνOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : νL v=0 := ite_eq_right hv
  have hνROut (u : ℕ) (hu : u ∉ Ioc N (2*N)) : νR (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
  have hmOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : mL v=0 := by
    by_contra hh
    exact hv (canonical_model_support hh).1
  have heOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : eL v=0 := ite_eq_right hv
  have heROut (u : ℕ) (hu : u ∉ Ioc N (2*N)) : eR (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
  have hdOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : dL v=0 := ite_eq_right hv
  have hdROut (u : ℕ) (hu : u ∉ Ioc N (2*N)) : dR (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
  obtain ⟨hY,hYL,hW,hζ,hζ₁,hYLog,hF⟩ := hFour
  have hF' := hF b W K η τ c₀ C δ (predicates false) (predicates true) hBL hBR
  have hνCap (u : ℕ) : |νR (rightValue u)| ≤ (2*G)*LL := by
    rw [abs_of_nonneg (hνR _).1]
    exact ((hνR _).2.trans hLs.2.1).trans (mul_le_mul_of_nonneg_right (by dsimp only [G]; nlinarith only [pow_nonneg hC₀ 3]) hLL.le)
  have hmCap (v : ℕ) : |mL v| ≤ (2*G)*LL := by
    rw [abs_of_nonneg (hmL _).1]
    exact (hmL _).2.trans (mul_le_mul_of_nonneg_right (by dsimp only [G]; nlinarith only [pow_nonneg hC₀ 3]) hLL.le)
  refine ⟨Chen39TwoMaskedAssembly.exceptions N 210 (fun u => νR (rightValue u)) mL resL resR fL
    (fun u => fR (rightValue u)) t,?_,?_⟩
  · have h := hTail 210 (fun u => νR (rightValue u)) mL resL resR fL (fun u => fR (rightValue u)) (by decide)
      hνROut hmOut (fun v hv => by dsimp only [resL]; rw [heOut v hv,zero_mul])
      (fun u hu => by dsimp only [resR]; rw [heROut u hu,zero_mul])
      (fun u _ => hνCap u) (fun v _ => hmCap v)
      (fun v _ => (abs_of_nonneg (bounds false Y v).1).trans_le (bounds false Y v).2)
      (fun u _ => (abs_of_nonneg (bounds true Y (rightValue u)).1).trans_le (bounds true Y (rightValue u)).2)
      (hF'.1.mono (by rw [show κ/2/2=κ/4 by ring]))
      (hF'.2.mono (by rw [show κ/2/2=κ/4 by ring]))
    simpa only [t,LL,Nat.cast_ofNat,show κ/2/2 = κ/4 by ring] using h
  intro S hLo hHi hS hGood
  obtain ⟨a,ha,hWheel⟩ := exists_wheel_row (5*S+1)
  let a' := (S+210-a)%210
  have ha' : a'<210 := Nat.mod_lt _ (by decide)
  let A := rowLine N S 210 a' a
  let V := density (roots S) wR
  let sL := modelScalar (3*N) Q η τ
  let sR := modelScalar B Q η τ
  let main := rowPair S 210 a a' (fun v => mL v*fL v) (fun u => mR (rightValue u)*fR (rightValue u))
  have hA : physicalWheel N S A := fun v hv => (certified_row hWheel hv).2
  have hwB : wR ≤ B := hBR.small.before.trans (by dsimp only [B]; omega)
  have hV : A₁/L^7 ≤ V := hDensity S wR hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₁/L^7).trans hV
  have h₁ : c₀*rankAlpha Q^2*LL ≤ sL := hBL.positive_model
  have h₂ : c₀*rankAlpha Q^2*L ≤ sR := hBR.positive_model
  have h₁' : c₀*rankAlpha Q^2*(L/2) ≤ sL :=
    (mul_le_mul_of_nonneg_left (by linarith only [hLs.2.1]) (by positivity)).trans h₁
  have hsL : 0 ≤ sL := (by positivity : 0 ≤ c₀*rankAlpha Q^2*LL).trans h₁
  have hsR : 0 ≤ sR := (by positivity : 0 ≤ c₀*rankAlpha Q^2*L).trans h₂
  have hMain : P*(N : ℝ)*L^2*V/6720 ≤ main := calc
    _ = ((N : ℝ)/3360*V)*((c₀*rankAlpha Q^2*(L/2))*(c₀*rankAlpha Q^2*L)) := by dsimp only [P]; ring
    _ ≤ ((N : ℝ)/3360*V)*(sL*sR) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₁' h₂ (by positivity) hsL) (by positivity)
    _ ≤ ((roughRowFor (roots S) N S wR a).card : ℝ)*(sL*sR) :=
      mul_le_mul_of_nonneg_right (hRows S wR a ((hY.trans hYL).trans hW)
        (common_cut_small (by omega) hα.le hα'.le) ha hLo hHi) (mul_nonneg hsL hsR)
    _ ≤ _ := model_mass ha hWheel hS hYL hW hsL hsR
  let E := oldTerm S Y A false dL νR+oldTerm S Y A true dR mL+
    gapTerm S Y Q j A false eL νR+gapTerm S Y Q j A true eR mL
  have hmlCap (v : ℕ) : mL v ≤ 5*C^3*L := (hmL v).2.trans (mul_le_mul_of_nonneg_left hLs.1 (by positivity))
  have hOldL := hOld S Q b W K Y η τ c₀ C δ ζ L A false νR hBL hBR hα.le hC₀ hδ hY hYL le_rfl
    hS hA hζ hζ₁ hYLog hL.le (fun q => (hνR q).2)
  have hOldR := hOld S Q b W K Y η τ c₀ C δ ζ (5*C^3*L) A true mL hBL hBR hα.le hC₀ hδ hY hYL le_rfl
    hS hA hζ hζ₁ hYLog (by positivity) hmlCap
  have hj : D₂+1 ≤ 2*j := by dsimp only [j]; omega
  have hGapL := hGap S Q b W K Y Q j η τ c₀ C δ ζ L A false νR hBL hBR hα.le hc₀.le hC₀ hδ₁ hY hYL hj
    hS hA hζ hζ₁ hYLog hL.le (fun q => (hνR q).2)
  have hGapR := hGap S Q b W K Y Q j η τ c₀ C δ ζ (5*C^3*L) A true mL hBL hBR hα.le hc₀.le hC₀ hδ₁ hY hYL hj
    hS hA hζ hζ₁ hYLog (by positivity) hmlCap
  have hZ := square_cutoffs (by omega : 2 ≤ N) hBL hBR
  have hSL := hSq S wR (roughCut (3*N) η) hwB hZ.1
  have hSR := hSq S wR (roughCut B η) hwB hZ.2
  let Daux := (8+149*C^3)*C₂*(2*(2/ζ)^D₂/(2 : ℝ)^(2*Q))
  have hDaux : 0 ≤ Daux := by dsimp only [Daux]; positivity
  have hAux : G*Daux ≤ auxiliaryRankCost C (2*C₂) ζ Q D₂ := by
    have hC₃ : 1 ≤ C^3 := one_le_pow₀ hC
    have hG' : G ≤ 5*C^3*2 := by dsimp only [G]; nlinarith only [hC₃]
    exact (mul_le_mul_of_nonneg_right hG' hDaux).trans_eq (by dsimp only [Daux,auxiliaryRankCost]; ring)
  have hOldSum : oldTerm S Y A false dL νR+oldTerm S Y A true dR mL ≤ 
      originalRankCost C C₁ δ ζ Q D₁*(B : ℝ)*L^2*V+G*L^2*(ε*(B : ℝ)*V) := by
    have hL' := hOldL.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSL hL.le)) hL.le)
    have hR' := hOldR.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSR hL.le)) (by positivity : 0 ≤ 5*C^3*L))
    exact (add_le_add hL' hR').trans_eq
      (by dsimp only [originalRankCost,G,V,B,M,wR,L,sideScale,Function.comp_apply]; ring)
  have hGapSum : gapTerm S Y Q j A false eL νR+gapTerm S Y Q j A true eR mL ≤ 
      auxiliaryRankCost C (2*C₂) ζ Q D₂*((B : ℝ)*L^2*V) := by
    have hG' : gapTerm S Y Q j A false eL νR+gapTerm S Y Q j A true eR mL ≤ 
        (G*Daux)*((B : ℝ)*L^2*V) := (add_le_add hGapL hGapR).trans_eq
          (by dsimp only [G,Daux,V,B,wR,L,sideScale]; ring)
    exact hG'.trans (mul_le_mul_of_nonneg_right hAux (by positivity))
  have hCostTerms : E ≤ (originalRankCost C C₁ δ ζ Q D₁+auxiliaryRankCost C (2*C₂) ζ Q D₂)*
      ((B : ℝ)*L^2*V)+G*L^2*(ε*(B : ℝ)*V) := calc
    E = (oldTerm S Y A false dL νR+oldTerm S Y A true dR mL)+
        (gapTerm S Y Q j A false eL νR+gapTerm S Y Q j A true eR mL) := by dsimp only [E]; ring
    _ ≤ _ := (add_le_add hOldSum hGapSum).trans_eq (by ring)
  have hCost : E ≤ P*(N : ℝ)*L^2*V/13440 := calc
    _ ≤ _ := hCostTerms
    _ ≤ (P/483840)*((B : ℝ)*L^2*V)+(P/483840)*((B : ℝ)*L^2*V) :=
      add_le_add (mul_le_mul_of_nonneg_right hRank (by positivity))
        (by dsimp only [ε]; field_simp [hG.ne']; rfl)
    _ = P/241920*((B : ℝ)*L^2*V) := by ring
    _ ≤ P/241920*((18*(N : ℝ))*L^2*V) := by
      have he : (B : ℝ) ≤ 18*(N : ℝ) := by exact_mod_cast (show B ≤ 18*N by dsimp only [B,M,long]; omega)
      gcongr
    _ = _ := by ring
  have hThresh : t ≤ P*(N : ℝ)*L^2*V/53760 := by
    have hPow : L^5 ≤ 64*LL^6 := calc
      _ ≤ L^6 := pow_le_pow_right₀ hL₁ (by decide)
      _ ≤ (2*LL)^6 := pow_le_pow_left₀ hL.le hLs.2.1 6
      _ = _ := by rw [mul_pow]; norm_num
    calc
      _ = (P*A₁*(N : ℝ)/53760)*(1/(64*LL^6)) := by dsimp only [t,cE]; ring
      _ ≤ (P*A₁*(N : ℝ)/53760)*(1/L^5) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (pow_pos hL 5) hPow) (by positivity)
      _ = P*(N : ℝ)*L^2*(A₁/L^7)/53760 := by field_simp [hL.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
  obtain ⟨hLeft,hRight⟩ := Chen39TwoMaskedAssembly.not_exception ha ha' (by omega : S ≤ 4*N) hGood
  have hLower := Chen39TwoMaskedAssembly.row_lower_independent S 210 a a' νL (fun u => νR (rightValue u))
    mL (fun u => mR (rightValue u)) eL (fun u => eR (rightValue u)) dL (fun u => dR (rightValue u))
    fL (fun u => fR (rightValue u)) UL (fun u => UR (rightValue u))
    (fun u => (hνR _).1) (fun v => (hmL v).1) (fun v => (bounds false Y v).1) (fun u => (bounds true Y _).1)
    (exact_le_upper hY false Q j) (fun u => exact_le_upper hY true Q j (rightValue u))
    (canonical_lower hBL) (fun u => canonical_lower hBR (rightValue u))
  have hCostsEq := costs_as_rows (S := S) (a := a) (b := a') (Y := Y) (H := Q) (j := j)
    hνROut hmOut heOut heROut hdOut hdROut
  have hTrue : P*(N : ℝ)*L^2*V/26880 ≤ 
      rowPair S 210 a a' (fun v => νL v*fL v) (fun u => νR (rightValue u)*fR (rightValue u)) := by
    change _ = E at hCostsEq
    linarith only [hMain,hCost,hThresh,hLower,hCostsEq,(abs_lt.mp hLeft).1,(abs_lt.mp hRight).1]
  have hCount := hTrue.trans (genuine_mass_le_card N Q S a a' Y (by omega))
  have hCount' : P*(N : ℝ)*V/26880 ≤ ((witnesses N S Y).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
    exact (show P*(N : ℝ)*V/26880*L^2=P*(N : ℝ)*L^2*V/26880 by ring).le.trans hCount
  refine ⟨?_,?_⟩
  · exact (show P/26880*(N : ℝ)*V=P*(N : ℝ)*V/26880 by ring).le.trans hCount'
  · apply le_trans _ hCount'
    calc
      _ ≤ (P*A₁/26880)*(N : ℝ)/L^7 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) (by positivity)
      _ = (P*(N : ℝ)/26880)*(A₁/L^7) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring)

theorem double_count :
    ∃ (c γ ρ : ℝ) (Q : ℕ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
        ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
          let Y := powerFloor (3*N) γ
          let B := 3*long N
          let w := smallCut B Q
          c*(N : ℝ)*density (roots S) w ≤ ((witnesses N S Y).card : ℝ) ∧
          c*(N : ℝ)/Real.log (B : ℝ)^7 ≤ ((witnesses N S Y).card : ℝ) := by
  obtain ⟨c₀,A₁,j,hc₀,hA₁,hRank⟩ := double_count_at_ranks
  obtain ⟨Q,hQ,hγ,hρ,hρ₁,hCount⟩ := hRank.exists
  let P := (c₀*rankAlpha Q^2)^2
  let c := min (P/26880) (P*A₁/26880)
  have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  refine ⟨c,_,_,Q,lt_min (by dsimp only [P]; positivity) (by dsimp only [P]; positivity),hγ,hρ,hρ₁,?_⟩
  filter_upwards [hCount] with N hCount
  obtain ⟨E,hE,hT⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro S hLo hHi hS hGood Y B w
  have hD : 0 ≤ density (roots S) w :=
    (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  obtain ⟨hRel,hAbs⟩ := hT S hLo hHi hS hGood
  exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)) hD).trans hRel,hAbs⟩

#print axioms double_count_at_ranks
#print axioms double_count

end Chen39FiveDilatedFinal
