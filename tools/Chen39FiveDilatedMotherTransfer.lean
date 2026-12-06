import Chen39FiveDilatedLeftSupply
import Chen39FiveDilatedFinal
import Chen39FiveDilatedOriginal

/-! Transfer from a single genuine, affine left supply to a genuine right Chen prime. -/

namespace Chen39FiveDilatedMotherTransfer

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment Chen39FiveDilatedMasks Chen39FiveDilatedScale
open Chen39FiveDilatedBox Chen39FiveDilatedBudgets Chen39FiveDilatedDensity Chen39FiveDilatedLeftSupply
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Assembly QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39Auxiliary (savingExponent maskExponent)
open scoped Classical BigOperators Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39FiveDilatedFinal.old_rescale Chen39FiveDilatedFinal.gap_rescale from Chen39FiveDilatedFinal
open private Chen39FiveDilatedLeftSupply.left_bounds from Chen39FiveDilatedLeftSupply
open private ChenSquareSample.modes from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-- The sole analytic supply input. The two cutoff masks are tested within the
same v and its reflected right coordinate. -/
def PolynomialSeed (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (S a Y : ℕ), 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → a < 210 → wheelOk (5*S+1) a →
      let w := smallCut (3*long N) Q
      Y ≤ w →
      c*rankAlpha Q^7*(N : ℝ)*density (roots S) w ≤
        ((seedRow N S a ((S+210-a)%210) Y w P).card : ℝ)

private theorem eventual_rank_ninth {C₁ C₂ Cw c c₀ A e : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCw : 1 ≤ Cw) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hA : 1 ≤ A) (he : 0 < e) (r j D₁ D₂ : ℕ) :
    ∀ᶠ Q : ℕ in atTop,
      let C := A*(Q : ℝ)^r
      let δ := rankError Cw c Q
      let ζ := maskExponent (rankAlpha Q) Q j/8
      originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤
        e*(c₀*rankAlpha Q^2)^2*rankAlpha Q^5 := by
  have hRank := eventually_rank_debit_cost (show 0 < 2^D₁*C₁ by positivity)
    (show 0 < 2^D₂*C₂ by positivity) hCw hc hc₀ hA he r j (D₁+5) (D₂+5)
  filter_upwards [hRank,eventually_ge_atTop (1 : ℕ)] with Q hRank hQ C δ ζ
  let z := maskExponent (rankAlpha Q) Q j/4
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz : 0 < z := by unfold z maskExponent rankAlpha; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hδ : 0 ≤ δ := by unfold δ rankError; positivity
  have hAlpha : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hzα : z ≤ rankAlpha Q := by
    unfold z maskExponent
    have hDen : 1 ≤ (2 : ℝ)^40*((Q : ℝ)+(j : ℝ)+1) :=
      one_le_mul_of_one_le_of_one_le (by norm_num)
        (by linarith only [Nat.cast_nonneg (α := ℝ) Q,Nat.cast_nonneg (α := ℝ) j])
    have h := div_le_self hAlpha.le hDen
    linarith only [h,hAlpha.le]
  have hζ : ζ=z/2 := by dsimp only [ζ,z]; ring
  rw [hζ,Chen39FiveDilatedFinal.old_rescale,Chen39FiveDilatedFinal.gap_rescale]
  let C₁' := 2^D₁*C₁
  let C₂' := 2^D₂*C₂
  change originalRankCost C C₁' δ z Q D₁+auxiliaryRankCost C C₂' z Q D₂ ≤ _
  change originalRankCost C C₁' δ z Q (D₁+5)+auxiliaryRankCost C C₂' z Q (D₂+5) ≤ _ at hRank
  have h₁ : originalRankCost C C₁' δ z Q D₁ = z^5*originalRankCost C C₁' δ z Q (D₁+5) := by
    unfold originalRankCost
    rw [pow_add]
    field_simp [hz.ne']
  have h₂ : auxiliaryRankCost C C₂' z Q D₂ = (z/2)^5*auxiliaryRankCost C C₂' z Q (D₂+5) := by
    unfold auxiliaryRankCost
    rw [pow_add]
    field_simp [hz.ne']
  have h₂pos : 0 ≤ auxiliaryRankCost C C₂' z Q (D₂+5) := by unfold auxiliaryRankCost C₂'; positivity
  calc
    _ ≤ z^5*(originalRankCost C C₁' δ z Q (D₁+5)+auxiliaryRankCost C C₂' z Q (D₂+5)) := by
      rw [h₁,h₂,mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hz.le] : z/2 ≤ z) 5) h₂pos)
    _ ≤ z^5*(e*(c₀*rankAlpha Q^2)^2) := mul_le_mul_of_nonneg_left hRank (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hzα 5) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 2200000 in
/-- Once the left stock has a uniform polynomial margin in the anchor density,
the original right Chen count follows apart from a power-saving exception. -/
theorem normalized_of_seed (P : ℕ → Prop) (hP : PolynomialSeed P) :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
        ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
          let Y := powerFloor (3*N) γ
          c*(N : ℝ)/Real.log ((3*long N : ℕ) : ℝ)^7 ≤
            ((genuineLeftSelection N S Y P).card : ℝ) := by
  obtain ⟨cS,hcS,hSeed⟩ := hP
  obtain ⟨C₁,D₁,hC₁,hOld⟩ := old_cost
  obtain ⟨C₂,D₂,hC₂,hGap⟩ := gap_cost
  obtain ⟨a₁,ha₁,hDensity⟩ := eventually_density_log_seven
  obtain ⟨η,τ,c₀,Cw,cRate,A₀,r,K,_,_,_,_,hc₀,hCw,hRate,hA₀,hRanks⟩ := ranked_physical_blocks
  let b := D₁+3
  let j := D₂+1
  have hRank := eventual_rank_ninth hC₁ hC₂ hCw hRate hc₀ hA₀ (by positivity : 0 < cS/(144*c₀)) r j D₁ D₂
  obtain ⟨Q,hRQ,hRQCost,hRQSeed⟩ := (hRanks b).and (hRank.and hSeed) |>.exists
  obtain ⟨hQ,hα,hα',hC,hδ,hδ₁,W,hBlocks⟩ := hRQ
  let α := rankAlpha Q
  let C := A₀*(Q : ℝ)^r
  let δ := rankError Cw cRate Q
  let γ := maskExponent α Q j
  let ζ := γ/8
  let κ := savingExponent α
  let J := cS*c₀*α^9
  let cE := J*a₁/256
  have hα₁ : α ≤ 1 := by dsimp only [α]; linarith only [hα']
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hκ : 0 < κ := by unfold κ savingExponent; positivity
  have hκ₁ : κ/4 ≤ 1 := by unfold κ savingExponent; linarith only [hα₁]
  have hJ : 0 < J := by dsimp only [J,α]; positivity
  have hcE : 0 < cE := by dsimp only [cE]; positivity
  have hC₀ := zero_le_one.trans hC
  have hQRank : originalRankCost C C₁ δ ζ Q D₁+auxiliaryRankCost C C₂ ζ Q D₂ ≤ J/144 := by
    apply hRQCost.trans_eq
    dsimp only [J,α]
    field_simp [hc₀.ne']
  have hYAndF := simultaneous_masks hα hα₁ Q j
  have hSquare := (ChenSquareSample.ChenMinor.tendsto_triple_nat.comp long_tendsto).eventually
    (eventually_square_density_seven (by positivity : 0 < J/144))
  have hTail := Chen39TwoMaskedAssembly.eventual_power_exceptions (half_pos hκ) hcE (by norm_num : (0 : ℝ)<2)
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ChenSquareSample.ChenMinor.tendsto_triple_nat)).eventually_ge_atTop 1
  refine ⟨J*a₁/2,γ,κ/4,by positivity,hγ,by positivity,hκ₁,?_⟩
  filter_upwards [hBlocks,long_tendsto.eventually hBlocks,hRQSeed,hOld,hGap,
    long_tendsto.eventually hDensity,hSquare,hYAndF,hTail,hLog,eventually_ge_atTop (3 : ℕ)] with
    N hBL hBR hSeedN hOldN hGapN hVD hSq hYF hTailN hLogN hN
  let B := 3*long N
  let LL := Real.log ((3*N : ℕ) : ℝ)
  let L := Real.log (B : ℝ)
  let Y := powerFloor (3*N) γ
  let w := smallCut B Q
  let ν := canonicalGenuine (long N) Q
  let g := leftWeight N P
  let s := modelScalar B Q η τ
  let e := canonicalU (long N) Q b η τ
  let d := canonicalDebit (long N) Q b η C δ
  let fL := exactMask false Y
  let fR := exactMask true Y
  let uR (u : ℕ) := e (rightValue u)*upperMask true Y Q j (rightValue u)
  let t := cE*(N : ℝ)/LL^6
  let E := Chen39TwoMaskedAssembly.exceptions N 210 (fun u => ν (rightValue u)) g (fun _ => 0) uR fL
    (fun u => fR (rightValue u)) t
  have hLL : 1 ≤ LL := hLogN
  have hLs := logs (show 2 ≤ N by omega)
  have hL : 0 < L := zero_lt_one.trans_le (hLL.trans hLs.1)
  have hνOut (u : ℕ) (hu : u ∉ Ioc N (2*N)) : ν (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
  have hgOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : g v=0 := by simp [g,leftWeight,hv]
  have huOut (u : ℕ) (hu : u ∉ Ioc N (2*N)) : uR u=0 := by
    have h : e (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
    simp only [uR,h,zero_mul]
  obtain ⟨hY,hYL,hw,hζ,hζ₁,hYLog,hFour⟩ := hYF
  have hF := (hFour b W K η τ c₀ C δ (predicates false) (predicates true) hBL hBR).2
  have hZero : FourierBound (Ioc N (2*N)) (fun _ => 0) ((N : ℝ)^(1-κ/2/2)) := by
    intro t₀
    have h : primeSum (Ioc N (2*N)) (fun _ => 0) t₀ = 0 := by simp [primeSum,ChenSquareSample.modes]
    rw [h,norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨E,?_,?_⟩
  · have hh := hTailN 210 (fun u => ν (rightValue u)) g (fun _ => 0) uR fL (fun u => fR (rightValue u))
      (by decide) hνOut hgOut (fun _ _ => rfl) huOut
      (fun u _ => (abs_of_nonneg (canonical_genuine_bounds _ _ _).1).trans_le
        ((canonical_genuine_bounds (long N) Q (rightValue u)).2.trans hLs.2.1))
      (fun v _ => (abs_of_nonneg (Chen39FiveDilatedLeftSupply.left_bounds N P v).1).trans_le
        ((Chen39FiveDilatedLeftSupply.left_bounds N P v).2.trans (by linarith only [hLL])))
      (fun v _ => (abs_of_nonneg (bounds false Y v).1).trans_le (bounds false Y v).2)
      (fun u _ => (abs_of_nonneg (bounds true Y (rightValue u)).1).trans_le (bounds true Y (rightValue u)).2)
      hZero (hF.mono (by rw [show κ/2/2=κ/4 by ring]))
    simpa only [E,t,LL,Nat.cast_ofNat,show κ/2/2=κ/4 by ring] using hh
  intro S hS₁ hS₂ hS hGood
  obtain ⟨a,ha,hWheel⟩ := exists_wheel_row (5*S+1)
  let a' := (S+210-a)%210
  have ha' : a'<210 := Nat.mod_lt _ (by decide)
  let A := rowLine N S 210 a' a
  let V := density (roots S) w
  have hA : physicalWheel N S A := fun v hv => (certified_row hWheel hv).2
  have hwB : w≤B := hBR.small.before.trans (by dsimp only [B]; omega)
  have hV : a₁/L^7 ≤ V := hVD S w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ a₁/L^7).trans hV
  have hSeed := hSeedN S a Y hS₁ hS₂ hS ha hWheel (hYL.trans hw)
  let nSeed := (seedRow N S a a' Y w P).card
  have hs : c₀*α^2*L ≤ s := hBR.positive_model
  have hs₀ : 0 ≤ s := (by positivity : 0≤c₀*α^2*L).trans hs
  have hMain : J*(N : ℝ)*L*V ≤ s*(nSeed : ℝ) := by
    exact (show J*(N : ℝ)*L*V=(c₀*α^2*L)*(cS*α^7*(N : ℝ)*V) by dsimp only [J]; ring).le.trans
      (mul_le_mul hs hSeed (by positivity) hs₀)
  have hj : D₂+1 ≤ 2*j := by dsimp only [j]; omega
  have hO := hOldN S Q b W K Y η τ c₀ C δ ζ 1 A true g hBL hBR hα.le hC₀ hδ hY hYL le_rfl hS hA
    hζ hζ₁ hYLog zero_le_one (fun v => (Chen39FiveDilatedLeftSupply.left_bounds N P v).2)
  have hG := hGapN S Q b W K Y Q j η τ c₀ C δ ζ 1 A true g hBL hBR hα.le hc₀.le hC₀ hδ₁ hY hYL
    hj hS hA hζ hζ₁ hYLog zero_le_one (fun v => (Chen39FiveDilatedLeftSupply.left_bounds N P v).2)
  have hZ := (square_cutoffs (by omega : 2 ≤ N) hBL hBR).2
  have hSqr := hSq S w (roughCut B η) hwB hZ
  let o := originalRankCost C C₁ δ ζ Q D₁
  let z := auxiliaryRankCost C C₂ ζ Q D₂
  have hO' : oldTerm S Y A true d g ≤ o*((B : ℝ)*L*V)+L*((J/144)*(B : ℝ)*V) := by
    let W₁ := (16*C^3*L)*(C₁*(B : ℝ)*V*((δ+18/(2 : ℝ)^Q)/ζ^D₁))
    have hRaw : oldTerm S Y A true d g ≤ W₁+L*((B/roughCut B η : ℕ) : ℝ) := by
      simpa only [one_mul,sideScale,ite_true] using hO
    have hFirst : W₁ ≤ o*((B : ℝ)*L*V) := by
      have hPos : 0 ≤ W₁ := by dsimp only [W₁]; positivity
      have hh : 1 ≤ 1+5*C^3 := by nlinarith only [pow_nonneg hC₀ 3]
      exact (le_mul_of_one_le_left hPos hh).trans_eq (by dsimp only [o,originalRankCost,W₁]; ring)
    exact hRaw.trans (add_le_add hFirst (mul_le_mul_of_nonneg_left hSqr hL.le))
  have hG' : gapTerm S Y Q j A true e g ≤ z*((B : ℝ)*L*V) := by
    apply hG.trans
    simp only [one_mul]
    unfold z auxiliaryRankCost
    have hPos : 0 ≤ ((8+149*C^3)*L)*(C₂*(B : ℝ)*V)*(2*(2/ζ)^D₂/(2 : ℝ)^(2*Q)) := by positivity
    have hh : 1 ≤ 5*C^3 := by nlinarith only [one_le_pow₀ hC (n := 3)]
    exact (le_mul_of_one_le_left hPos hh).trans_eq (by ring)
  have hCost : oldTerm S Y A true d g+gapTerm S Y Q j A true e g ≤ J*(N : ℝ)*L*V/4 := calc
    _ ≤ (o+z)*((B : ℝ)*L*V)+(J/144)*((B : ℝ)*L*V) := (add_le_add hO' hG').trans_eq (by ring)
    _ ≤ (J/72)*((B : ℝ)*L*V) := (add_le_add (mul_le_mul_of_nonneg_right hQRank (by positivity)) le_rfl).trans_eq (by ring)
    _ ≤ _ := by
      have hh : (B : ℝ) ≤ 18*(N : ℝ) := by exact_mod_cast (show B≤18*N by dsimp only [B,long]; omega)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hL.le) hV₀) (by positivity : 0≤J/72)).trans_eq (by ring)
  have hT : t ≤ J*(N : ℝ)*L*V/4 := by
    have hPow : L^6 ≤ 64*LL^6 :=
      (pow_le_pow_left₀ hL.le (show L≤2*LL from hLs.2.1) 6).trans_eq
        (by rw [mul_pow]; norm_num only [show (2 : ℝ)^6=64 by norm_num])
    calc
      _ = (J*a₁*(N : ℝ)/4)*(1/(64*LL^6)) := by dsimp only [t,cE]; ring
      _ ≤ (J*a₁*(N : ℝ)/4)*(1/L^6) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (pow_pos hL 6) hPow) (by positivity)
      _ = J*(N : ℝ)*L*(a₁/L^7)/4 := by field_simp [hL.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
  have hEF := (Chen39TwoMaskedAssembly.not_exception ha ha' (by omega : S≤4*N) hGood).2
  have hOne := one_side_row_supply (N := N) (S := S) (a := a) (b := a') (H := Q) (j := j)
    P hY (hYL.trans hw) hBR hc₀.le
  have hLive : J*(N : ℝ)*L*V/2 ≤ ((genuineLeftSelection N S Y P).card : ℝ)*L := by
    dsimp only [uR,w,B,ν,g,s,e,d,fL,fR,L,nSeed,A] at hMain hCost hEF hOne hT ⊢
    linarith only [hMain,hCost,hEF,hOne,hT]
  have hRel : J*(N : ℝ)*V/2 ≤ ((genuineLeftSelection N S Y P).card : ℝ) := by
    exact le_of_mul_le_mul_right ((show J*(N : ℝ)*V/2*L=J*(N : ℝ)*L*V/2 by ring).le.trans hLive) hL
  exact (show J*a₁/2*(N : ℝ)/L^7=(J*(N : ℝ)/2)*(a₁/L^7) by ring).le.trans
    ((mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring) |>.trans hRel)

theorem original_of_seed (P : ℕ → Prop) (hSeed : PolynomialSeed P) :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
          c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤
            (((Chen39FiveDilatedOriginal.originalRight X T γ).filter (fun q => P ((T-q+2)/5))).card : ℝ) := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hρ₁,hCount⟩ := normalized_of_seed P hSeed
  refine ⟨c/2560,γ/2,ρ,by positivity,by positivity,hρ,hρ₁,?_⟩
  exact Chen39FiveDilatedOriginal.original_count_of_normalized hc hγ hρ₁ (fun _ v _ => P v) hCount

#print axioms normalized_of_seed
#print axioms original_of_seed

end Chen39FiveDilatedMotherTransfer
