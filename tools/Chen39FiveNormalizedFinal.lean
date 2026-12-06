import Chen39FiveNormalizedCosts
import Chen39FiveNormalizedScale

/-! A double genuine Chen count on the normalized fixed-five branch. -/
namespace Chen39FiveNormalizedFinal

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Assembly QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39Auxiliary (savingExponent maskExponent)
open Chen39FiveNormalized Chen39FiveNormalizedRoots Chen39FiveNormalizedMask
open Chen39FiveNormalizedBox Chen39FiveNormalizedScale Chen39FiveNormalizedCosts Chen39FiveNormalizedMain
open scoped Classical BigOperators Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem costs_as_rows {N s a b Y H j : ℕ} {ν m e d : ℕ → ℝ}
    (hv : ∀ q, q ∉ Ioc N (2*N) → ν q = 0) (hm : ∀ q, q ∉ Ioc N (2*N) → m q = 0)
    (he : ∀ q, q ∉ Ioc N (2*N) → e q = 0) (hd : ∀ q, q ∉ Ioc N (2*N) → d q = 0) :
    let A := rowLine N s 210 b a
    let fL := exactMask false Y
    let fR := exactMask true Y
    let UL := upperMask false Y H j
    let UR := upperMask true Y H j
    rowPair s 210 a b (fun v => d v*fL v) (fun u => ν u*fR u) +
      rowPair s 210 a b (fun v => m v*fL v) (fun u => d u*fR u) +
      rowPair s 210 a b (fun v => |e v| * (UL v-fL v)) (fun u => ν u*fR u) +
      rowPair s 210 a b (fun v => m v*fL v) (fun u => |e u| * (UR u-fR u)) =
    oldTerm s Y A false d ν + oldTerm s Y A true d m +
      gapTerm s Y H j A false e ν + gapTerm s Y H j A true e m := by
  intro A fL fR UL UR
  have hνR : ∀ q, q ∉ Ioc N (2*N) → ν q*fR q = 0 := fun q h => by rw [hv q h,zero_mul]
  have hmL : ∀ q, q ∉ Ioc N (2*N) → m q*fL q = 0 := fun q h => by rw [hm q h,zero_mul]
  have hdL : ∀ q, q ∉ Ioc N (2*N) → d q*fL q = 0 := fun q h => by rw [hd q h,zero_mul]
  have hdR : ∀ q, q ∉ Ioc N (2*N) → d q*fR q = 0 := fun q h => by rw [hd q h,zero_mul]
  have heL : ∀ q, q ∉ Ioc N (2*N) → |e q| * (UL q-fL q) = 0 := fun q h => by rw [he q h,abs_zero,zero_mul]
  have heR : ∀ q, q ∉ Ioc N (2*N) → |e q| * (UR q-fR q) = 0 := fun q h => by rw [he q h,abs_zero,zero_mul]
  rw [pair_left_index hdL hνR,pair_left_index hmL hdR,pair_left_index heL hνR,pair_left_index hmL heR]
  simp only [oldTerm,gapTerm,Chen39FiveNormalizedDebit.endpoint,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true,A,fL,fR,UL,UR,mul_comm]

/-- A single actual pair of normalized Chen primes works for both independent
masks, and the exception set is common to all wheel rows. -/
theorem double_chen_count :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
        ∀ s : ℕ, 5*N ≤ 2*s → 2*s ≤ 7*N → s % 6 = 4 → s ∉ E →
          c*(N : ℝ)/Real.log ((3*N : ℕ) : ℝ)^8 ≤
            ((witnesses N s (powerFloor (3*N) γ)).card : ℝ) := by
  obtain ⟨C₁,D₁,hC₁,hOld⟩ := old_cost_on_masks
  obtain ⟨C₂,D₂,hC₂,hGap⟩ := gap_cost_on_masks
  obtain ⟨A₁,hA₁,hDensity⟩ := eventually_density_log_eight
  obtain ⟨η,τ,c₀,Cw,cRate,A₀,r,K,_,_,_,_,hc₀,hCw,hRate,hA₀,hRanks⟩ := ranked_physical_blocks
  let b := D₁+3
  let j := D₂+1
  have hRankCost := eventually_rank_debit_cost hC₁ (show 0 < 2*C₂ by positivity) hCw hRate hc₀ hA₀
    (show (0 : ℝ) < 1/40320 by norm_num) r j D₁ D₂
  obtain ⟨Q,hRankQ,hRankCostQ⟩ := ((hRanks b).and hRankCost).exists
  let C := A₀*(Q : ℝ)^r
  let δ := rankError Cw cRate Q
  have hRQ : 1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2*rankAlpha Q < 1/262144 ∧
      1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := hRankQ
  obtain ⟨_,hα,hα',hC,hδ,hδ₁,W,hBlocks⟩ := hRQ
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hα']
  have hC₀ := zero_le_one.trans hC
  let γ := maskExponent (rankAlpha Q) Q j
  let ζ := γ/4
  let κ := savingExponent (rankAlpha Q)
  let P := (c₀*rankAlpha Q^2)^2
  let c := P*A₁/20160
  let G := 1+5*C^3
  let ε := P/(40320*G)
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hκ : 0 < κ := by unfold κ savingExponent; positivity
  have hκ₁ : κ/2 ≤ 1 := by unfold κ savingExponent; linarith only [hα₁]
  have hP : 0 < P := by dsimp only [P]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hRank : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C (2*C₂) ζ Q D₂ ≤ P/40320 := by
    change originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C (2*C₂) ζ Q D₂ ≤ (1/40320 : ℝ)*P at hRankCostQ
    linarith only [hRankCostQ]
  have hSq := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_eight hε)
  have hFour := ranked_block_normalized_masks hα hα₁ Q j
  have hTail := Chen39TwoMaskedAssembly.eventual_power_exceptions hκ hc hG
  refine ⟨c,γ,κ/2,hc,hγ,half_pos hκ,hκ₁,?_⟩
  filter_upwards [hBlocks,hOld,hGap,hDensity,hSq,hFour,hTail,eventual_rough_row_count,
    eventually_ge_atTop (3 : ℕ)] with N hBlock hOld hGap hDensity hSq hFour hTail hRow hN
  let B := 3*N
  let w := smallCut B Q
  let z := roughCut B η
  let Y := powerFloor B γ
  let L := Real.log (B : ℝ)
  let t := c*(N : ℝ)/L^6
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let e := canonicalU N Q b η τ
  let d := canonicalDebit N Q b η C δ
  let fL := exactMask false Y
  let fR := exactMask true Y
  let UL := upperMask false Y Q j
  let UR := upperMask true Y Q j
  let eL (v : ℕ) := e v*UL v
  let eR (u : ℕ) := e u*UR u
  let m₀ := modelScalar B Q η τ
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B]; omega))
  have hM₀ : c₀*rankAlpha Q^2*L ≤ m₀ := hBlock.positive_model
  have hm₀ : 0 ≤ m₀ := (by positivity : 0 ≤ c₀*rankAlpha Q^2*L).trans hM₀
  have hvOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : ν q = 0 := ite_eq_right hq
  have hmOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : m q = 0 := by
    by_contra h
    exact hq (canonical_model_support h).1
  have heOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : e q = 0 := ite_eq_right hq
  have hdOut (q : ℕ) (hq : q ∉ Ioc N (2*N)) : d q = 0 := ite_eq_right hq
  have hmCap (q : ℕ) := canonical_model_bounds hBlock hc₀.le q
  have hvCap (q : ℕ) := canonical_genuine_bounds N Q q
  have hvG (q : ℕ) : |ν q| ≤ G*L := by
    rw [abs_of_nonneg (hvCap q).1]
    apply (hvCap q).2.trans
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ G by
      dsimp only [G]
      exact le_add_of_nonneg_right (by positivity)) hL.le
    simpa only [one_mul] using h
  have hmG (q : ℕ) : |m q| ≤ G*L := by
    rw [abs_of_nonneg (hmCap q).1]
    exact (hmCap q).2.trans (mul_le_mul_of_nonneg_right (by dsimp only [G]; linarith) hL.le)
  obtain ⟨hY,hYw,hζ,hζ₁,hYLog,hF⟩ := hFour
  have hF' := hF b W K η τ c₀ C δ hBlock
  refine ⟨Chen39TwoMaskedAssembly.exceptions N 210 ν m eL eR fL fR t,?_,?_⟩
  · exact hTail 210 ν m eL eR fL fR (by decide) hvOut hmOut
      (fun q hq => by dsimp only [eL]; rw [heOut q hq,zero_mul])
      (fun q hq => by dsimp only [eR]; rw [heOut q hq,zero_mul])
      (fun q _ => hvG q) (fun q _ => hmG q)
      (fun q _ => (abs_of_nonneg (exact_bounds false Y q).1).trans_le (exact_bounds false Y q).2)
      (fun q _ => (abs_of_nonneg (exact_bounds true Y q).1).trans_le (exact_bounds true Y q).2)
      (hF' false) (hF' true)
  intro s hsLo hsHi hs hGood
  obtain ⟨a,ha,hWheel⟩ := exists_wheel_row s
  let a' := (s+210-a)%210
  have ha' : a' < 210 := Nat.mod_lt _ (by decide)
  let V := density (roots s) w
  let A := rowLine N s 210 a' a
  let M := rowPair s 210 a a' (fun v => m v*fL v) (fun u => m u*fR u)
  have hA : physicalWheel N s A := fun v hv => (certified_row hWheel hv).2
  have hw : 2 ≤ w := hY.trans hYw
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hB : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr (by dsimp only [B]; omega)
  have hz : (B : ℝ)^(1/16 : ℝ) ≤ z := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)).trans
    hBlock.levels.rough_lo
  have hV : A₁/L^8 ≤ V := hDensity s w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₁/L^8).trans hV
  have hModel : P*((N : ℝ)/3360)*L^2*V ≤ M := calc
    _ = ((N : ℝ)/3360*V)*(c₀*rankAlpha Q^2*L)^2 := by dsimp only [P]; ring
    _ ≤ ((N : ℝ)/3360*V)*m₀^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM₀ 2) (by positivity)
    _ ≤ ((roughRow N s w a).card : ℝ)*m₀^2 :=
      mul_le_mul_of_nonneg_right (hRow s w a hw hBlock.small.cutoffB ha hsLo hsHi) (sq_nonneg _)
    _ ≤ _ := model_mass ha hWheel hs hYw hm₀
  let E := oldTerm s Y A false d ν + oldTerm s Y A true d m +
    gapTerm s Y Q j A false e ν + gapTerm s Y Q j A true e m
  have hOldL := hOld s Q b W K Y η τ c₀ C δ ζ L A false ν
    hBlock hC₀ hδ hY hYw le_rfl hs hA hζ hζ₁ hYLog hL.le (fun q => (hvCap q).2)
  have hOldR := hOld s Q b W K Y η τ c₀ C δ ζ (5*C^3*L) A true m
    hBlock hC₀ hδ hY hYw le_rfl hs hA hζ hζ₁ hYLog (by positivity) (fun q => (hmCap q).2)
  have hj : D₂+1 ≤ 2*j := by dsimp only [j]; omega
  have hGapL := hGap s Q b W K Y Q j η τ c₀ C δ ζ L A false ν
    hBlock hc₀.le hC₀ hδ₁ hY hYw hj hs hA hζ hζ₁ hYLog hL.le (fun q => (hvCap q).2)
  have hGapR := hGap s Q b W K Y Q j η τ c₀ C δ ζ (5*C^3*L) A true m
    hBlock hc₀.le hC₀ hδ₁ hY hYw hj hs hA hζ hζ₁ hYLog (by positivity) (fun q => (hmCap q).2)
  let Daux := (8+149*C^3)*C₂*(2*(2/ζ)^D₂/(2 : ℝ)^(2*Q))
  have hDaux : 0 ≤ Daux := by dsimp only [Daux]; positivity
  have hAux : G*Daux ≤ auxiliaryRankCost C (2*C₂) ζ Q D₂ := by
    have hC₃ : 1 ≤ C ^ (3 : ℕ) := one_le_pow₀ hC
    have hG' : G ≤ 5*C^3*2 := by dsimp only [G]; nlinarith only [hC₃]
    exact (mul_le_mul_of_nonneg_right hG' hDaux).trans_eq (by dsimp only [Daux,auxiliaryRankCost]; ring)
  have hCostTerms : E ≤ (originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C (2*C₂) ζ Q D₂)*
      (B : ℝ)*L^2*V + G*L^2*((B/z : ℕ) : ℝ) := by
    have hOldSum := add_le_add hOldL hOldR
    have hGapSum := add_le_add hGapL hGapR
    have hOld' : oldTerm s Y A false d ν + oldTerm s Y A true d m ≤
        originalRankCost C C₁ δ ζ Q D₁*(B : ℝ)*L^2*V + G*L^2*((B/z : ℕ) : ℝ) :=
      hOldSum.trans_eq (by dsimp only [originalRankCost,G,V,B,w,z,L]; ring)
    have hGap' : gapTerm s Y Q j A false e ν + gapTerm s Y Q j A true e m ≤
        (G*Daux)*((B : ℝ)*L^2*V) := hGapSum.trans_eq (by dsimp only [G,Daux,V,B,w,L]; ring)
    have hGap'' := hGap'.trans (mul_le_mul_of_nonneg_right hAux (by positivity : 0 ≤ (B : ℝ)*L^2*V))
    unfold E
    linarith only [hOld',hGap'']
  have hSquare : G*L^2*((B/z : ℕ) : ℝ) ≤ (P/40320)*(B : ℝ)*L^2*V := calc
    _ ≤ G*L^2*(ε*(B : ℝ)*V) := mul_le_mul_of_nonneg_left (hSq s w z hwB hz) (by positivity)
    _ = _ := by dsimp only [ε]; field_simp [hG.ne']
  have hCost : E ≤ P*(N : ℝ)*L^2*V/6720 := calc
    _ ≤ _ := hCostTerms
    _ ≤ (P/40320)*(B : ℝ)*L^2*V+(P/40320)*(B : ℝ)*L^2*V :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hRank (by positivity)) (sq_nonneg _)) hV₀) hSquare
    _ = _ := by dsimp only [B]; push_cast; ring
  have hMargin : 3*t ≤ M-E := calc
    _ = P*(N : ℝ)*L^2*(A₁/L^8)/6720 := by dsimp only [t,c]; field_simp [hL.ne']; ring
    _ ≤ P*(N : ℝ)*L^2*V/6720 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
    _ ≤ _ := by linarith only [hModel,hCost]
  obtain ⟨hLeft,hRight⟩ := Chen39TwoMaskedAssembly.not_exception ha ha' (by omega : s ≤ 4*N) hGood
  have hLower := Chen39TwoMaskedAssembly.row_lower s 210 a a' ν m e d fL fR UL UR
    (fun q => (hvCap q).1) (fun q => (hmCap q).1)
    (fun q => (exact_bounds false Y q).1) (fun q => (exact_bounds true Y q).1)
    (exact_le_upper hY false Q j) (exact_le_upper hY true Q j) (canonical_lower hBlock)
  have hCostsEq := costs_as_rows (s := s) (a := a) (b := a') (Y := Y) (H := Q) (j := j) hvOut hmOut heOut hdOut
  have hTrue : t ≤ rowPair s 210 a a' (fun v => ν v*fL v) (fun u => ν u*fR u) := by
    change _ ≤ rowPair s 210 a a' (fun v => ν v*fL v) (fun u => ν u*fR u) at hLower
    change _ = E at hCostsEq
    linarith only [hMargin,hLower,hCostsEq,(abs_lt.mp hLeft).1,(abs_lt.mp hRight).1]
  have hCount := hTrue.trans (genuine_mass_le_card N Q s a a' Y)
  have hDiv : t/L^2 ≤ ((witnesses N s Y).card : ℝ) := (div_le_iff₀ (sq_pos_of_pos hL)).mpr hCount
  simpa only [t,div_div,← pow_add] using hDiv

#print axioms double_chen_count

end Chen39FiveNormalizedFinal
