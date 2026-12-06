import Chen39CofactorRankDebit
import Chen39CofactorChenCore

/-! The Richert lower mass and the canonical Chen left sieve are combined
on the same physical pair. The right cofactor array is fixed for the
whole block, and only the already certified left residual uses Fourier. -/

namespace Chen39CofactorChenTransfer

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget QuantRowsToJoint39Auxiliary
open Chen39CofactorRankDebit Chen39CofactorChenCore Chen39SparseAPModel Chen39SparseAPTransfer
open scoped Classical Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

private theorem scale_tends : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2 * n)] with X hX
  unfold scale
  omega

set_option maxRecDepth 8192 in
/-- The genuine left sieve works for each right set fixed before the targets
    are inspected. It needs only a relative lower count with two rough left
    forms and four clean right forms. -/
theorem chen_fibers_of_relative_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    {targets : ℕ → Finset ℕ} {F : ℕ → ℕ → Finset ℕ}
    (hTargets : ∀ X T, T ∈ targets X → T ≤ 2 * X)
    (hBlockRight : ∀ X Z, F X Z ⊆ Ioc (scale X) (2 * scale X))
    (hCleanRight : ∀ X Z w q, w ≤ Z → q ∈ F X Z → RightClean w q)
    (hSupply : RelativeRoughSupply ε₀ targets F) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ targets X, T ∉ E →
            c * (X : ℝ) * density (rightRoots T) w ≤ ((chenFiber X T w (F X Z)).card : ℝ) := by
  obtain ⟨aR, haR, hCount⟩ := hSupply
  obtain ⟨C₁, D, hC₁, hFinite⟩ := eventually_debit_against_rough_right
  obtain ⟨R₀, hR₀, hBand⟩ := prime_product_band
  obtain ⟨A₀, hA₀, hDen⟩ := eventually_density_log
  obtain ⟨η, τ, c₀, Cw, c, A, s, K, _, _, _, _, hc₀, _, hc, hA, hRank⟩ :=
    ranked_physical_blocks
  let b := D + 3
  let r := aR * c₀ / R₀^30
  have hr : 0 < r := by unfold r; have : 0 < R₀ := zero_lt_one.trans_le hR₀; positivity
  have hRankCost := eventually_rank_left_cost (Cw := Cw) hA hc hC₁
    (show 0 < r / 12 by positivity) s D 32
  obtain ⟨Q, hBoth, hCut⟩ :=
    (((hRank b).and hRankCost).and (eventually_small_cut_exponent hε₀)).exists
  obtain ⟨hRankQ, hRankCost⟩ := hBoth
  let α := rankAlpha Q
  let κ := savingExponent α
  let ρ := κ / 2
  let C := A * (Q : ℝ)^s
  let δ := rankError Cw c Q
  let P := r * α^32
  let cT := P * A₀ / 4
  obtain ⟨_, hα, hαsmall, hC, hδ, _, W, hBlocks⟩ := hRankQ
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hαsmall; linarith only [hαsmall]
  have hκ : 0 < κ := by unfold κ savingExponent; positivity
  have hρ : 0 < ρ := half_pos hκ
  have hρ' : ρ < 1 := by unfold ρ κ savingExponent; linarith only [hα₁]
  have hP : 0 < P := by unfold P; positivity
  have hcT : 0 < cT := by unfold cT; positivity
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    (eventually_square_density_six (show 0 < P / 12 by positivity))
  refine ⟨Q, P / 8, ρ, hα, by positivity, hρ, hρ', ?_⟩
  filter_upwards [hCount, scale_tends.eventually hBlocks, scale_tends.eventually hFinite,
    scale_tends.eventually hTC, scale_tends.eventually hDen,
    scale_tends.eventually (eventually_energy_small hκ hcT), eventually_ge_atTop (480 : ℕ)] with
    X hRich hBlock hFinite hTC hDen hThresh hX B w Z
  let N := scale X
  let L := Real.log (B : ℝ)
  let z := roughCut B η
  let t := cT * (N : ℝ) / L^4
  let S := F X Z
  let R := rightWeight N S
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  let E := (range (4 * N + 1)).filter fun T => t ≤ |rowPair T 1 0 0 u R|
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [B, scale]; omega))
  have hB : X ≤ B := by dsimp [B, scale]; omega
  have hX1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hZ : Z ≤ X := by
    unfold Z powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hX1 hε₁).trans_eq (Real.rpow_one _))
  have hwZ : w ≤ Z := old_cut_le_richert (by omega) hα.le hCut
  have hSmallCut : powerFloor X α ≤ w := by
    unfold w smallCut powerFloor
    apply Nat.floor_mono
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hB) hα.le).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ B)) (by linarith only [hα]))
  have hNsmall : N ≤ X := by dsimp only [N, scale]; omega
  have hNlarge : (X : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show X ≤ 2 * N by dsimp only [N, scale]; omega)
  have hS : S ⊆ Ioc N (2 * N) := hBlockRight X Z
  obtain ⟨ht, _, hEnergySmall⟩ := hThresh
  have hEnergy := canonical_row_error_energy (c := 0) hBlock (show 0 < (1 : ℕ) by decide)
    (show 0 < (1 : ℕ) by decide) hL.le (right_weight_out hS)
    (fun q _ => (abs_of_nonneg (right_weight_bounds N S q).1).trans_le (right_weight_bounds N S q).2)
  have hE : (E.card : ℝ) < (testSize N κ : ℝ) :=
    (Chen39SignedFourier.card_abs_le_of_l2 ht hEnergy).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos ht)).mpr hEnergySmall)
  have hEN : E.card ≤ ⌊(N : ℝ)^(1 - ρ)⌋₊ := by
    have h : E.card < testSize N κ := Nat.cast_lt.mp hE
    exact Nat.lt_succ_iff.mp h
  have hEbound : (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) :=
    (Nat.cast_le.mpr hEN).trans ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNsmall) (sub_nonneg.mpr hρ'.le)))
  refine ⟨hSmallCut, hwZ, E, hEbound, ?_⟩
  intro T hT hGood
  let V := density (rightRoots T) w
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B, N]; omega)
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hV : A₀ / L^6 ≤ V := hDen T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₀ / L^6).trans hV
  have hCompare : (α / R₀)^30 * V ≤ density (rightRoots T) Z :=
    density_comparison hR₀ hBand hα hα₁ hw hwZ (hZ.trans hB) hBlock.small.small_log
  have hCard : aR * (X : ℝ) * ((α / R₀)^30 * V) ≤ ((roughFiber X T Z S).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hCompare (by positivity)).trans (hRich T hT)
  have hm₀ : (c₀ * α^2) * L ≤ modelScalar B Q η τ := hBlock.positive_model
  have hm₀₀ : 0 ≤ modelScalar B Q η τ := (mul_nonneg (mul_nonneg hc₀.le (sq_nonneg α)) hL.le).trans hm₀
  have hMain : P * (N : ℝ) * L^2 * V ≤ rowPair T 1 0 0 m R := calc
    _ ≤ P * (X : ℝ) * L^2 * V := by gcongr
    _ = (((c₀ * α^2) * L) * L) * (aR * (X : ℝ) * ((α / R₀)^30 * V)) := by
      dsimp only [P, r]
      rw [div_pow]
      ring
    _ ≤ (modelScalar B Q η τ * L) * ((roughFiber X T Z S).card : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm₀ hL.le) hCard (by positivity) (mul_nonneg hm₀₀ hL.le)
    _ ≤ _ := model_lower_fiber (Q := Q) (T := T) hS hBlock hc₀.le hwZ
  have hRank' : ((16 * C^3) * C₁ * ((δ + 18 / (2 : ℝ)^Q) / α^D)) ≤ P / 12 :=
    hRankCost.trans_eq (by unfold P; ring)
  have hSpace := hFinite T Q b W K η τ c₀ C δ S hBlock (zero_le_one.trans hC) hδ
    le_rfl hα hα₁ hS (fun q hq => hCleanRight X Z w q hwZ hq)
  have hSquare := hTC T w z hwB hBlock.sieve.z_min
  have hDebit : rowPair T 1 0 0 v R ≤ P / 2 * (N : ℝ) * L^2 * V := calc
    _ ≤ ((P / 12) * (B : ℝ) * L^2 * V) + L^2 * ((P / 12) * (B : ℝ) * V) := by
      apply hSpace.trans
      exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hSquare (sq_nonneg L))
    _ = _ := by dsimp only [B, N]; push_cast; ring
  have hTsize : t ≤ (P / 4) * (N : ℝ) * L^2 * V := calc
    _ = (P / 4) * (N : ℝ) * L^2 * (A₀ / L^6) := by
      dsimp only [t, cT]
      field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hHi := hTargets X T hT
  have hTrange : T ∈ range (4 * N + 1) := mem_range.mpr (by dsimp only [N, scale]; omega)
  have hSmallErr : -t ≤ rowPair T 1 0 0 u R :=
    (abs_lt.mp (lt_of_not_ge (fun h => hGood (mem_filter.mpr ⟨hTrange, h⟩)))).1.le
  have hTrue : (P / 4) * (N : ℝ) * L^2 * V ≤ rowPair T 1 0 0 ν R := by
    have h := genuine_lower_cofactor (T := T) (S := S) hBlock
    linarith only [h, hMain, hDebit, hTsize, hSmallErr]
  have hUpper := genuine_upper_fiber X T Q hS
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  calc
    _ ≤ (P / 8) * (2 * (N : ℝ)) * V * L^2 := by gcongr
    _ = (P / 4) * (N : ℝ) * L^2 * V := by ring
    _ ≤ _ := hTrue.trans (hUpper.trans_eq (mul_comm ..))

/-- Specialization to the true cofactor and the Richert P₃ shift. -/
theorem cofactor_chens_of_richert_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hRichert : RichertSupply ε₀) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) * density (rightRoots T) w ≤ ((commonChen X T Z w).card : ℝ) := by
  apply chen_fibers_of_relative_supply (targets := hardTargets) (F := cofactorRight) hε₀ hε₁
    (fun _ _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2) cofactor_right_block
    (fun _ _ _ _ hw hq => right_clean_of_cofactor hw hq) hRichert

#print axioms chen_fibers_of_relative_supply
#print axioms cofactor_chens_of_richert_supply

end Chen39CofactorChenTransfer
