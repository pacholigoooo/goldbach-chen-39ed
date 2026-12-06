import QuantRowsToJoint39Assembly

/-!
The convolution proof in QuantRowsToJoint39Assembly keeps the actual
six-root density in the model and debit bounds. A fixed smaller threshold
defines the same exceptional set, and the target-dependent larger threshold
retains the full density in the final count.
-/

namespace QuantRowsToJoint39RelativeCount

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open scoped Topology Classical

open private QuantRowsToJoint39Assembly.local_debit_eq
  QuantRowsToJoint39Assembly.selected_subset_joint from QuantRowsToJoint39Assembly

private theorem exceptions_antitone {N d : ℕ} {ν m u f U : ℕ → ℝ} {t t' : ℝ} (h : t ≤ t') :
    exceptions N d ν m u f U t' ⊆ exceptions N d ν m u f U t := by
  intro T hT
  obtain ⟨ab, hab, hT⟩ := mem_biUnion.mp hT
  refine mem_biUnion.mpr ⟨ab, hab, ?_⟩
  rcases mem_union.mp hT with hl | hr
  · obtain ⟨hN, he⟩ := mem_filter.mp hl
    exact mem_union_left _ (mem_filter.mpr ⟨hN, h.trans he⟩)
  · obtain ⟨hN, he⟩ := mem_filter.mp hr
    exact mem_union_right _ (mem_filter.mpr ⟨hN, h.trans he⟩)

private theorem outside_exceptions_mono (N d T : ℕ) (ν m u f U : ℕ → ℝ) (t t' : ℝ)
    (h : t ≤ t') (hGood : T ∉ exceptions N d ν m u f U t) :
    T ∉ exceptions N d ν m u f U t' := by
  intro hBad
  exact hGood (exceptions_antitone h hBad)

set_option maxRecDepth 8192 in
/-- The positive count before replacing the actual six-root product by its
uniform logarithmic lower bound. -/
theorem eventual_block_relative_counts_of_debits {Q b H b' W K : ℕ} {η τ c₀ C δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (hBlock : ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ)
    (hDebit : ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (A : Finset ℕ),
      (∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ rightWheel q) →
      let B := 3 * N
      let w := smallCut B Q
      let γ := maskExponent (rankAlpha Q) H b'
      let Y := powerFloor B γ
      let ν := canonicalGenuine N Q
      let m := canonicalModel N Q η τ
      let u := canonicalU N Q b η τ
      let v := canonicalDebit N Q b η C δ
      totalDebit T A ν m u v (exactSelector Y) (QuantRowsToJoint39Auxiliary.upper Y H b') ≤
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (B : ℝ) * Real.log (B : ℝ) ^ 2 *
          density (rightRoots T) w / 100800) :
    ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (N : ℝ) ^ (1 - savingExponent (rankAlpha Q) / 2) ∧
      ∀ T : ℕ, 5 * N ≤ 2 * T → 2 * T ≤ 7 * N → T % 6 = 4 → T ∉ E →
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (N : ℝ) * density (rightRoots T) (smallCut (3 * N) Q) / 100800 ≤
          ((jointRight N T (smallCut (3 * N) Q)
            (powerFloor (3 * N) (maskExponent (rankAlpha Q) H b'))).card : ℝ) := by
  obtain ⟨A₀, hA₀, hDensity⟩ := eventually_density_log
  let κ := savingExponent (rankAlpha Q)
  let s := c₀ * rankAlpha Q ^ 2
  let c := s ^ 2 * A₀ / 100800
  have hs : 0 < s := by dsimp only [s]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hκ : 0 < κ := by dsimp only [κ, savingExponent]; positivity
  have hPower := eventually_power_exceptions hκ hc (show 0 ≤ 5 * C ^ 3 by positivity)
  have hFour := ranked_block_auxiliary_fourier hα hα₁ H b'
  filter_upwards [hBlock, hDebit, hDensity, eventually_six_rounding, hPower, hFour,
    eventually_ge_atTop (20000 : ℕ)] with N hBlock hDebit hDensity hRound hPower hFour hN
  let B := 3 * N
  let w := smallCut B Q
  let Y := powerFloor B (maskExponent (rankAlpha Q) H b')
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  let f := exactSelector Y
  let U := QuantRowsToJoint39Auxiliary.upper Y H b'
  let L := Real.log (B : ℝ)
  let t := c * (N : ℝ) / L ^ 4
  let m₀ := modelScalar B Q η τ
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B]; omega))
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hm₀ : s * L ≤ m₀ := hBlock.positive_model
  have hm₀' : 0 ≤ m₀ := (mul_nonneg hs.le hL.le).trans hm₀
  have hmCap : m₀ ≤ (5 * C ^ 3) * L := by
    dsimp only [m₀, L, B]
    linarith only [hBlock.core.scalar, hL]
  have hνOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : ν q = 0 := by
    exact ite_eq_right hq
  have hmOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : m q = 0 := by
    change m₀ * roughWeight (2 * N) w q = 0
    rw [rough_on_block, onBlock, ite_eq_right hq, mul_zero]
  have huOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : u q = 0 := by
    exact ite_eq_right hq
  have hvOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : v q = 0 := by
    exact ite_eq_right hq
  have hmRange (q : ℕ) : 0 ≤ m q ∧ m q ≤ (5 * C ^ 3) * L := by
    have hh := rough_weight_bounds (2 * N) w q
    exact ⟨mul_nonneg hm₀' hh.1, ((mul_le_mul_of_nonneg_left hh.2 hm₀').trans_eq
      (mul_one _)).trans hmCap⟩
  obtain ⟨hY, hYw, _, _, _, hFUpper⟩ := hFour
  refine ⟨exceptions N 1050 ν m u f U t, ?_, ?_⟩
  · exact hPower 1050 ν m u f U (by decide) hνOut hmOut huOut
      (fun q _ => (abs_of_nonneg (canonical_genuine_bounds N Q q).1).trans_le
        (canonical_genuine_bounds N Q q).2)
      (fun q _ => (abs_of_nonneg (hmRange q).1).trans_le (hmRange q).2)
      (fun q _ => (abs_of_nonneg (selector_unit_interval Y q).1).trans_le
        (selector_unit_interval Y q).2)
      hBlock.fourier (hFUpper b W K η τ c₀ C δ hBlock)
  intro T hTlo hThi hTmod hGood
  obtain ⟨a, ha, bRow, hbRow, hRow⟩ := select_rows hTmod
  let V := density (rightRoots T) w
  let M := rowPair T 1050 a bRow m (fun q => m q * f q)
  let E := totalDebit T (rowLine N T 1050 a bRow) ν m u v f U
  have hV : A₀ / L ^ 6 ≤ V := hDensity T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₀ / L ^ 6).trans hV
  have hRound' : sixRounding w ≤ (N : ℝ) / 16800 * V :=
    hRound T w hw hBlock.small.cutoffB
  have hMain : s ^ 2 * ((N : ℝ) / 16800 * L ^ 2 * V) ≤ M := calc
    _ = (s * L) ^ 2 * ((N : ℝ) / 16800 * V) := by ring
    _ ≤ m₀ ^ 2 * ((N : ℝ) / 16800 * V) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs.le hL.le) hm₀ 2) (by positivity)
    _ ≤ _ := by
      apply le_trans _ (row_model_six hN hTlo hThi hw hYw hm₀' hbRow hRow)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m₀)
      change (N : ℝ) / 16800 * V ≤ (N : ℝ) / 8400 * V - sixRounding w
      linarith only [hRound']
  have hCost : E ≤ s ^ 2 * (N : ℝ) * L ^ 2 * V / 33600 := by
    have hh := hDebit T (rowLine N T 1050 a bRow) (by
      intro q hq
      obtain ⟨hqT, hqI, hpI, hqR, _⟩ := mem_rowLine.mp hq
      exact ⟨hqT, hqI, hpI, (hRow q hqT hqR).2.1⟩)
    change E ≤ s ^ 2 * (B : ℝ) * L ^ 2 * V / 100800 at hh
    apply hh.trans_eq
    dsimp only [B]
    push_cast
    ring
  let tRel := s ^ 2 * (N : ℝ) * L ^ 2 * V / 100800
  have hThreshold : t ≤ tRel := calc
    _ = s ^ 2 * (N : ℝ) * L ^ 2 * (A₀ / L ^ 6) / 100800 := by
      dsimp only [t, c]
      field_simp [hL.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
  have hGood' : T ∉ exceptions N 1050 ν m u f U t := hGood
  have hGoodRel : T ∉ exceptions N 1050 ν m u f U tRel :=
    outside_exceptions_mono N 1050 T ν m u f U t tRel hThreshold hGood'
  have hMargin : 3 * tRel ≤ M - E := by
    dsimp only [tRel]
    linarith only [hMain, hCost]
  have hCostEq := QuantRowsToJoint39Assembly.local_debit_eq (T := T) (d := 1050) (a := a) (b := bRow) (f := f) (U := U)
    hνOut hmOut huOut hvOut
  have hJ := count_of_margin ha hbRow (by omega) hGoodRel
    (canonical_genuine_bounds N Q) (fun q => (hmRange q).1)
    (selector_unit_interval Y) (fun q => (selector_bounds hY H b' q).2)
    (canonical_lower hBlock) (by
      dsimp only [M, E] at hMargin
      rw [← hCostEq] at hMargin
      linarith only [hMargin])
  have hS := card_le_card (QuantRowsToJoint39Assembly.selected_subset_joint (N := N) (Q := Q) (Y := Y)
    (a := a) (fun q hq hRow' => (hRow q hq hRow').2.1))
  have hJ' : tRel / L ^ 2 ≤ ((jointRight N T w Y).card : ℝ) :=
    ((div_le_iff₀ (sq_pos_of_pos hL)).mpr hJ).trans (Nat.cast_le.mpr hS)
  apply le_trans _ hJ'
  change s ^ 2 * (N : ℝ) * V / 100800 ≤ tRel / L ^ 2
  dsimp only [tRel]
  field_simp [hL.ne']
  exact le_rfl

#print axioms eventual_block_relative_counts_of_debits

end QuantRowsToJoint39RelativeCount
