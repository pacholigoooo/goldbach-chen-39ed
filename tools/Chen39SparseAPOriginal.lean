import Chen39SparseAPModel
import Chen39OneDimensionalTransfer

/-!
# A sparse progression input for the frozen 39ed window

Every right coefficient is fixed on its physical block before targets
are chosen. Only the signed tests on target subsets of `testSize` remain
as an analytic input.
-/

namespace Chen39SparseAPOriginal

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor Sol39Chen
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Auxiliary
open Chen39LeftUpperAP Chen39SparseAPTransfer Chen39SparseAPModel
open scoped Classical Topology

def RightTests (θ η τ c₁ : ℝ) (Q b b' : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let B := 3 * N
    let w := smallCut B Q
    let Y := powerFloor B (maskExponent (rankAlpha Q) Q b')
    let t := c₁ * (N : ℝ) / Real.log (B : ℝ)^4
    let H := testSize N (savingExponent (rankAlpha Q))
    let m₀ := modelScalar B Q η τ
    let Ref := fun q => canonicalGenuine N Q q * exactSelector Y q
    let Model := fun q => canonicalModel N Q η τ q * exactSelector Y q
    ∃ R : ℕ → ℝ,
      (∀ q, 0 ≤ R q ∧ R q ≤ Ref q) ∧ (∀ q, R q ≠ 0 → ChenPrime (q + 6)) ∧
      ∀ a < 1050, ∀ c < 1050, ∀ S ⊆ targetRow N a c, S.card = H →
        -(H : ℝ) * t ≤ ∑ T ∈ S, testDeficit N w b Q T 1050 a c m₀ θ R Model

private theorem original_tends : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2 * n)] with X hX
  omega

private theorem row_zero_of_no_representation {N Q T d a c Y : ℕ} {R : ℕ → ℝ}
    (hR : ∀ q, 0 ≤ R q ∧ R q ≤ canonicalGenuine N Q q * exactSelector Y q)
    (hTrue : ∀ q, R q ≠ 0 → ChenPrime (q + 6)) (hNo : ¬ HasRepresentation T) :
    rowPair T d a c (canonicalGenuine N Q) R = 0 := by
  have hOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : canonicalGenuine N Q q = 0 :=
    ite_eq_right hq
  have hZero (q : ℕ) (hν : canonicalGenuine N Q q = 0) : R q = 0 :=
    le_antisymm (by simpa only [hν, zero_mul] using (hR q).2) (hR q).1
  rw [rowPair_eq_sum_line hOut (fun q hq => hZero q (hOut q hq))]
  apply sum_eq_zero
  intro q hq
  by_contra h
  obtain ⟨hν, hRnonzero⟩ := mul_ne_zero_iff.mp h
  have hp := (canonical_genuine_support hν).2.2.1
  have hqC := (canonical_genuine_support (fun he => hRnonzero (hZero q he))).2.2.1
  have hqT := (mem_rowLine.mp hq).1
  apply hNo
  refine ⟨T - q, mem_range.mpr (by omega), hp, ?_⟩
  rw [Nat.sub_sub_self hqT]
  exact ⟨hqC, hTrue q hRnonzero⟩

private theorem card_cover_by_rows (G : Finset ℕ) (d H : ℕ) (B : ℕ × ℕ → Finset ℕ)
    (hRow : ∀ a < d, ∀ c < d, (B (a, c)).card ≤ H)
    (hCover : ∀ T ∈ G, ∃ a < d, ∃ c < d, T ∈ B (a, c)) :
    G.card ≤ d^2 * H := by
  let rows := (range d) ×ˢ (range d)
  have hG : G ⊆ rows.biUnion B := by
    intro T hT
    obtain ⟨a, ha, c, hc, h⟩ := hCover T hT
    exact mem_biUnion.mpr ⟨(a, c), mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hc⟩, h⟩
  calc
    _ ≤ (rows.biUnion B).card := card_le_card hG
    _ ≤ ∑ ac ∈ rows, (B ac).card := card_biUnion_le
    _ ≤ ∑ _ac ∈ rows, H := by
      apply sum_le_sum
      intro ac hac
      obtain ⟨ha, hc⟩ := mem_product.mp hac
      exact hRow _ (mem_range.mp ha) _ (mem_range.mp hc)
    _ = _ := by simp [rows, pow_two]

set_option maxRecDepth 8192 in
/-- The signed right progression test implies the frozen claim at the
    same physical scale and with actual witnesses. The block parameters
    are selected before the test is imposed. -/
theorem frozen_of_sparse_right_tests {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Q b b' : ℕ) (η τ c₁ : ℝ), RightTests θ η τ c₁ Q b b' → FrozenRightBound := by
  obtain ⟨Q, b, W, K, b', η, τ, c₀, C, δ, c₁, _, hC, hδ, hκ, hModel⟩ :=
    eventual_ap_model_and_budget hθ
  refine ⟨Q, b, b', η, τ, c₁, ?_⟩
  intro hTest
  let κ := savingExponent (rankAlpha Q)
  let ρ := min (κ / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hκ) (by norm_num)
  have hρ' : ρ < 1 := (min_le_right ..).trans_lt (by norm_num)
  refine ⟨ρ, (1050 : ℝ)^2, hρ, hρ', by positivity, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [original_tends.eventually hModel, original_tends.eventually hTest,
    eventually_ge_atTop (120 : ℕ)] with X hModel hTest hX
  let N := 3 * X / 5
  let B := 3 * N
  let w := smallCut B Q
  let Y := powerFloor B (maskExponent (rankAlpha Q) Q b')
  let L := Real.log (B : ℝ)
  let t := c₁ * (N : ℝ) / L^4
  let H := testSize N κ
  let m₀ := modelScalar B Q η τ
  let Ref := fun q => canonicalGenuine N Q q * exactSelector Y q
  let Model := fun q => canonicalModel N Q η τ q * exactSelector Y q
  obtain ⟨hBlock, ht, hH, hSmall, hMargin⟩ := hModel
  obtain ⟨R, hR, hTrue, hTests⟩ := hTest
  have hRef (q : ℕ) : Ref q ≤ canonicalGenuine N Q q :=
    mul_le_of_le_one_right (canonical_genuine_bounds N Q q).1 (selector_unit_interval Y q).2
  have hROut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : R q = 0 :=
    le_antisymm (((hR q).2.trans (hRef q)).trans_eq (ite_eq_right hq)) (hR q).1
  have hRBound (q : ℕ) (_ : q ∈ Ioc N (2 * N)) : |R q| ≤ L := by
    rw [abs_of_nonneg (hR q).1]
    exact ((hR q).2.trans (hRef q)).trans (canonical_genuine_bounds N Q q).2
  let rowBad := fun ac : ℕ × ℕ =>
    (targetRow N ac.1 ac.2).filter (fun T => rowPair T 1050 ac.1 ac.2 (canonicalGenuine N Q) R = 0)
  have hRow (a : ℕ) (ha : a < 1050) (c : ℕ) (hc : c < 1050) :
      (rowBad (a, c)).card ≤ ⌊(N : ℝ)^(1 - κ / 2)⌋₊ := by
    have hRowSub : targetRow N a c ⊆ range (4 * N + 1) := filter_subset ..
    have h : (rowBad (a, c)).card < H := by
      refine true_row_exceptions_of_sparse_ap (J := 1) (L := L) (θ := θ) hBlock hC hδ
        (by decide) ha (Real.log_natCast_nonneg B) ht hH hRowSub hROut
        (fun q => by simpa only [one_mul] using hR q) hRBound hSmall ?_ (hTests a ha c hc)
      intro T hT
      simpa only [mul_one] using hMargin a ha c hc T hT
    exact Nat.lt_succ_iff.mp h
  let Bad := (Icc (X + X / 2 + 1) (2 * X)).filter (fun T => T % 6 = 4 ∧ ¬ HasRepresentation T)
  have hCover (T : ℕ) (hT : T ∈ Bad) : ∃ a < 1050, ∃ c < 1050, T ∈ rowBad (a, c) := by
    change T ∈ (Icc (X + X / 2 + 1) (2 * X)).filter _ at hT
    obtain ⟨hI, hmod, hNo⟩ := mem_filter.mp hT
    obtain ⟨hLo, hHi⟩ := mem_Icc.mp hI
    obtain ⟨a, ha, c, hc, hRow⟩ := select_rows hmod
    have hRowMem : T ∈ targetRow N a c := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by dsimp only [N]; omega), by dsimp only [N]; omega,
        by dsimp only [N]; omega, hmod, hRow⟩
    exact ⟨a, ha, c, hc, mem_filter.mpr ⟨hRowMem, row_zero_of_no_representation hR hTrue hNo⟩⟩
  have hCard : Bad.card ≤ 1050 ^ 2 * ⌊(N : ℝ)^(1 - κ / 2)⌋₊ :=
    card_cover_by_rows Bad 1050 _ rowBad hRow hCover
  have hNx : N ≤ X := by unfold N; omega
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hFloor : (⌊(N : ℝ)^(1 - κ / 2)⌋₊ : ℝ) ≤ (X : ℝ)^(1 - ρ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans
      ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by unfold N; omega))
        (sub_le_sub_left (min_le_left (κ / 2) (1 / 2)) 1)).trans
          (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNx)
            (sub_nonneg.mpr hρ'.le)))
  have hBound : (Bad.card : ℝ) ≤ (1050 : ℝ)^2 * (X : ℝ)^(1 - ρ) := calc
    _ ≤ ((1050 ^ 2 * ⌊(N : ℝ)^(1 - κ / 2)⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.mpr hCard
    _ ≤ _ := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hFloor (sq_nonneg (1050 : ℝ))
  exact hBound

/-- On a compatible wheel row the reflection cuts out one literal interval
    and the stipulated residue class. This also holds when the interval is empty. -/
theorem compatible_row_interval {N T a c : ℕ} (hC : compatible T a c) :
    rowLine N T 1050 a c =
      (Icc (max (N + 1) (T - 2 * N)) (min (2 * N) (T - (N + 1)))).filter
        (fun q => q % 1050 = c) := by
  ext q
  rw [mem_rowLine, mem_filter, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hqT, hq, hp, hc, _⟩
    obtain ⟨hqLo, hqHi⟩ := mem_Ioc.mp hq
    obtain ⟨hpLo, hpHi⟩ := mem_Ioc.mp hp
    exact ⟨⟨⟨by omega, by omega⟩, hqHi, by omega⟩, hc⟩
  · rintro ⟨⟨⟨hqLo, hLo⟩, hqHi, hHi⟩, hc⟩
    have hqT : q ≤ T := by omega
    exact ⟨hqT, mem_Ioc.mpr ⟨by omega, hqHi⟩, mem_Ioc.mpr ⟨by omega, by omega⟩,
      hc, (hC q hqT hc).1⟩

noncomputable def maximalRight (N Q Y q : ℕ) : ℝ :=
  if ChenPrime (q + 6) then canonicalGenuine N Q q * exactSelector Y q else 0

theorem maximal_right_bounds (N Q Y q : ℕ) :
    0 ≤ maximalRight N Q Y q ∧
      maximalRight N Q Y q ≤ canonicalGenuine N Q q * exactSelector Y q ∧
      (maximalRight N Q Y q ≠ 0 → ChenPrime (q + 6)) := by
  have hNonneg := mul_nonneg (canonical_genuine_bounds N Q q).1 (selector_unit_interval Y q).1
  by_cases h : ChenPrime (q + 6)
  · exact ⟨by simpa only [maximalRight, ite_eq_left h] using hNonneg,
      by rw [maximalRight, ite_eq_left h], fun _ => h⟩
  · rw [maximalRight, ite_eq_right h]
    exact ⟨le_rfl, hNonneg, fun hz => (hz rfl).elim⟩

/-- Although the divisor expansion is signed, the resulting left mask is
    nonnegative. Thus the maximal true array is sufficient for testing any
    proposed nonnegative dominated array. -/
theorem maximal_right_ap_test {N Q Y T w b : ℕ} {A : Finset ℕ} {R : ℕ → ℝ}
    (hw : 2 ≤ w) (hA : ∀ q ∈ A, q ≤ T)
    (hR : ∀ q, 0 ≤ R q ∧ R q ≤ canonicalGenuine N Q q * exactSelector Y q)
    (hTrue : ∀ q, R q ≠ 0 → ChenPrime (q + 6)) :
    apTest A w b Q T R ≤ apTest A w b Q T (maximalRight N Q Y) := by
  rw [ap_test_exact hw hA, ap_test_exact hw hA]
  apply sum_le_sum
  intro q _
  have hU : 0 ≤ leftUpper w b Q (T - q) :=
    (show 0 ≤ leftClean w (T - q) by unfold leftClean ind; split_ifs <;> norm_num).trans
      (left_clean_le_upper hw b Q (T - q))
  apply mul_le_mul_of_nonneg_left _ hU
  by_cases h : ChenPrime (q + 6)
  · simpa only [maximalRight, ite_eq_left h] using (hR q).2
  · rw [maximalRight, ite_eq_right h]
    exact (not_ne_iff.mp (fun hq => h (hTrue q hq))).le

#print axioms frozen_of_sparse_right_tests
#print axioms compatible_row_interval
#print axioms maximal_right_bounds
#print axioms maximal_right_ap_test

end Chen39SparseAPOriginal
