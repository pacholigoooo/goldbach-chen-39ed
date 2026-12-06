import QuantRowsToJoint39Final
import QuantRowsToJoint39RelativeCount
import QuantRowsToJoint39Omega

/-!
# A logarithmic factor cutoff in the original target window

The rank choice is the one used for the fixed-power theorem. The relative
count uses the same Fourier exceptional targets. Both square tails and the
factor-count tail are then subtracted on the very same physical line.
-/

namespace QuantRowsToJoint39OmegaFinal

open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39RelativeCount QuantRowsToJoint39Omega
open scoped Topology Classical

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private QuantRowsToJoint39Final.debit_eq from QuantRowsToJoint39Final
open private QuantRowsToJoint39Assembly.jointRight_mono
  QuantRowsToJoint39Assembly.jointRight_anchor_mono from QuantRowsToJoint39Assembly

private theorem original_scale_tends : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (2 * k)] with X hX
  omega

theorem bounded_joint_subset_fixed {X T w K : ℕ} {γ : ℝ}
    (hX : 120 ≤ X) (hγ : 0 ≤ γ)
    (hw : powerFloor (3 * (3 * X / 5)) γ ≤ w) :
    boundedJoint (3 * X / 5) T w (powerFloor (3 * (3 * X / 5)) γ) K ⊆ fixedPowerRight X T γ := by
  have hB : X ≤ 3 * (3 * X / 5) := by omega
  have hCut : powerFloor X γ ≤ powerFloor (3 * (3 * X / 5)) γ :=
    Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hB) hγ)
  have hS : boundedJoint (3 * X / 5) T w (powerFloor (3 * (3 * X / 5)) γ) K ⊆
      jointRight (3 * X / 5) T w (powerFloor (3 * (3 * X / 5)) γ) := by
    apply (show boundedJoint (3 * X / 5) T w (powerFloor (3 * (3 * X / 5)) γ) K ⊆
      squarefreeJoint (3 * X / 5) T w (powerFloor (3 * (3 * X / 5)) γ) from filter_subset ..).trans
    exact filter_subset ..
  exact hS.trans
    ((QuantRowsToJoint39Assembly.jointRight_mono hCut).trans
      (QuantRowsToJoint39Assembly.jointRight_anchor_mono (hCut.trans hw)))

/-- The total number of prime factors on the two additional forms is
    strictly below a logarithmic function of the fixed horizontal rank.
    This lower count keeps the same actual six-root Euler product. -/
theorem original_rank_log_joint_count :
    ∃ (c₀ : ℝ) (b' D K₀ : ℕ), 0 < c₀ ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q b'
        let ρ := savingExponent (rankAlpha Q) / 2
        let K := logFactorCap K₀ D Q
        1 ≤ Q ∧ 0 < γ ∧ 0 < ρ ∧
        ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
          (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
          ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
            let N := 3 * X / 5
            let B := 3 * N
            let w := smallCut B Q
            let Y := powerFloor B γ
            let S := boundedJoint N T w Y K
            S ⊆ fixedPowerRight X T γ ∧
              ((c₀ * rankAlpha Q ^ 2)^2 / 604800) * (X : ℝ) * density (rightRoots T) w ≤
                (S.card : ℝ) := by
  obtain ⟨C₁, C₂, D₁, D₂, hC₁, hC₂, hFinite⟩ := canonical_finite_debit_budget
  obtain ⟨η, τ, c₀, Cw, c, A₀, s, K, _, _, _, _, hc₀, hCw, hc, hA₀, hRank⟩ :=
    ranked_physical_blocks
  obtain ⟨CΩ, DΩ, hCΩ, hBound⟩ := eventually_bounded_joint_from_relative
  let b := D₁ + 3
  let b' := D₂ + 1
  obtain ⟨K₀, hPay⟩ := log_factor_cap_pays hCΩ hc₀ DΩ b'
  have hCost := eventually_rank_debit_cost hC₁ hC₂ hCw hc hc₀ hA₀
    (show (0 : ℝ) < 1 / 201600 by norm_num) s b' D₁ D₂
  refine ⟨c₀, b', DΩ, K₀, hc₀, ?_⟩
  filter_upwards [hRank b, hCost] with Q hRankQ hCostQ
  intro γ ρ KΩ
  let C := A₀ * (Q : ℝ) ^ s
  let δ := rankError Cw c Q
  obtain ⟨hQ, hα, hα', hC, hδ, hδ₁, W, hBlocks⟩ := hRankQ
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hα']
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let ζ := γ / 4
  let P := (c₀ * rankAlpha Q ^ 2) ^ 2
  let aΩ := P / 100800
  let ε := P / (201600 * (1 + 5 * C ^ 3))
  have hγ : 0 < γ := by dsimp only [γ, maskExponent]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ, savingExponent]; positivity
  have hρ₁ : ρ ≤ 1 := by unfold ρ savingExponent; linarith only [hα₁]
  have hε : 0 < ε := by dsimp only [ε, P]; positivity
  have haΩ : 0 < aΩ := by dsimp only [aΩ, P]; positivity
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_six hε)
  have hAux := ranked_block_auxiliary_fourier hα hα₁ Q b'
  obtain ⟨_, hζData⟩ := hAux.exists
  have hζ : 0 < ζ := hζData.2.2.1
  have hζ₁ : ζ ≤ 1 := hζData.2.2.2.1
  have hBudget :
      ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (S : Finset ℕ), physicalLine N T S →
        let B := 3 * N
        let w := smallCut B Q
        let Y := powerFloor B γ
        totalDebit T S (canonicalGenuine N Q) (canonicalModel N Q η τ)
          (canonicalU N Q b η τ) (canonicalDebit N Q b η C δ) (exactSelector Y)
          (QuantRowsToJoint39Auxiliary.upper Y Q b') ≤
            P * (B : ℝ) * Real.log (B : ℝ)^2 * density (rightRoots T) w / 100800 := by
    filter_upwards [hFinite, hAux, hBlocks, hTC] with N hFinite hAux hBlock hTC
    intro T S hS B w Y
    change 2 ≤ Y ∧ Y ≤ w ∧ 0 < ζ ∧ ζ ≤ 1 ∧
      ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) ∧ _ at hAux
    obtain ⟨hY, hYw, hζ, hζ₁, hLog, _⟩ := hAux
    let z := roughCut B η
    let L := Real.log (B : ℝ)
    let V := density (rightRoots T) w
    have hwB : w ≤ B := hBlock.small.before.trans (by unfold B; omega)
    have hz : (B : ℝ) ^ (1 / 16 : ℝ) ≤ z := hBlock.sieve.z_min
    have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
      (fun p hp => (rightRoots_local T p hp).2)
    have hF := hFinite T Q b W K Y Q b' η τ c₀ C δ ζ S hBlock hS hc₀.le hC₀ hδ hδ₁
      hY hYw le_rfl (by unfold b'; omega) hζ hζ₁ hLog
    have hR : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ P / 201600 := by
      change originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ _ at hCostQ
      exact hCostQ.trans_eq (by dsimp only [P]; ring)
    have hSqr : (1 + 5 * C ^ 3) * L ^ 2 * ((B / z : ℕ) : ℝ) ≤
        (P / 201600) * (B : ℝ) * L ^ 2 * V := calc
      _ ≤ (1 + 5 * C ^ 3) * L ^ 2 * (ε * (B : ℝ) * V) :=
        mul_le_mul_of_nonneg_left (hTC T w z hwB hz) (by positivity)
      _ = _ := by
        unfold ε
        have hPos : (1 + 5 * C ^ 3) ≠ 0 := by positivity
        field_simp [hPos]
    rw [QuantRowsToJoint39Final.debit_eq]
    calc
      _ ≤ _ := hF
      _ ≤ ((P / 201600) * (B : ℝ) * L ^ 2 * V) + ((P / 201600) * (B : ℝ) * L ^ 2 * V) :=
        add_le_add (by gcongr) hSqr
      _ = _ := by change _ = P * (B : ℝ) * L^2 * V / 100800; ring
  have hRelative :=
    eventual_block_relative_counts_of_debits (H := Q) (b' := b') hc₀ hC₀ hα hα₁ hBlocks hBudget
  have hFactor := hBound ζ aΩ hζ hζ₁ haΩ
  have hPays : 12 * CΩ * (1 / ζ)^DΩ ≤ aΩ * (2 : ℝ)^KΩ := hPay Q hQ
  refine ⟨hQ, hγ, hρ, ?_⟩
  filter_upwards [original_scale_tends.eventually hRelative, original_scale_tends.eventually hFactor,
    original_scale_tends.eventually hAux, original_scale_tends.eventually hBlocks,
    eventually_ge_atTop (120 : ℕ)] with X hRelative hFactor hAux hBlock hX
  let N := 3 * X / 5
  let B := 3 * N
  let w := smallCut B Q
  let Y := powerFloor B γ
  obtain ⟨E, hE, hCount⟩ := hRelative
  have hNX : N ≤ X := by unfold N; omega
  have hXN : (X : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast (show X ≤ 3 * N by unfold N; omega)
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (sub_nonneg.mpr hρ₁))
    (by positivity)), ?_⟩
  intro T hTlo hThi hTmod hGood
  dsimp only
  have hLo : 5 * N ≤ 2 * T := by unfold N; omega
  have hHi : 2 * T ≤ 7 * N := by unfold N; omega
  obtain ⟨hY, hYw, _, _, hLog, _⟩ := hAux
  have hwB : w ≤ B := hBlock.small.before.trans (by unfold B; omega)
  have hLower : aΩ * (N : ℝ) * density (rightRoots T) w ≤ ((jointRight N T w Y).card : ℝ) := by
    calc
      _ = P * (N : ℝ) * density (rightRoots T) w / 100800 := by dsimp only [aΩ]; ring
      _ ≤ _ := hCount T hLo hHi hTmod hGood
  have hKeep := hFactor T w Y KΩ hY hYw hwB hBlock.small.cutoffB hLog hLower hPays
  have hV : 0 ≤ density (rightRoots T) w := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  refine ⟨bounded_joint_subset_fixed hX hγ.le hYw, ?_⟩
  apply le_trans _ hKeep
  have hComparison := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXN
    (show 0 ≤ P / 604800 by positivity)) hV
  apply hComparison.trans_eq
  unfold aΩ
  ring

#print axioms bounded_joint_subset_fixed
#print axioms original_rank_log_joint_count

end QuantRowsToJoint39OmegaFinal
