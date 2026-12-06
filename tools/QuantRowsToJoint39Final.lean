import QuantRowsToJoint39Assembly
import QuantRowsToJoint39DebitBudget

/-!
# Simultaneous fixed-power rough right shifts in the original Chen window

The same actual right endpoint is used in the positive convolution,
both Fourier exceptions, and each debit. All rank parameters are fixed
before taking the block scale to infinity.
-/

namespace QuantRowsToJoint39Final

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open scoped BigOperators Classical Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

private theorem debit_eq (N Q b T Y H b' : ℕ) (η τ C δ : ℝ) (A : Finset ℕ) :
    totalDebit T A (canonicalGenuine N Q) (canonicalModel N Q η τ)
      (canonicalU N Q b η τ) (canonicalDebit N Q b η C δ) (exactSelector Y)
      (QuantRowsToJoint39Auxiliary.upper Y H b') =
      jointDebit N Q b T Y H b' η τ C δ A := by
  simp only [totalDebit, jointDebit, leftDebit, rightDebit, upperDebit, sum_add_distrib, mul_assoc]

/-- For almost every target in the original window, at least
c X / (1 + log X)^6 genuine right Chen summands have both extra
right forms free of primes up to the same fixed power of X. -/
theorem fixed_power_joint_count :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
        c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤ ((fixedPowerRight X T γ).card : ℝ) := by
  obtain ⟨C₁, C₂, D₁, D₂, hC₁, hC₂, hFinite⟩ := canonical_finite_debit_budget
  obtain ⟨η, τ, c₀, Cw, c, A₀, s, K, _, _, _, _, hc₀, hCw, hc, hA₀, hRank⟩ :=
    ranked_physical_blocks
  let b := D₁ + 3
  let b' := D₂ + 1
  have hCost := eventually_rank_debit_cost hC₁ hC₂ hCw hc hc₀ hA₀
    (show (0 : ℝ) < 1 / 201600 by norm_num) s b' D₁ D₂
  obtain ⟨Q, hRankQ, hCostQ⟩ := ((hRank b).and hCost).exists
  let C := A₀ * (Q : ℝ) ^ s
  let δ := rankError Cw c Q
  have hRankQ' : 1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2 * rankAlpha Q < 1 / 262144 ∧
      1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := hRankQ
  obtain ⟨_, hα, hα', hC, hδ, hδ₁, W, hBlocks⟩ := hRankQ'
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hα']
  have hC₀ := zero_le_one.trans hC
  let γ := maskExponent (rankAlpha Q) Q b'
  let ζ := γ / 4
  let P := (c₀ * rankAlpha Q ^ 2) ^ 2
  let ε := P / (201600 * (1 + 5 * C ^ 3))
  have hε : 0 < ε := by dsimp only [ε, P]; positivity
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_six hε)
  have hAux := ranked_block_auxiliary_fourier hα hα₁ Q b'
  apply fixed_power_counts_of_debits (H := Q) (b' := b') hc₀ hC₀ hα hα₁ hBlocks
  filter_upwards [hFinite, hAux, hBlocks, hTC] with N hFinite hAux hBlock hTC
  intro T A hA B w Y
  change 2 ≤ Y ∧ Y ≤ w ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) ∧ _ at hAux
  obtain ⟨hY, hYw, hζ, hζ₁, hLog, _⟩ := hAux
  let z := roughCut B η
  let L := Real.log (B : ℝ)
  let V := density (rightRoots T) w
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr (by dsimp only [B]; have := hBlock.positive_scale; omega)
  have hz : (B : ℝ) ^ (1 / 16 : ℝ) ≤ z := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)).trans
    hBlock.levels.rough_lo
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hFinite' := hFinite T Q b W K Y Q b' η τ c₀ C δ ζ A hBlock hA hc₀.le hC₀ hδ hδ₁
    hY hYw (le_refl _) (by dsimp only [b']; omega) hζ hζ₁ hLog
  have hRankCost : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ P / 201600 := by
    change originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ _ at hCostQ
    exact hCostQ.trans_eq (by dsimp only [P]; ring)
  have hSquare : (1 + 5 * C ^ 3) * L ^ 2 * ((B / z : ℕ) : ℝ) ≤
      (P / 201600) * (B : ℝ) * L ^ 2 * V := calc
    _ ≤ (1 + 5 * C ^ 3) * L ^ 2 * (ε * (B : ℝ) * V) :=
      mul_le_mul_of_nonneg_left (hTC T w z hwB hz) (by positivity)
    _ = _ := by
      dsimp only [ε]
      have hNC : (1 + 5 * C ^ 3) ≠ 0 := by positivity
      field_simp [hNC]
  rw [debit_eq]
  calc
    _ ≤ _ := hFinite'
    _ ≤ ((P / 201600) * (B : ℝ) * L ^ 2 * V) + ((P / 201600) * (B : ℝ) * L ^ 2 * V) :=
      add_le_add (by gcongr) hSquare
    _ = _ := by ring

#print axioms fixed_power_joint_count

end QuantRowsToJoint39Final



