import Chen39ScaleAverage
import Chen39ZeroBoundary

/-! A trimmed lower-tail estimate for the existing sieve model suffices for 39ed. -/

namespace Chen39AveragedModel

open Finset ChenZeroTransfer Chen39ZeroBoundary
open Chen39ScaleAverage (scaleBand badChenTarget TrimmedAveragePower)

def AveragedAdaptiveModel : Prop :=
  ∃ κ σ η C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < σ ∧ σ < 1 ∧ 0 < η ∧ 0 < C ∧
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ (omitted : Finset ℕ) (ν m u v : ℕ → ℕ → ℝ), omitted.card ≤ X / 8 ∧
        (∀ Y ∈ scaleBand X \ omitted, SieveBlock (scale Y) κ (κ / 8) (ν Y) (m Y) (u Y) (v Y)) ∧
        (∑ Y ∈ scaleBand X \ omitted, ((adaptiveLowTargets Y κ σ (m Y) (v Y)).card : ℝ)) ≤
          C * (X : ℝ) ^ (2 - η)

private theorem failures_eq (X : ℕ) :
    Chen39ScaleAverage.failures badChenTarget X = ChenZeroTransfer.failures X := by
  ext n
  simp only [Chen39ScaleAverage.mem_failures, Chen39ScaleAverage.rightWindow, ChenZeroTransfer.failures,
    mem_filter, badChenTarget]

theorem trimmedAveragePower_of_averagedAdaptiveModel (h : AveragedAdaptiveModel) :
    TrimmedAveragePower badChenTarget := by
  obtain ⟨κ, σ, η, C, _, _, hσ, hσ', hη, hC, X₀, h⟩ := h
  let δ := min σ η
  refine ⟨δ, C + 2, lt_min hσ hη, (min_le_left σ η).trans_lt hσ', by positivity, max X₀ 40, ?_⟩
  intro X hX
  have h40 : 40 ≤ X := (le_max_right X₀ 40).trans hX
  have hOne : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  obtain ⟨omitted, ν, m, u, v, hOmitted, hBlock, hLow⟩ := h X ((le_max_left X₀ 40).trans hX)
  refine ⟨omitted, hOmitted, ?_⟩
  let G := scaleBand X \ omitted
  have hPoint {Y : ℕ} (hY : Y ∈ G) :
      ((Chen39ScaleAverage.failures badChenTarget Y).card : ℝ) ≤
        ((adaptiveLowTargets Y κ σ (m Y) (v Y)).card : ℝ) + (Y : ℝ) ^ (1 - σ) := by
    rw [failures_eq]
    have hY' := (mem_sdiff.mp hY).1
    rw [scaleBand, mem_Icc] at hY'
    exact failures_le_adaptive_low_add_power (by omega) hσ'.le (hBlock Y hY)
  have hError : (∑ Y ∈ G, (Y : ℝ) ^ (1 - σ)) ≤ 2 * (X : ℝ) ^ (2 - σ) := by
    simpa using Chen39ScaleAverage.sum_le_power_in_band (by omega : 3 ≤ X) hσ hσ'
      (C := 1) (by norm_num) G sdiff_subset (fun Y => (Y : ℝ) ^ (1 - σ)) (by simp)
  have hPowη : (X : ℝ) ^ (2 - η) ≤ (X : ℝ) ^ (2 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_right σ η) 2)
  have hPowσ : (X : ℝ) ^ (2 - σ) ≤ (X : ℝ) ^ (2 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left σ η) 2)
  calc
    (∑ Y ∈ G, ((Chen39ScaleAverage.failures badChenTarget Y).card : ℝ)) ≤
        ∑ Y ∈ G, (((adaptiveLowTargets Y κ σ (m Y) (v Y)).card : ℝ) + (Y : ℝ) ^ (1 - σ)) :=
      sum_le_sum fun _ hY => hPoint hY
    _ ≤ C * (X : ℝ) ^ (2 - η) + 2 * (X : ℝ) ^ (2 - σ) := by
      rw [sum_add_distrib]
      exact add_le_add hLow hError
    _ ≤ (C + 2) * (X : ℝ) ^ (2 - δ) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hPowη hC.le)
        (mul_le_mul_of_nonneg_left hPowσ (by norm_num))

theorem frozen_of_averagedAdaptiveModel (h : AveragedAdaptiveModel) : Sol39Chen.FrozenRightBound :=
  Chen39ScaleAverage.frozen_iff_trimmedAveragePower.mpr
    (trimmedAveragePower_of_averagedAdaptiveModel h)

#print axioms frozen_of_averagedAdaptiveModel

end Chen39AveragedModel
