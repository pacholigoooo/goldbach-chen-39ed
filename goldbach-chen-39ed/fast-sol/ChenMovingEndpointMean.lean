import ChenMovingEndpointBound
import ChenQuadLocalMean

namespace ChenMovingEndpointMean

open Finset ChenMovingEndpointBound ChenTrimmedShiftMoments ChenQuadBrunOverlap
open scoped Classical

open private ChenMovingEndpointBound.gap_positive_le_cap from ChenMovingEndpointBound

/-- The ordered penalty in the actual right family also admits a linear-in-cap
bound. The pointwise log-log bound is preferable for some sparse families. -/
theorem penalty_sum_le_linear_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ,
      penaltySum H ≤ C * ((H : ℝ) + 2) * ((rightEndpointsUpTo H).card : ℝ) := by
  obtain ⟨B, hB, hMean⟩ := ChenQuadLocalMean.quad_penalty_pair_sum_le
  refine ⟨2 * B, by positivity, fun H => ?_⟩
  let Q := rightEndpointsUpTo H
  let f (q r : ℕ) : ℝ := if q < r then quadPenalty (r - q) else 0
  have hOrd := hMean Q H (fun q hq r hr hlt => by
    obtain ⟨_, hCap, hSix⟩ := ChenMovingEndpointBound.gap_positive_le_cap hq
      (mem_erase.mpr ⟨ne_of_gt hlt, hr⟩)
    simpa only [endpointGap, max_eq_right hlt.le, min_eq_left hlt.le] using And.intro hCap hSix)
  have hFlip : (∑ q ∈ Q, ∑ r ∈ Q, f r q) = ∑ q ∈ Q, ∑ r ∈ Q, f q r := sum_comm
  have hCount : penaltySum H = 2 * (∑ q ∈ Q, ∑ r ∈ Q.filter (q < ·), quadPenalty (r - q)) := by
    calc
      _ = ∑ q ∈ Q, ∑ r ∈ Q, if r ≠ q then quadPenalty (endpointGap q r) else 0 := by
        apply sum_congr rfl
        intro q _
        have hErase : Q.erase q = Q.filter (fun r => r ≠ q) := by
          ext r
          simp only [mem_erase, mem_filter, and_comm]
        rw [hErase, sum_filter]
      _ = ∑ q ∈ Q, ∑ r ∈ Q, (f q r + f r q) := by
        apply sum_congr rfl
        intro q _
        apply sum_congr rfl
        intro r _
        rcases lt_trichotomy q r with h | rfl | h
        · simp [f, endpointGap, h, max_eq_right h.le, min_eq_left h.le, h.not_gt, ne_of_gt h]
        · simp [f]
        · simp [f, endpointGap, h, max_eq_left h.le, min_eq_right h.le, h.not_gt, ne_of_lt h]
      _ = _ := by
        simp only [sum_add_distrib]
        rw [hFlip, ← two_mul]
        simp only [f, ← sum_filter]
  rw [hCount]
  exact (mul_le_mul_of_nonneg_left hOrd (by norm_num)).trans_eq (by ring)

end ChenMovingEndpointMean
