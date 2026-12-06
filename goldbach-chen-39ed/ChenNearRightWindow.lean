import ChenNearRightRows
import ChenPowerRows

/-!
Almost every original target has two genuine Chen summands with the two
remaining shifted forms simultaneously free of primes up to c log X,
after removal of at most one forced factor five from q+8.
-/

namespace ChenNearRightWindow

open Finset Filter ChenNearRightRows
open scoped Classical

theorem near_pair_exception_power :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
        n % 6 = 4 ∧ ¬ NearPair (sieveCut c X) n).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hBox⟩ := ChenPowerRows.eventually_bad_targets_power
  obtain ⟨c, hc, hCut⟩ := primorial_fits hθ
  refine ⟨c, δ, hc, hδ, hδ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hBox, hCut] with X hRows hModuli
  let z := sieveCut c X
  obtain ⟨D, hD, _, hDsize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  have hRange : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hDsize).trans hModuli
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n =>
      n % 6 = 4 ∧ ¬ NearPair z n) ⊆ ChenPowerRows.badTargets X D := by
    intro n hn
    obtain ⟨hI, hSix, hNo⟩ := mem_filter.mp hn
    by_contra hGood
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hRow : ChenPowerRows.admissible D n a.val b.val := ⟨a.isLt, b.isLt, hCompat, hSum⟩
    have hWin : n ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hI, hSix⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqb⟩ := ChenPowerRows.represents_of_not_mem_badTargets hWin hGood hRow
    obtain ⟨hq₆, hRight, hShift⟩ := hEnd q hqb
    exact hNo ⟨p, q, hp, hq, hPQ, hq₆, fun ℓ hℓ hRange =>
      ⟨avoids_prime_cut hRight hℓ hRange, avoids_prime_cut hShift hℓ hRange⟩⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hRows D hD hRange)

end ChenNearRightWindow
