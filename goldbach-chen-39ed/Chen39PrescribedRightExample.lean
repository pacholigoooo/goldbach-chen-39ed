import Mathlib

namespace Chen39PrescribedRightExample

set_option maxRecDepth 65000
set_option maxHeartbeats 3000000

private def chen (p : ℕ) : Bool :=
  decide (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2)

private def panel : List ℕ := [5, 11, 17, 23, 41, 47, 53, 647]

private def targets : List ℕ :=
  (List.range 4).map fun i => 936616 + i * 1050 * 83

private def hits (n : ℕ) : List ℕ :=
  panel.filter fun q =>
    decide (q + 2 ≤ n) && chen (n - q) && chen q && chen (q + 6)

theorem step_and_window :
    chen 83 = true ∧ targets.all (fun n =>
      decide (604268 + 604268 / 2 < n ∧ n ≤ 2 * 604268 ∧ n % 1050 = 16)) = true := by
  decide +kernel

theorem exact_panel_hits : targets.map hits = [[17], [47], [647], [17]] := by
  have hTargets : targets = [936616, 1023766, 1110916, 1198066] := by decide
  rw [hTargets]
  norm_num [hits, panel, chen, List.filter_cons]

end Chen39PrescribedRightExample
