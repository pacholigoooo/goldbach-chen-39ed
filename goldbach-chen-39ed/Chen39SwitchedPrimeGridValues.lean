import Chen39SwitchedPrimeGridCertificate
import Mathlib.Tactic

namespace Chen39SwitchedPrimeGridValues

open Chen39SwitchedPrimeGridCertificate Lean Elab Tactic

def advance (B S start : ℕ) (state : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => state
  | k+1 => step B S (start+k) (advance B S start state k)

theorem extend_run {B S k d : ℕ} {u v : ℕ × ℕ} (h : run B S k = u)
    (hv : advance B S k u d = v) : run B S (k+d) = v := by
  have he (j : ℕ) : run B S (k+j) = advance B S k (run B S k) j := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg (step B S (k+j)) ih
  rw [he d,h,hv]

/-- Compute candidate block endpoints, then prove each short block by kernel
reduction. The generated proof contains no trusted evaluation oracle. -/
elab "check_switch_grid " n:num : tactic => do
  let count := n.getNat
  let mut pos := 0
  let mut state : Nat × Nat := (0,0)
  let mut prev := mkIdent (Name.mkSimple "grid_block_0")
  evalTactic (← `(tactic| have $prev : run 11000 1000000000000 0 = (0,0) := rfl))
  while pos < count do
    let size := min 64 (count-pos)
    let endPos := pos+size
    let before := state
    for k in [pos:endPos] do
      state := step 11000 1000000000000 k state
    let start := Syntax.mkNumLit (toString pos)
    let stop := Syntax.mkNumLit (toString endPos)
    let len := Syntax.mkNumLit (toString size)
    let leftH := Syntax.mkNumLit (toString before.1)
    let leftV := Syntax.mkNumLit (toString before.2)
    let rightH := Syntax.mkNumLit (toString state.1)
    let rightV := Syntax.mkNumLit (toString state.2)
    let next := mkIdent (Name.mkSimple s!"grid_block_{endPos}")
    evalTactic (← `(tactic|
      have $next : run 11000 1000000000000 $stop = ($rightH,$rightV) := by
        have hv : advance 11000 1000000000000 $start ($leftH,$leftV) $len = ($rightH,$rightV) := by
          decide +kernel
        exact extend_run $prev hv))
    pos := endPos
    prev := next
  evalTactic (← `(tactic| exact $prev))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem grid_at_point091 :
    run 11000 1000000000000 7999 = (546548495510,547660995696) := by
  check_switch_grid 7999

theorem grid_at_one_eleventh :
    run 11000 1000000000000 8002 = (546706398559,548262354984) := by
  have hv : advance 11000 1000000000000 7999 (546548495510,547660995696) 3 =
      (546706398559,548262354984) := by decide +kernel
  exact extend_run grid_at_point091 hv

#print axioms grid_at_point091
#print axioms grid_at_one_eleventh

end Chen39SwitchedPrimeGridValues
