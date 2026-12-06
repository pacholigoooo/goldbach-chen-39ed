import Mathlib

namespace Chen39HardBranchMomentBounds

def flag (x : Bool) : ℤ := if x then 1 else 0

-- The other seven non-representative cuts follow by swapping the core or wing bits.
theorem directed_bounds (x y s t : Bool) :
    let u := flag x
    let m := flag y
    let a := flag s
    let b := flag t
    let hits := flag (x && y && (s || t));
    -1 - 2*u + m + a + b + 2*u*m + u*a + u*b - m*a - m*b - a*b ≤ hits ∧
    -1 + a + b + u*m - a*b ≤ hits ∧
    -u + u*m + u*b ≤ hits ∧
    -u + u*m + u*a + u*b - a*b ≤ hits ∧
    -a - b + u*a + u*b + m*a + m*b - a*b ≤ hits ∧
    -a + u*a + m*a - u*b - m*b + a*b ≤ hits ∧
    -a + u*a + m*a ≤ hits ∧
    0 ≤ hits ∧
    -u - m + 2*u*m + u*a + u*b + m*a + m*b - a*b ≤ 3*hits := by
  cases x <;> cases y <;> cases s <;> cases t <;> decide

-- The masks are allowed to carry information, including a true Chen left endpoint.
theorem split_target (x y s t g h : Bool) :
    flag (x && y && ((g && s) || (h && t))) =
      flag (g && !h && x && y && s) +
      flag (!g && h && x && y && t) +
      flag (g && h && x && y && (s || t)) := by
  cases x <;> cases y <;> cases s <;> cases t <;> cases g <;> cases h <;> decide

#print axioms directed_bounds
#print axioms split_target

end Chen39HardBranchMomentBounds
