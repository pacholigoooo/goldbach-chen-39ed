import Mathlib.Tactic.SplitIfs

namespace Chen39WuMatchedMarks

/-- Counts of factors below three ordered cutoffs are `l`, `b`, and `a`. -/
def scoreCap (l b a : Int) : Int :=
  4 - (if 0 < l then 1 else 0) - a - b
    + (if 2 ≤ l then 2 * l - 3 + 2 * (b - l) else if l = 1 then b - 1 else 0)
    - (if a = 0 then 2 else 0) - (if b = 0 then 2 else 0)
    - (if a = 1 then 1 else 0) - (if l = 0 ∧ b = 1 ∧ a ≤ 2 then 1 else 0)

/-- This nonnegative correction is available on points with at least three factors. -/
def recovered (l b a : Int) : Int :=
  if 2 ≤ l then a - b
  else if l = 1 ∨ b = 0 then max 0 (a - 2)
  else if b = 1 then max 0 (a - 3)
  else a + b - 4

theorem exact_charge {l b a : Int} (h₀ : 0 ≤ l) (h₁ : l ≤ b) (h₂ : b ≤ a) :
    scoreCap l b a + recovered l b a = 0 ∧ 0 ≤ recovered l b a := by
  unfold scoreCap recovered
  split_ifs <;> omega

theorem zero_on_two {l b a : Int} (h₀ : 0 ≤ l) (h₁ : l ≤ b) (h₂ : b ≤ a)
    (h₃ : a ≤ 2) : recovered l b a = 0 := by
  unfold recovered
  split_ifs <;> omega

#print axioms exact_charge
#print axioms zero_on_two

end Chen39WuMatchedMarks
