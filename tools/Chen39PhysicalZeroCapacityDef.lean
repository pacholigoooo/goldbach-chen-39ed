import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Common statement of the capacity input, with only Mathlib dependencies. -/

namespace Chen39PhysicalZeroCapacity

open Finset Filter
open scoped Classical

def primePairs (X : ℕ) : Finset ℕ :=
  (range X).filter (fun q => q.Prime ∧ (q + 6).Prime)

def Bound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ((primePairs X).card : ℝ) * Real.log (X : ℝ)^2 ≤ K * X

end Chen39PhysicalZeroCapacity
