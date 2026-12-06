import QuantRowsToJoint39WideSquarefree
import QuantRowsToJoint39WideWitness

/-! On the common physical candidate set, the two failed right tests must
be charged by their union. The overlap enters with positive sign in the
exact surviving count and in any weighted version. -/

namespace QuantRowsToJoint39Intersection

open Finset
open ChenSquareSample.ChenMinor QuantRowsToJoint39WideWheel
open Sol39Chen
open scoped Classical
noncomputable section

def badSix (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ¬ (q + 6).Prime

def badEight (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ¬ (q + 8).primeFactorsList.length ≤ 2

def doubleFailure (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ¬ (q + 6).Prime ∧ ¬ (q + 8).primeFactorsList.length ≤ 2

def bothPass (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => (q + 6).Prime ∧ (q + 8).primeFactorsList.length ≤ 2

theorem doubleFailure_eq (S : Finset ℕ) :
    doubleFailure S = badSix S ∩ badEight S := by
  ext q
  simp only [doubleFailure, badSix, badEight, mem_filter, mem_inter]
  tauto

theorem weighted_balance (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ q ∈ badSix S, w q) + (∑ q ∈ badEight S, w q) + (∑ q ∈ bothPass S, w q) =
      (∑ q ∈ S, w q) + (∑ q ∈ doubleFailure S, w q) := by
  simp only [badSix, badEight, bothPass, doubleFailure, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases h₆ : (q + 6).Prime <;> by_cases h₈ : (q + 8).primeFactorsList.length ≤ 2 <;>
    simp [h₆, h₈]

theorem count_balance (S : Finset ℕ) :
    ((badSix S).card : ℝ) + (badEight S).card + (bothPass S).card =
      (S.card : ℝ) + (doubleFailure S).card := by
  simpa using weighted_balance S (fun _ => 1)

theorem strict_budget_iff (S : Finset ℕ) :
    ((badSix S).card : ℝ) + (badEight S).card <
        (S.card : ℝ) + (doubleFailure S).card ↔ (bothPass S).Nonempty := by
  rw [← count_balance, ← Finset.card_pos, ← Nat.cast_pos (α := ℝ)]
  constructor <;> intro h <;> linarith only [h]

/-- Any verified lower bound on the common failed part can be added to the
reference mass. This implies a true witness as soon as the signed surplus is
strictly positive. -/
theorem exists_of_weighted_budget {S : Finset ℕ} {w : ℕ → ℝ} {H D₆ D₈ I : ℝ}
    (hS : H ≤ ∑ q ∈ S, w q)
    (h₆ : (∑ q ∈ badSix S, w q) ≤ D₆)
    (h₈ : (∑ q ∈ badEight S, w q) ≤ D₈)
    (hI : I ≤ ∑ q ∈ doubleFailure S, w q)
    (hBudget : D₆ + D₈ < H + I) :
    ∃ q ∈ bothPass S, 0 < w q := by
  have hBalance := weighted_balance S w
  have hPos : 0 < ∑ q ∈ bothPass S, w q := by
    linarith only [hBalance, hS, h₆, h₈, hI, hBudget]
  by_contra! h
  exact (not_le_of_gt hPos) (sum_nonpos h)

/-- Positivity on a single selected squarefree wide row supplies one shared
right endpoint with both tests and the original left Chen anchor. -/
theorem wide_representation_of_budget {X T r : ℕ} {γ H D₆ D₈ I : ℝ}
    (hS : H ≤ ((wideSquarefreeFixedPowerRight X T γ r).card : ℝ))
    (h₆ : ((badSix (wideSquarefreeFixedPowerRight X T γ r)).card : ℝ) ≤ D₆)
    (h₈ : ((badEight (wideSquarefreeFixedPowerRight X T γ r)).card : ℝ) ≤ D₈)
    (hI : I ≤ ((doubleFailure (wideSquarefreeFixedPowerRight X T γ r)).card : ℝ))
    (hBudget : D₆ + D₈ < H + I) : HasRepresentation T := by
  let S := wideSquarefreeFixedPowerRight X T γ r
  have hs : ((badSix S).card : ℝ) + (badEight S).card <
      (S.card : ℝ) + (doubleFailure S).card := by linarith only [hS, h₆, h₈, hI, hBudget]
  obtain ⟨q, hq⟩ := (strict_budget_iff S).mp hs
  obtain ⟨hqS, h₆, h₈⟩ := mem_filter.mp hq
  have hQ : q ∈ wideFixedPowerRight X T γ r := (mem_filter.mp hqS).1
  obtain ⟨_, hpI, hCq, hCp, _⟩ := mem_filter.mp
    (show q ∈ wideJointRight (3 * X / 5) T (powerFloor X γ) (powerFloor X γ) r from hQ)
  have hSub : T - (T - q) = q := by
    have hLo := (mem_Ioc.mp hpI).1
    omega
  refine ⟨T - q, mem_range.mpr (by omega), hCp, ?_⟩
  rw [hSub]
  exact ⟨hCq, h₆, h₈⟩

#print axioms weighted_balance
#print axioms strict_budget_iff
#print axioms exists_of_weighted_budget
#print axioms wide_representation_of_budget

end
end QuantRowsToJoint39Intersection