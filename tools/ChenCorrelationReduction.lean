import ChenResidueTransfer
import Sol39ChenObstruction

/-!
# An inverse-moment reduction for the shared Chen summand problem

The verified modulus bound removes targets with a missing congruence match.
On the remaining targets, an upper bound for the average reciprocal of one
plus the number of genuine representations would count the exceptional targets.
The reciprocal estimate appears as an explicit hypothesis.
-/

namespace ChenCorrelationReduction

open Finset ChenResidueTransfer Sol39ChenObstruction
open scoped Classical

noncomputable def representingPrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p => LeftEndpoint p ∧ RightEndpoint (n - p))

noncomputable def R (n : ℕ) : ℕ := (representingPrimes n).card

theorem R_eq_zero_iff (n : ℕ) : R n = 0 ↔ ¬ HasRepresentation n := by
  constructor
  · intro hZero hRep
    obtain ⟨p, hp, hLeft, hRight⟩ := hRep
    have hMem : p ∈ representingPrimes n := mem_filter.mpr ⟨hp, hLeft, hRight⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨p, hMem⟩)) hZero
  · intro hFail
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hFail ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

noncomputable def matchedTargets (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
    ∀ d : ℕ, d.Coprime 30 → 7 ≤ d → (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n)

private noncomputable def failures (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)

private noncomputable def matchedFailures (X : ℕ) : Finset ℕ :=
  (matchedTargets X).filter (fun n => ¬ HasRepresentation n)

noncomputable def inverseMoment (X : ℕ) : ℝ :=
  ∑ n ∈ matchedTargets X, 1 / (1 + (R n : ℝ))

/-- An upper bound for the reciprocal sum over the targets with all required congruence matches. -/
def InverseMomentEstimate : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    inverseMoment X ≤ C * (X : ℝ) ^ (1 - η)

private theorem failures_subset (X : ℕ) :
    failures X ⊆ anyMismatch X 1 ∪ matchedFailures X := by
  intro n hn
  obtain ⟨hWindow, hSix, hFail⟩ := mem_filter.mp hn
  by_cases hMatched : ∀ d : ℕ, d.Coprime 30 → 7 ≤ d →
      (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hWindow, hSix, hMatched⟩, hFail⟩)
  · push Not at hMatched
    obtain ⟨d, hd, hSeven, hLog, hMismatch⟩ := hMatched
    exact mem_union_left _ (mem_filter.mpr ⟨hWindow, hSix, d, hd, hSeven,
      by simpa only [pow_one] using hLog, hMismatch⟩)

private theorem matched_failures_le_moment (X : ℕ) :
    ((matchedFailures X).card : ℝ) ≤ inverseMoment X := by
  have hTerm (n : ℕ) (hn : n ∈ matchedFailures X) : 1 / (1 + (R n : ℝ)) = 1 := by
    have hZero := (R_eq_zero_iff n).2 (mem_filter.mp hn).2
    simp [hZero]
  unfold inverseMoment
  calc
    _ = ∑ n ∈ matchedFailures X, 1 / (1 + (R n : ℝ)) := by
      rw [sum_congr rfl hTerm]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by positivity)

/-- The verified simultaneous matching bound leaves only the stated inverse-moment estimate. -/
theorem frozen_claim_of_inverse_moment (hMoment : InverseMomentEstimate) : FrozenClaim := by
  obtain ⟨γ, hγ, hγ₁, T, hT⟩ := simultaneous_matching 1
  obtain ⟨η, C, hη, hC, U, hU⟩ := hMoment
  let δ := min γ η
  refine ⟨δ, C + 1, lt_min hγ hη, (min_le_left γ η).trans_lt hγ₁, by positivity,
    max 1 (max T U), ?_⟩
  intro X hX
  have hTU : max T U ≤ X := (le_max_right _ _).trans hX
  have hOne : (1 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hX)
  have hBad := hT X ((le_max_left _ _).trans hTU)
  have hInverse := hU X ((le_max_right _ _).trans hTU)
  have hUnion := (card_le_card (failures_subset X)).trans
    (card_union_le (anyMismatch X 1) (matchedFailures X))
  have hCard : ((failures X).card : ℝ) ≤
      ((anyMismatch X 1).card : ℝ) + ((matchedFailures X).card : ℝ) := by exact_mod_cast hUnion
  have hPowerγ : (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left γ η) 1)
  have hPowerη : (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_right γ η) 1)
  change ((failures X).card : ℝ) ≤ (C + 1) * (X : ℝ) ^ (1 - δ)
  calc
    _ ≤ ((anyMismatch X 1).card : ℝ) + ((matchedFailures X).card : ℝ) := hCard
    _ ≤ (X : ℝ) ^ (1 - γ) + C * (X : ℝ) ^ (1 - η) :=
      add_le_add hBad ((matched_failures_le_moment X).trans hInverse)
    _ ≤ (X : ℝ) ^ (1 - δ) + C * (X : ℝ) ^ (1 - δ) :=
      add_le_add hPowerγ (mul_le_mul_of_nonneg_left hPowerη hC.le)
    _ = _ := by ring

/-- The conditional conclusion in the precise frozen statement of Task39ed11f55ca954f1bb1e72b3. -/
theorem frozen_statement_of_inverse_moment (hMoment : InverseMomentEstimate) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
        ¬∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  frozen_statement_iff.mpr (frozen_claim_of_inverse_moment hMoment)

#print axioms R_eq_zero_iff
#print axioms frozen_statement_of_inverse_moment

end ChenCorrelationReduction
