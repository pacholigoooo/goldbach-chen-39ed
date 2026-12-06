import ChenHitsLogarithmic
import ChenRightWindowReduction
import GapSixNecessary

namespace Audit7246

open Finset ChenCorrelationReduction ChenResidueTransfer
open scoped Classical

/-- The statement saved from the official 39ed task record. -/
def Desk39Spec : Prop :=
  ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧
    ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
      ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) |
        x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
          (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          Nat.Prime (x6 - x7 + (6 : ℕ)) ∧
          (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤
        x2 * ↑x4 ^ ((1 : ℝ) - x1)

example : FrozenClaim ↔ Desk39Spec := Iff.rfl

example : InverseMomentEstimate → Desk39Spec := frozen_statement_of_inverse_moment

example : Desk39Spec ↔ Sol39Chen.FrozenRightBound := Iff.rfl

theorem shared_iff_hasRepresentation (n : ℕ) : Shared n ↔ HasRepresentation n := by
  constructor
  · rintro ⟨p, q, hp, hq, hSum, hSix⟩
    have hRange : p ∈ range (n + 1) := mem_range.mpr (by omega)
    have hSub : n - p = q := by omega
    exact ⟨p, hRange, hp, hSub ▸ (show RightEndpoint q from ⟨hq, hSix⟩)⟩
  · rintro ⟨p, hp, hLeft, hRight⟩
    have hBound := mem_range.mp hp
    exact ⟨p, n - p, hLeft, hRight.1, by omega, hRight.2⟩

theorem matched_iff_hasRepresentation {n d : ℕ} (hd : n + 6 < d) :
    Matched d n ↔ HasRepresentation n :=
  (matched_iff_shared hd).trans (shared_iff_hasRepresentation n)

noncomputable def candidates (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4)

noncomputable def failures (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)

noncomputable def matchedFailures (X : ℕ) : Finset ℕ :=
  (matchedTargets X).filter (fun n => ¬ HasRepresentation n)

noncomputable def successfulReciprocal (X : ℕ) : ℝ :=
  ∑ n ∈ (matchedTargets X).filter HasRepresentation, 1 / (1 + (R n : ℝ))

theorem hits_eq_candidates_sdiff_failures (X : ℕ) :
    GoldbachChenRightWindow.RightWindowHits X = candidates X \ failures X := by
  ext n
  have hRep : GoldbachChenRightWindow.HasRepresentation n = HasRepresentation n := rfl
  simp only [GoldbachChenRightWindow.RightWindowHits, candidates, failures,
    mem_filter, mem_sdiff, hRep]
  constructor
  · rintro ⟨hWindow, hSix, hRep⟩
    exact ⟨⟨hWindow, hSix⟩, fun hFail => hFail.2.2 hRep⟩
  · rintro ⟨⟨hWindow, hSix⟩, hFail⟩
    refine ⟨hWindow, hSix, ?_⟩
    by_contra hNotRep
    exact hFail ⟨hWindow, hSix, hNotRep⟩

theorem mismatch_subset_failures (X k : ℕ) : anyMismatch X k ⊆ failures X := by
  intro n hn
  obtain ⟨hWindow, hSix, d, _, _, _, hNotMatched⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hWindow, hSix,
    fun hRep => hNotMatched (shared_implies_matched ((shared_iff_hasRepresentation n).mpr hRep) d)⟩

theorem matched_failures_subset_failures (X : ℕ) : matchedFailures X ⊆ failures X := by
  intro n hn
  obtain ⟨hMatched, hNotRep⟩ := mem_filter.mp hn
  obtain ⟨hWindow, hSix, _⟩ := mem_filter.mp hMatched
  exact mem_filter.mpr ⟨hWindow, hSix, hNotRep⟩

theorem failures_eq_union (X : ℕ) : failures X = anyMismatch X 1 ∪ matchedFailures X := by
  refine le_antisymm ?_ (union_subset (mismatch_subset_failures X 1) (matched_failures_subset_failures X))
  intro n hn
  obtain ⟨hWindow, hSix, hNotRep⟩ := mem_filter.mp hn
  by_cases hAll : ∀ d : ℕ, d.Coprime 30 → 7 ≤ d → (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hWindow, hSix, hAll⟩, hNotRep⟩)
  · push Not at hAll
    obtain ⟨d, hCoprime, hSeven, hLog, hNotMatched⟩ := hAll
    exact mem_union_left _ (mem_filter.mpr ⟨hWindow, hSix, d, hCoprime, hSeven,
      by simpa only [pow_one] using hLog, hNotMatched⟩)

theorem failures_card_eq (X : ℕ) :
    (failures X).card = (anyMismatch X 1).card + (matchedFailures X).card := by
  rw [failures_eq_union X, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro n hnMismatch hnFail
  obtain ⟨_, _, d, hCoprime, hSeven, hLog, hNotMatched⟩ := mem_filter.mp hnMismatch
  obtain ⟨_, _, hAll⟩ := mem_filter.mp (mem_filter.mp hnFail).1
  exact hNotMatched (hAll d hCoprime hSeven (by simpa only [pow_one] using hLog))

theorem inverseMoment_eq (X : ℕ) :
    inverseMoment X = ((matchedFailures X).card : ℝ) + successfulReciprocal X := by
  unfold inverseMoment successfulReciprocal
  rw [← sum_filter_add_sum_filter_not (matchedTargets X) HasRepresentation, add_comm]
  congr 1
  change ∑ n ∈ matchedFailures X, 1 / (1 + (R n : ℝ)) = ((matchedFailures X).card : ℝ)
  calc
    _ = ∑ _n ∈ matchedFailures X, (1 : ℝ) := by
      apply sum_congr rfl
      intro n hn
      simp [(R_eq_zero_iff n).mpr (mem_filter.mp hn).2]
    _ = _ := by simp

def PowerSaving (count : ℕ → ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    count X ≤ C * (X : ℝ) ^ (1 - δ)

private theorem powerSaving_mono {u v : ℕ → ℝ} (h : ∀ X, u X ≤ v X)
    (hv : PowerSaving v) : PowerSaving u := by
  obtain ⟨δ, C, hδ, hδOne, hC, X₀, hX₀⟩ := hv
  exact ⟨δ, C, hδ, hδOne, hC, X₀, fun X hX => (h X).trans (hX₀ X hX)⟩

private theorem powerSaving_add {u v : ℕ → ℝ} (hu : PowerSaving u) (hv : PowerSaving v) :
    PowerSaving (fun X => u X + v X) := by
  obtain ⟨δ, C, hδ, hδOne, hC, U, hU⟩ := hu
  obtain ⟨ε, D, hε, _, hD, V, hV⟩ := hv
  let η := min δ ε
  refine ⟨η, C + D, lt_min hδ hε, (min_le_left δ ε).trans_lt hδOne, by positivity,
    max 1 (max U V), ?_⟩
  intro X hX
  have hUV := (le_max_right 1 (max U V)).trans hX
  have hOne : (1 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr ((le_max_left 1 (max U V)).trans hX)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left δ ε) 1)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_right δ ε) 1)
  rw [add_mul]
  exact add_le_add ((hU X ((le_max_left U V).trans hUV)).trans
    (mul_le_mul_of_nonneg_left h₁ hC.le)) ((hV X ((le_max_right U V).trans hUV)).trans
    (mul_le_mul_of_nonneg_left h₂ hD.le))

theorem mismatch_saving_of_frozen (h : Desk39Spec) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ k : ℕ,
      ((anyMismatch X k).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  change PowerSaving (fun X => ((failures X).card : ℝ)) at h
  obtain ⟨δ, C, hδ, hδOne, hC, X₀, hX₀⟩ := h
  refine ⟨δ, C, hδ, hδOne, hC, X₀, fun X hX k => ?_⟩
  exact (Nat.cast_le.mpr (card_le_card (mismatch_subset_failures X k))).trans (hX₀ X hX)

theorem frozen_iff_matchedFailurePowerSaving :
    Desk39Spec ↔ PowerSaving (fun X => ((matchedFailures X).card : ℝ)) := by
  change PowerSaving (fun X => ((failures X).card : ℝ)) ↔ _
  constructor
  · exact powerSaving_mono (fun X => Nat.cast_le.mpr (card_le_card (matched_failures_subset_failures X)))
  · intro hMatched
    obtain ⟨γ, hγ, hγOne, T, hT⟩ := simultaneous_matching 1
    have hMismatch : PowerSaving (fun X => ((anyMismatch X 1).card : ℝ)) :=
      ⟨γ, 1, hγ, hγOne, zero_lt_one, T, fun X hX => by simpa using hT X hX⟩
    exact powerSaving_mono (fun X => by rw [failures_card_eq X, Nat.cast_add])
      (powerSaving_add hMismatch hMatched)

private theorem inverseMomentEstimate_iff_powerSaving :
    InverseMomentEstimate ↔ PowerSaving inverseMoment := by
  constructor
  · rintro ⟨η, C, hη, hC, U, hU⟩
    refine ⟨min η (1 / 2), C, lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      hC, max 1 U, ?_⟩
    intro X hX
    have hOne : (1 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr ((le_max_left 1 U).trans hX)
    exact (hU X ((le_max_right 1 U).trans hX)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left η (1 / 2)) 1)) hC.le)
  · rintro ⟨η, C, hη, _, hC, U, hU⟩
    exact ⟨η, C, hη, hC, U, hU⟩

theorem inverseMomentEstimate_iff_frozen_and_successfulReciprocalSaving :
    InverseMomentEstimate ↔ Desk39Spec ∧ PowerSaving successfulReciprocal := by
  constructor
  · intro hMoment
    refine ⟨frozen_statement_of_inverse_moment hMoment, powerSaving_mono (fun X => ?_)
      (inverseMomentEstimate_iff_powerSaving.mp hMoment)⟩
    rw [inverseMoment_eq X]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · rintro ⟨hFrozen, hSuccessful⟩
    apply inverseMomentEstimate_iff_powerSaving.mpr
    exact powerSaving_mono (fun X => (inverseMoment_eq X).le)
      (powerSaving_add (frozen_iff_matchedFailurePowerSaving.mp hFrozen) hSuccessful)

#print axioms GoldbachChenRightWindow.right_window_five_hits_log
#print axioms GoldbachChenRightWindow.right_window_hits_log
#print axioms ChenResidueTransfer.simultaneous_matching
#print axioms ChenCorrelationReduction.frozen_statement_of_inverse_moment
#print axioms Sol39Chen.unbounded_gap_six_chen_of_frozen
#print axioms Sol39Chen.logarithmic_many_gap_six_chen_of_frozen
#print axioms Audit7246.frozen_iff_matchedFailurePowerSaving
#print axioms Audit7246.inverseMomentEstimate_iff_frozen_and_successfulReciprocalSaving

end Audit7246
