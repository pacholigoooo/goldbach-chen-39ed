import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Chen39ShiftSlices

open Finset
open scoped Classical

abbrev Chen (q : ℕ) : Prop := q.Prime ∧ (q + 2).primeFactorsList.length ≤ 2

abbrev ShiftRep (S : ℕ → Prop) (h n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), S p ∧ S (n - p) ∧ S (n - p + h)

/-- Swapping the two targets reverses the shift and carries the same left endpoint. -/
theorem reversed_shift_rep_iff (S : ℕ → Prop) (h n : ℕ) :
    ShiftRep S h n ↔
      ∃ p ∈ range (n + h + 1), S p ∧ S (n + h - p) ∧ h ≤ n + h - p ∧ S (n + h - p - h) := by
  constructor
  · rintro ⟨p, hp, hP, hQ, hQh⟩
    have hBound := mem_range.mp hp
    have hForward : n + h - p = n - p + h := by omega
    have hBackward : n + h - p - h = n - p := by omega
    exact ⟨p, mem_range.mpr (by omega), hP, hForward ▸ hQh, by omega, hBackward ▸ hQ⟩
  · rintro ⟨p, hp, hP, hQh, hLower, hQ⟩
    have hBound := mem_range.mp hp
    have hForward : n + h - p = n - p + h := by omega
    have hBackward : n + h - p - h = n - p := by omega
    exact ⟨p, mem_range.mpr (by omega), hP, hBackward ▸ hQ, hForward ▸ hQh⟩

noncomputable def shiftFailures (S : ℕ → Prop) (h X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ ShiftRep S h n)

def FrozenRightBound : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((shiftFailures Chen 6 X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

set_option maxHeartbeats 1500000 in
example : FrozenRightBound ↔
    (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧
      ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 →
        ↑{x6 ∈ Finset.Icc (x4 + x4 / (2 : ℕ) + (1 : ℕ)) ((2 : ℕ) * x4) |
          x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
            (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
            Nat.Prime (x6 - x7 + (6 : ℕ)) ∧
            (x6 - x7 + (6 : ℕ) + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤
          x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  have hFilters (X : ℕ) : shiftFailures Chen 6 X =
      {n ∈ Finset.Icc (X + X / 2 + 1) (2 * X) | n % 6 = 4 ∧
        ¬∃ p ∈ Finset.range (n + 1),
          (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2} := by
    ext n
    simp only [shiftFailures, mem_filter, ShiftRep, Chen]
  simp only [FrozenRightBound, hFilters]

private theorem single_slice_bound {F : ℕ → ℝ} {H : Finset ℕ} {x α η C D : ℝ}
    (hx : 0 < x) (hC : 0 ≤ C) (hFun : ∀ h ∈ H, 0 ≤ F h) (hSix : 6 ∈ H)
    (hSize : (H.card : ℝ) ≤ D * x ^ α)
    (hAverage : (∑ h ∈ H, F h) ≤ C * (H.card : ℝ) * x ^ (1 - η)) :
    F 6 ≤ (C * D) * x ^ (1 - (η - α)) := by
  calc
    F 6 ≤ ∑ h ∈ H, F h := single_le_sum hFun hSix
    _ ≤ C * (H.card : ℝ) * x ^ (1 - η) := hAverage
    _ ≤ C * (D * x ^ α) * x ^ (1 - η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize hC) (Real.rpow_nonneg hx.le _)
    _ = (C * D) * (x ^ α * x ^ (1 - η)) := by ring
    _ = (C * D) * x ^ (1 - (η - α)) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring

/-- A shift average with saving exceeding the growth of the shift family controls its slice at six. -/
theorem frozen_of_small_shift_average (shifts : ℕ → Finset ℕ) {α η C D : ℝ}
    (hα : 0 ≤ α) (hαη : α < η) (hη : η < 1) (hC : 0 < C) (hD : 0 < D) (X₀ : ℕ)
    (hSix : ∀ X ≥ X₀, 6 ∈ shifts X)
    (hSize : ∀ X ≥ X₀, ((shifts X).card : ℝ) ≤ D * (X : ℝ) ^ α)
    (hAverage : ∀ X ≥ X₀,
      (∑ h ∈ shifts X, ((shiftFailures Chen h X).card : ℝ)) ≤
        C * ((shifts X).card : ℝ) * (X : ℝ) ^ (1 - η)) : FrozenRightBound := by
  unfold FrozenRightBound
  refine ⟨η - α, C * D, sub_pos.mpr hαη, by linarith, mul_pos hC hD, max X₀ 1, ?_⟩
  intro X hX
  have hX₀ : X₀ ≤ X := (le_max_left X₀ 1).trans hX
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  exact single_slice_bound (F := fun h => ((shiftFailures Chen h X).card : ℝ)) hXpos hC.le
    (fun _ _ => Nat.cast_nonneg _) (hSix X hX₀) (hSize X hX₀) (hAverage X hX₀)

/-- Reusing the affine image of the source's `+2` formula forces slope one. -/
theorem affine_preserving_two_and_compressing_to_six {A B x h : ℚ}
    (hTwo : A * (x + 2) + B = A * x + B + 2)
    (hSix : A * (x + h) + B = A * x + B + 6) : h = 6 := by
  have hSlope : A = 1 := by linarith [show A * (x + 2) = A * x + 2 * A by ring]
  subst A
  linarith

private theorem factors_of_two_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    ((a * b).primeFactorsList).Perm [a, b] := by
  simpa [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] using
    Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero

theorem no_six_among_witness_and_factor_primes :
    ((25 : ℕ).primeFactorsList).Perm [5, 5] ∧ ((49 : ℕ).primeFactorsList).Perm [7, 7] ∧
    ((115 : ℕ).primeFactorsList).Perm [5, 23] ∧
    ∀ a ∈ ({5, 7, 23, 47, 113} : Finset ℕ), a + 6 ∉ ({5, 7, 23, 47, 113} : Finset ℕ) := by
  exact ⟨factors_of_two_primes (a := 5) (b := 5) (by decide) (by decide),
    factors_of_two_primes (a := 7) (b := 7) (by decide) (by decide),
    factors_of_two_primes (a := 5) (b := 23) (by decide) (by decide), by decide⟩

theorem genuine_shift_witness_that_fails_simple_compression :
    ShiftRep Chen 66 70 ∧ ¬ ((47 - 3) / 11 : ℕ).Prime ∧ ¬ ((113 - 3) / 11 : ℕ).Prime := by
  obtain ⟨h25, h49, h115, _⟩ := no_six_among_witness_and_factor_primes
  have h23 : Chen 23 := ⟨by norm_num, h25.length_eq.le⟩
  have h47 : Chen 47 := ⟨by norm_num, h49.length_eq.le⟩
  have h113 : Chen 113 := ⟨by norm_num, h115.length_eq.le⟩
  exact ⟨⟨23, by decide, h23, h47, h113⟩, by decide, by decide⟩

abbrev selected (bits : ℕ → Bool) (i : ℕ) : Prop := bits i = true ∧ bits (i + 1) = false

def bitPatternSet (bits : ℕ → Bool) (q : ℕ) : Prop :=
  ∃ i : ℕ, q = 6 * i + 5 ∧ selected bits i

/-- These masks forbid an adjacent pair in the indices, hence a gap of six on the integers. -/
theorem shift_six_impossible_in_bit_pattern (bits : ℕ → Bool) (n : ℕ) :
    ¬ ShiftRep (bitPatternSet bits) 6 n := by
  rintro ⟨p, _, _, ⟨i, hi, hI⟩, ⟨j, hj, hJ⟩⟩
  have hj' : j = i + 1 := by omega
  have hFalse : bits j = false := by simpa only [hj'] using hI.2
  exact Bool.false_ne_true (hFalse.symm.trans hJ.1)

/-- The bit constraints describe the precise shared-summand predicate at every shift `6*ℓ`. -/
theorem bit_pattern_shift_iff (bits : ℕ → Bool) (k ℓ : ℕ) :
    ShiftRep (bitPatternSet bits) (6 * ℓ) (6 * k + 10) ↔
      ∃ a ≤ k, selected bits a ∧ selected bits (a + ℓ) ∧ selected bits (k - a) := by
  constructor
  · rintro ⟨p, hp, ⟨c, hc, hC⟩, ⟨a, ha, hA⟩, ⟨b, hb, hB⟩⟩
    have hP := mem_range.mp hp
    have hCA : c = k - a := by omega
    have hAB : b = a + ℓ := by omega
    exact ⟨a, by omega, hA, hAB ▸ hB, hCA ▸ hC⟩
  · rintro ⟨a, ha, hA, hB, hC⟩
    let p := 6 * (k - a) + 5
    exact ⟨p, mem_range.mpr (by dsimp [p]; omega), ⟨k - a, rfl, hC⟩,
      ⟨a, by dsimp [p]; omega, hA⟩, ⟨a + ℓ, by dsimp [p]; omega, hB⟩⟩

#print axioms frozen_of_small_shift_average
#print axioms affine_preserving_two_and_compressing_to_six
#print axioms bit_pattern_shift_iff

end Chen39ShiftSlices
