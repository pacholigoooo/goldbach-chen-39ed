import ChenSquareTailSlice
import ChenSquareTailLarge
import ChenQuadLocalLoss

namespace ChenSquareTailAggregate

open Finset Filter ChenSquareSample.BrunCut ChenQuadBrunOverlap
open ChenSquareTailSlice ChenSquareTailLarge
open scoped Classical

noncomputable def cleanBad (n w L : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q =>
    (Clean w q ∧ Clean w (q + 2) ∧ Clean w (n - q) ∧ Clean w (n - q + 2)) ∧
    ∃ r : ℕ, r.Prime ∧ L < r ∧
      (r ^ 2 ∣ q + 6 ∨ r ^ 2 ∣ ChenAllResidueRows.stripFive (q + 8))

private def middlePrimes (L R : ℕ) : Finset ℕ := (Ioc L R).filter Nat.Prime

private noncomputable def middleSlices (n w L R s : ℕ) : Finset ℕ :=
  (middlePrimes L R).biUnion fun r => cleanSquareSlice n w r s

private theorem middleSlices_card_le {X n w L R s : ℕ} (hn : n % 6 = 4) (hNX : n ≤ 2 * X)
    (hW : 2 ≤ w) (hL : 0 < L) (hR : R ^ 2 ≤ X) :
    ((middleSlices n w L R s).card : ℝ) ≤
      648 * quadPenalty (n + 2) * (X : ℝ) / ((L : ℝ) * Real.log ((w : ℝ) + 1) ^ 4) +
        (R : ℝ) * (w : ℝ) ^ 2080 := by
  let P := middlePrimes L R
  let K := 648 * quadPenalty (n + 2) * (X : ℝ) / Real.log ((w : ℝ) + 1) ^ 4
  let E := (w : ℝ) ^ 2080
  have hP : P ⊆ Ioc L R := filter_subset _ _
  have hK : 0 ≤ K := by
    dsimp [K]
    have h := zero_le_one.trans (one_le_quadPenalty (n + 2))
    positivity
  have hLog : 0 < Real.log ((w : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (show 1 < w + 1 by omega))
  have hPCount : P.card ≤ R :=
    (card_le_card hP).trans (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
  have hOne (r : ℕ) (hr : r ∈ P) :
      ((cleanSquareSlice n w r s).card : ℝ) ≤ K * (1 / (r : ℝ) ^ 2) + E := by
    obtain ⟨hrI, hrP⟩ := mem_filter.mp hr
    have hrR := (mem_Ioc.mp hrI).2
    have hrPower : r ^ 2 ≤ X := (Nat.pow_le_pow_left hrR 2).trans hR
    have hrPos : 0 < (r : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hrP.pos) _
    have hSize : (n : ℝ) / (r : ℝ) ^ 2 + 1 ≤ (3 * (X : ℝ)) / (r : ℝ) ^ 2 := by
      have hN : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hNX
      have hR' : (r : ℝ) ^ 2 ≤ X := by exact_mod_cast hrPower
      calc
        _ = ((n : ℝ) + (r : ℝ) ^ 2) / (r : ℝ) ^ 2 := by rw [add_div, div_self hrPos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hN, hR']) hrPos.le
    have hPenalty := zero_le_one.trans (one_le_quadPenalty (n + 2))
    have hMain : 216 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) * quadPenalty (n + 2) /
        Real.log ((w : ℝ) + 1) ^ 4 ≤ K * (1 / (r : ℝ) ^ 2) := calc
      _ ≤ 216 * ((3 * (X : ℝ)) / (r : ℝ) ^ 2) * quadPenalty (n + 2) /
          Real.log ((w : ℝ) + 1) ^ 4 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by norm_num)) hPenalty)
        (pow_nonneg hLog.le 4)
      _ = _ := by dsimp only [K]; ring
    exact (clean_square_slice_card_le (s := s) hn hrP hW).trans
      (add_le_add hMain (le_refl ((w : ℝ) ^ 2080)))
  have hRecip : (∑ r ∈ P, 1 / (r : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)).trans ?_
    exact sum_inv_square_Ioc_le L R hL
  calc
    _ ≤ ∑ r ∈ P, ((cleanSquareSlice n w r s).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ r ∈ P, (K * (1 / (r : ℝ) ^ 2) + E) := sum_le_sum hOne
    _ = K * (∑ r ∈ P, 1 / (r : ℝ) ^ 2) + (P.card : ℝ) * E := by
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ K * (1 / (L : ℝ)) + (R : ℝ) * E :=
      add_le_add (mul_le_mul_of_nonneg_left hRecip hK)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hPCount) (by dsimp [E]; positivity))
    _ = _ := by dsimp only [K, E]; ring

/-- Two square-progressions for each middle prime and one unweighted large tail. -/
theorem clean_bad_card_le {X n w L R : ℕ} (hn : n % 6 = 4) (hNX : n ≤ 2 * X)
    (hW : 2 ≤ w) (hL : 0 < L) (hR0 : 0 < R) (hR : R ^ 2 ≤ X) :
    ((cleanBad n w L).card : ℝ) ≤
      1296 * quadPenalty (n + 2) * (X : ℝ) / ((L : ℝ) * Real.log ((w : ℝ) + 1) ^ 4) +
        2 * (R : ℝ) * (w : ℝ) ^ 2080 + (4 * (X : ℝ) + 14) / (R : ℝ) := by
  let S₆ := middleSlices n w L R 6
  let S₈ := middleSlices n w L R 8
  have hSub : cleanBad n w L ⊆ S₆ ∪ S₈ ∪ rightSquareTail X R := by
    intro q hq
    obtain ⟨hqRange, hForms, r, hrP, hrL, hSquare⟩ := mem_filter.mp hq
    by_cases hrR : R < r
    · exact mem_union.mpr (Or.inr (mem_rightSquareTail.mpr
        ⟨(Nat.lt_succ_iff.mp (mem_range.mp hqRange)).trans hNX, r, hrR, hSquare⟩))
    · have hrMid : r ∈ middlePrimes L R := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrL, le_of_not_gt hrR⟩, hrP⟩
      apply mem_union.mpr ∘ Or.inl
      rcases hSquare with h₆ | h₈
      · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨r, hrMid, mem_filter.mpr ⟨hqRange, h₆, hForms⟩⟩))
      · have h₈' : r ^ 2 ∣ q + 8 := h₈.trans (stripFive_dvd (q + 8))
        exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨r, hrMid, mem_filter.mpr ⟨hqRange, h₈', hForms⟩⟩))
  have hUnion : ((cleanBad n w L).card : ℝ) ≤
      (S₆.card : ℝ) + (S₈.card : ℝ) + ((rightSquareTail X R).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h₆ := middleSlices_card_le (s := 6) hn hNX hW hL hR
  have h₈ := middleSlices_card_le (s := 8) hn hNX hW hL hR
  have hTail := right_square_tail_card_le (X := X) (R := R) hR0
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hTail
  change (S₆.card : ℝ) ≤ _ at h₆
  change (S₈.card : ℝ) ≤ _ at h₈
  refine hUnion.trans ?_
  exact (add_le_add (add_le_add h₆ h₈) hTail).trans_eq (by ring)

end ChenSquareTailAggregate
