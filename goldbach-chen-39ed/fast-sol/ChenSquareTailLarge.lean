import ChenAllResidueRows

/-! Large square divisors of the shifted right endpoints. Translating into
the positive interval up to the shifted upper endpoint gives an exact
multiple count, so the square-root cutoff adds no rounding loss. -/

namespace ChenSquareTailLarge

open Finset ChenAllResidueRows
open scoped Classical

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows

/-- Removing one factor five leaves a divisor of the original integer. -/
theorem stripFive_dvd (t : ℕ) : stripFive t ∣ t := ChenAllResidueRows.strip_dvd t

theorem sq_dvd_stripFive_iff {r t : ℕ} (hr : r.Coprime 5) :
    r ^ 2 ∣ stripFive t ↔ r ^ 2 ∣ t := by
  refine ⟨fun h => h.trans (stripFive_dvd t), ?_⟩
  intro h
  by_cases ht : 5 ∣ t
  · rw [stripFive, ite_eq_left ht]
    exact (hr.pow_left 2).dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' ht])
  · simpa only [stripFive, ite_eq_right ht] using h

theorem prime_sq_dvd_stripFive_iff {r t : ℕ} (hr : r.Prime) (hFive : r ≠ 5) :
    r ^ 2 ∣ stripFive t ↔ r ^ 2 ∣ t := by
  apply sq_dvd_stripFive_iff
  apply hr.coprime_iff_not_dvd.mpr
  intro h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h with hOne | hEq
  · have hTwo := hr.two_le
    omega
  · exact hFive hEq

theorem square_divisor_le_sqrt {q B s r : ℕ} (hs : 0 < s) (hq : q ≤ B)
    (hr : r ^ 2 ∣ q + s) : r ≤ (B + s).sqrt :=
  Nat.le_sqrt'.mpr ((Nat.le_of_dvd (by omega : 0 < q + s) hr).trans (Nat.add_le_add_right hq s))

/-- The reciprocal-square tail for an integer cutoff, including empty intervals. -/
theorem sum_inv_square_Ioc_le (L R : ℕ) (hL : 0 < L) :
    (∑ r ∈ Ioc L R, 1 / (r : ℝ) ^ 2) ≤ 1 / (L : ℝ) := by
  have hSum (T : ℕ) (hT : L ≤ T) :
      (∑ r ∈ Ioc L T, 1 / (r : ℝ) ^ 2) ≤ 1 / (L : ℝ) - 1 / (T : ℝ) := by
    induction T, hT using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have htpos : 0 < (t : ℝ) := Nat.cast_pos.mpr (hL.trans_le ht)
      have hNext : 0 < (t : ℝ) + 1 := by positivity
      have hTerm : 1 / ((t : ℝ) + 1) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) := by
        calc
          _ ≤ 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
            apply one_div_le_one_div_of_le (mul_pos htpos hNext)
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (by linarith) hNext.le
          _ = _ := by
            field_simp [htpos.ne', hNext.ne']
            ring
      rw [sum_Ioc_succ_top ht, Nat.cast_succ]
      linarith only [ih, hTerm]
  by_cases hf : L ≤ R
  · exact (hSum R hf).trans (sub_le_self _ (by positivity))
  · have hEmpty : Ioc L R = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
      hf ((mem_Ioc.mp hr).1.le.trans (mem_Ioc.mp hr).2)
    rw [hEmpty, sum_empty]
    positivity

/-- Counting shifted multiples through the larger interval `[1,B+s]`. -/
theorem shifted_multiples_card_le (B s d : ℕ) (hs : 0 < s) :
    ((range (B + 1)).filter (fun q => d ∣ q + s)).card ≤ (B + s) / d := by
  rw [← Nat.card_multiples (B + s) d]
  apply card_le_card_of_injOn (fun q : ℕ => q + s - 1)
  · intro q hq
    obtain ⟨hWindow, hDiv⟩ := mem_filter.mp hq
    have hB := mem_range.mp hWindow
    refine mem_filter.mpr ⟨mem_range.mpr (by change q + s - 1 < B + s; omega), ?_⟩
    change d ∣ q + s - 1 + 1
    rwa [show q + s - 1 + 1 = q + s by omega]
  · intro q _ r _ he
    change q + s - 1 = r + s - 1 at he
    omega

noncomputable def largeSquareTail (B s R : ℕ) : Finset ℕ :=
  (range (B + 1)).filter fun q => ∃ r : ℕ, R < r ∧ r ^ 2 ∣ q + s

/-- The count allows every integer square divisor above the cutoff. -/
theorem large_square_tail_card_le {B s R : ℕ} (hs : 0 < s) (hR : 0 < R) :
    ((largeSquareTail B s R).card : ℝ) ≤ ((B + s : ℕ) : ℝ) / (R : ℝ) := by
  let S := Ioc R (B + s).sqrt
  let A (r : ℕ) := (range (B + 1)).filter (fun q => r ^ 2 ∣ q + s)
  have hSubset : largeSquareTail B s R ⊆ S.biUnion A := by
    intro q hq
    obtain ⟨hWindow, r, hRr, hSquare⟩ := mem_filter.mp hq
    have hB : q ≤ B := by have := mem_range.mp hWindow; omega
    exact mem_biUnion.mpr ⟨r, mem_Ioc.mpr ⟨hRr, square_divisor_le_sqrt hs hB hSquare⟩,
      mem_filter.mpr ⟨hWindow, hSquare⟩⟩
  calc
    _ ≤ ∑ r ∈ S, ((A r).card : ℝ) := by
      exact_mod_cast (card_le_card hSubset).trans card_biUnion_le
    _ ≤ ∑ r ∈ S, ((B + s : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
      apply sum_le_sum
      intro r hr
      have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (hR.trans (mem_Ioc.mp hr).1)
      apply (Nat.cast_le.mpr (shifted_multiples_card_le B s (r ^ 2) hs)).trans
      exact (le_div_iff₀ (pow_pos hrpos 2)).mpr (by exact_mod_cast Nat.div_mul_le_self (B + s) (r ^ 2))
    _ = ((B + s : ℕ) : ℝ) * ∑ r ∈ S, 1 / (r : ℝ) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => (mul_one_div _ _).symm)
    _ ≤ ((B + s : ℕ) : ℝ) * (1 / (R : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_square_Ioc_le R (B + s).sqrt hR) (Nat.cast_nonneg _)
    _ = _ := mul_one_div _ _

def RightLargeSquare (R q : ℕ) : Prop :=
  ∃ r : ℕ, R < r ∧ (r ^ 2 ∣ q + 6 ∨ r ^ 2 ∣ stripFive (q + 8))

noncomputable def rightSquareTail (X R : ℕ) : Finset ℕ :=
  (range (2 * X + 1)).filter (RightLargeSquare R)

theorem mem_rightSquareTail {X R q : ℕ} :
    q ∈ rightSquareTail X R ↔
      q ≤ 2 * X ∧ ∃ r : ℕ, R < r ∧ (r ^ 2 ∣ q + 6 ∨ r ^ 2 ∣ stripFive (q + 8)) := by
  simp only [rightSquareTail, RightLargeSquare, mem_filter, mem_range, Nat.lt_succ_iff]

/-- Both right shifted forms have a common explicit square-tail bound. -/
theorem right_square_tail_card_le {X R : ℕ} (hR : 0 < R) :
    ((rightSquareTail X R).card : ℝ) ≤ ((4 * X + 14 : ℕ) : ℝ) / (R : ℝ) := by
  have hSubset : rightSquareTail X R ⊆ largeSquareTail (2 * X) 6 R ∪ largeSquareTail (2 * X) 8 R := by
    intro q hq
    obtain ⟨hWindow, r, hr, hBad⟩ := mem_filter.mp hq
    rcases hBad with h6 | h8
    · exact mem_union_left _ (mem_filter.mpr ⟨hWindow, r, hr, h6⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hWindow, r, hr, h8.trans (stripFive_dvd (q + 8))⟩)
  calc
    _ ≤ ((largeSquareTail (2 * X) 6 R).card : ℝ) + ((largeSquareTail (2 * X) 8 R).card : ℝ) := by
      exact_mod_cast (card_le_card hSubset).trans (card_union_le _ _)
    _ ≤ ((2 * X + 6 : ℕ) : ℝ) / (R : ℝ) + ((2 * X + 8 : ℕ) : ℝ) / (R : ℝ) :=
      add_le_add (large_square_tail_card_le (by decide) hR) (large_square_tail_card_le (by decide) hR)
    _ = _ := by push_cast; ring

theorem right_square_tail_filter_card_le {X R : ℕ} {S : Finset ℕ}
    (hS : S ⊆ range (2 * X + 1)) (hR : 0 < R) :
    ((S.filter (RightLargeSquare R)).card : ℝ) ≤ ((4 * X + 14 : ℕ) : ℝ) / (R : ℝ) := by
  have hSubset : S.filter (RightLargeSquare R) ⊆ rightSquareTail X R := fun q hq =>
    mem_filter.mpr ⟨hS (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  exact (Nat.cast_le.mpr (card_le_card hSubset)).trans (right_square_tail_card_le hR)

#print axioms stripFive_dvd
#print axioms prime_sq_dvd_stripFive_iff
#print axioms sum_inv_square_Ioc_le
#print axioms large_square_tail_card_le
#print axioms mem_rightSquareTail
#print axioms right_square_tail_card_le
#print axioms right_square_tail_filter_card_le

end ChenSquareTailLarge
