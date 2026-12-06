import Chen39CaiPhysicalPointwise
import Batteries.Tactic.OpenPrivate

/-! The fourth marked prime is paired with the third small prime, as in the
exact Cai term. The signed inequality also restricts the companion debit
to points for which the unshifted companion has at most two factors. -/

namespace Chen39CaiExactFourMark

open Finset Chen39CaiPointwise Chen39CaiPhysicalPointwise
open scoped Classical
noncomputable section

open private eligible_le eligible_high_cutoffs sum_indicator_below below_split low_balance
  card_lt_thirteen pair_case_zero no_low_debit cross_paid_at_one exists_first_two
  first_lt_of_count second_ge_of_count_one not_below_of_zero first_two_under_square_edge
  from Chen39CaiPointwise
open private physical_sum_bounds from Chen39CaiPhysicalPointwise

def eligibleFactors (D : ℝ) (A : Finset ℝ) (x : ℝ) : Finset ℝ :=
  A.filter fun t => t < b ∧ t + x ≤ D - 2 * a

theorem exact_four_marks {D x u v : ℝ} {A : Finset ℝ}
    (hu : u ∈ eligibleFactors D A x) (hv : v ∈ eligibleFactors D A x) (hne : v ≠ u) :
    (((eligibleFactors D A x).erase u).erase v).card = eligible D A x - 2 := by
  have hu' := card_erase_add_one hu
  have hv' := card_erase_add_one (mem_erase.mpr ⟨hne, hv⟩)
  have hSame : (eligibleFactors D A x).card = eligible D A x := rfl
  rw [← hSame]
  omega

def exactDebit (D : ℝ) (A : Finset ℝ) : ℕ :=
  below A c + below A d + s7 A + (eightPairs A).card +
    2 * highPair A c + 2 * highPair A d + (below A b - 2).choose 2 +
    ∑ x ∈ high A, (eligible D A x - 2)

private theorem cross_exact {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) :
    (∑ x ∈ high A, eligible D A x) ≤
      (∑ x ∈ high A, (eligible D A x - 2)) + below (high A) c + below (high A) d := by
  rw [← sum_indicator_below, ← sum_indicator_below, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : 0 < eligible D A x
  · obtain ⟨hd, hc⟩ := eligible_high_cutoffs hD ha he
    simp only [indicator, ite_eq_left hc, ite_eq_left hd]
    omega
  · omega

private theorem exact_eq_of_card_le_two {D : ℝ} {A : Finset ℝ} (hA : A.card ≤ 2) :
    exactDebit D A = debit D A := by
  have hLow : below A b ≤ 2 := (card_filter_le _ _).trans hA
  have he (x : ℝ) : eligible D A x - 2 = fourMarkDebit D A x := by
    have hE := (eligible_le D A x).trans hLow
    simp [fourMarkDebit, Nat.sub_eq_zero_of_le hE, Nat.sub_eq_zero_of_le hLow]
  unfold exactDebit debit
  rw [sum_congr rfl (fun x _ => he x)]

private theorem composite_exact {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1) :
    positive D A ≤ exactDebit D A := by
  by_cases hj : below A b = 0
  · rw [pair_case_zero hj]
    have hBase := no_low_debit hj hk ha hWin hSum
    unfold exactDebit
    omega
  · have hj' : 1 ≤ below A b := by omega
    have hC := below_split A (show b ≤ c by norm_num)
    have hD' := below_split A (show b ≤ d by norm_num)
    have hBal := low_balance hj' (lt_of_le_of_lt (card_filter_le _ _) (card_lt_thirteen ha hSum))
    unfold positive exactDebit
    rw [show indicator (below A b = 0) = 0 from ite_eq_right hj]
    by_cases h1 : below A b = 1
    · rw [show indicator (below A b = 1) = 1 from ite_eq_left h1] at hBal
      by_cases hc : below (high A) c = 0
      · obtain ⟨x, y, hxy⟩ := exists_first_two (show 2 ≤ A.card by omega)
        have hxb := first_lt_of_count hxy (show 0 < below A b by omega)
        have hyb := second_ge_of_count_one hxy (show below A b ≤ 1 by omega)
        have hyc := not_below_of_zero (mem_filter.mpr ⟨hxy.2.1, hyb⟩) hc
        have hxC := hxb.trans_le (show b ≤ c by norm_num)
        have hEdge := first_two_under_square_edge hxy hk ha hSum
        have h7 : s7 A = 1 := ite_eq_left ⟨x, y, hxy, hxC, hyc, hEdge⟩
        have hPay := cross_exact hD ha
        omega
      · have hPay := cross_paid_at_one hD ha h1
        omega
    · have hPay := cross_exact hD ha
      rw [show indicator (below A b = 1) = 0 from ite_eq_right h1] at hBal
      omega

theorem pointwise_bound_exact {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hWin : 3 / 4 ≤ ∑ t ∈ A, t)
    (hSum : ∑ t ∈ A, t < 1) (companionFactors budget : ℕ) :
    positive D A ≤ exactDebit D A + 4 * indicator (A.card ≤ 2 ∧ companionFactors ≤ budget) +
      indicator (A.card ≤ 2 ∧ budget < companionFactors) * tail A := by
  by_cases hA : A.card ≤ 2
  · simpa only [exact_eq_of_card_le_two hA, and_iff_right hA] using
      pointwise_bound hD ha hWin hSum companionFactors budget
  · have hComp := composite_exact hD (show 3 ≤ A.card by omega) ha hWin hSum
    omega

theorem pointwise_original_exact {X q : ℕ} {D : ℝ} (hX : 32 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) (hD : D ≤ 19 / 40)
    (hSq : Squarefree (q + 2)) (hCut : ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13)
    (budget : ℕ) :
    let A := exponents X (q + 2)
    let k := (q + 6).primeFactorsList.length
    positive D A ≤ exactDebit D A + 4 * indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ k ≤ budget) +
      indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ budget < k) * tail A := by
  intro A k
  obtain ⟨hL, hU⟩ := mem_Ioc.mp hq
  have hXL : 1 < X := by omega
  obtain ⟨hWin, hSum⟩ := physical_sum_bounds (show 16 ≤ X by omega)
    (show X ≤ 2 * (q + 2) by omega) (show q + 2 < X by omega) hSq
  have hLow : ∀ t ∈ A, a ≤ t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have he := (exponent_cut_iff (u := 1) hXL (Nat.prime_of_mem_primeFactors hr).pos
      (show 0 < 13 by decide)).mpr (by simpa only [pow_one] using hCut r hr)
    exact he
  have hr := pointwise_bound_exact hD hLow hWin hSum k budget
  rw [exponents_card hXL hSq] at hr
  exact hr

#print axioms exact_four_marks
#print axioms pointwise_bound_exact
#print axioms pointwise_original_exact

end
end Chen39CaiExactFourMark
