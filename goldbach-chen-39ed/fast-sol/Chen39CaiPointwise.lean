import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Cai's corrected signed inequality for one squarefree point. A factor is
represented by its distinct logarithmic exponent. Fixed cutoffs are half-open. -/

namespace Chen39CaiPointwise

open Finset
open scoped Classical
noncomputable section

abbrev a : ℝ := 1 / 13
abbrev b : ℝ := 5 / 42
abbrev c : ℝ := 200 / 629
abbrev d : ℝ := 100 / 381

def indicator (P : Prop) : ℕ := if P then 1 else 0

def below (A : Finset ℝ) (z : ℝ) : ℕ := (A.filter (· < z)).card

def high (A : Finset ℝ) : Finset ℝ := A.filter (b ≤ ·)

def eligible (D : ℝ) (A : Finset ℝ) (x : ℝ) : ℕ :=
  (A.filter fun t => t < b ∧ t + x ≤ D - 2 * a).card

def fourMarkDebit (D : ℝ) (A : Finset ℝ) (x : ℝ) : ℕ :=
  if 2 ≤ eligible D A x then below A b - 2 else 0

def firstTwo (A : Finset ℝ) (x y : ℝ) : Prop :=
  x ∈ A ∧ y ∈ A ∧ x < y ∧ ∀ z ∈ A.erase x, y ≤ z

def s7 (A : Finset ℝ) : ℕ :=
  indicator (∃ x y, firstTwo A x y ∧ x < c ∧ c ≤ y ∧ x + 2 * y ≤ 1)

/-- Both marked exponents are exempted from the cofactor cutoff. -/
def eightPairs (A : Finset ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun (x, y) =>
    b ≤ x ∧ x < d ∧ d ≤ y ∧ x + 2 * y ≤ 1 ∧
      ∀ z ∈ (A.erase x).erase y, 1 ≤ x + y + 2 * z

def highPair (A : Finset ℝ) (z : ℝ) : ℕ :=
  indicator (∃ x y, firstTwo A x y ∧ z ≤ x ∧ x + 2 * y ≤ 1)

def positive (D : ℝ) (A : Finset ℝ) : ℕ :=
  3 + indicator (below A b = 0) + (below A b).choose 2 + ∑ x ∈ high A, eligible D A x

def debit (D : ℝ) (A : Finset ℝ) : ℕ :=
  below A c + below A d + s7 A + (eightPairs A).card +
    2 * highPair A c + 2 * highPair A d + (below A b - 2).choose 2 +
    ∑ x ∈ high A, fourMarkDebit D A x

def tail (A : Finset ℝ) : ℕ :=
  1 + indicator (below A b = 0) + indicator (below A c = 0) + indicator (below A d = 0)

private theorem cutoff_monotone (A : Finset ℝ) {z z' : ℝ} (h : z ≤ z') :
    below A z ≤ below A z' := by
  apply card_le_card
  intro x hx
  obtain ⟨hxA, hxz⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxA, hxz.trans_le h⟩

private theorem below_of_lt {A : Finset ℝ} {x z : ℝ} (hx : x ∈ A) (hz : x < z) :
    1 ≤ below A z := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hz⟩⟩

private theorem not_below_of_zero {A : Finset ℝ} {x z : ℝ} (hx : x ∈ A)
    (hzero : below A z = 0) : z ≤ x := by
  by_contra! hz
  have := below_of_lt hx hz
  omega

private theorem two_below {A : Finset ℝ} {x y z : ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) (hxz : x < z) (hyz : y < z) : 2 ≤ below A z :=
  one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hxz⟩, y, mem_filter.mpr ⟨hy, hyz⟩, hxy⟩

private theorem below_split (A : Finset ℝ) {r : ℝ} (hr : b ≤ r) :
    below A r = below A b + below (high A) r := by
  let L := A.filter (· < b)
  let H := (high A).filter (· < r)
  have hDis : Disjoint L H := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt (mem_filter.mp hx).2) (mem_filter.mp (mem_filter.mp hy).1).2
  have he : A.filter (· < r) = L ∪ H := by
    ext x
    simp only [L, H, high, mem_union, mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      rcases lt_or_ge x b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨⟨hx, h⟩, hxr⟩
    · rintro (⟨hx, hxb⟩ | ⟨⟨hx, _⟩, hxr⟩)
      · exact ⟨hx, hxb.trans_le hr⟩
      · exact ⟨hx, hxr⟩
  exact (congrArg card he).trans (card_union_of_disjoint hDis)

private theorem eligible_le (D : ℝ) (A : Finset ℝ) (x : ℝ) : eligible D A x ≤ below A b := by
  apply card_le_card
  intro t ht
  obtain ⟨htA, htb, _⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨htA, htb⟩

private theorem eligible_high_cutoffs {D x : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (he : 0 < eligible D A x) : x < d ∧ x < c := by
  obtain ⟨t, ht⟩ := card_pos.mp he
  have hm := mem_filter.mp ht
  have hta := ha t hm.1
  constructor <;> norm_num at * <;> linarith only [hD, hta, hm.2.2]

private theorem sum_indicator_below (A : Finset ℝ) (r : ℝ) :
    ∑ x ∈ A, indicator (x < r) = below A r := by
  simp only [below, indicator]
  rw [← sum_filter]
  simp

private theorem cross_paid {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40) (ha : ∀ t ∈ A, a ≤ t) :
    (∑ x ∈ high A, eligible D A x) ≤
      (∑ x ∈ high A, fourMarkDebit D A x) + below (high A) c + below (high A) d := by
  rw [← sum_indicator_below, ← sum_indicator_below, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he := eligible_le D A x
  by_cases h : 0 < eligible D A x
  · obtain ⟨hd, hc⟩ := eligible_high_cutoffs hD ha h
    simp only [indicator, ite_eq_left hc, ite_eq_left hd, fourMarkDebit]
    split <;> omega
  · omega

private theorem cross_paid_at_one {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hj : below A b = 1) :
    (∑ x ∈ high A, eligible D A x) ≤ below (high A) d := by
  rw [← sum_indicator_below]
  apply sum_le_sum
  intro x _
  have he := eligible_le D A x
  by_cases h : 0 < eligible D A x
  · have hd := (eligible_high_cutoffs hD ha h).1
    simp only [indicator, ite_eq_left hd]
    omega
  · omega

private theorem card_lt_thirteen {A : Finset ℝ} (ha : ∀ t ∈ A, a ≤ t)
    (hSum : ∑ t ∈ A, t < 1) : A.card < 13 := by
  have h := sum_le_sum (s := A) ha
  simp only [sum_const, nsmul_eq_mul] at h
  change (A.card : ℝ) * (1 / 13) ≤ ∑ t ∈ A, t at h
  by_contra! hn
  have hN : (13 : ℝ) ≤ A.card := by exact_mod_cast hn
  linarith only [hN, h, hSum]

private theorem low_balance {j : ℕ} (h1 : 1 ≤ j) (h13 : j < 13) :
    3 + j.choose 2 = 2 * j + (j - 2).choose 2 + indicator (j = 1) := by
  interval_cases j <;> norm_num [indicator, Nat.choose]

private theorem coarse_tail_bound (A : Finset ℝ) : tail A ≤ 4 := by
  unfold tail indicator
  split <;> split <;> split <;> omega

private theorem pair_case_zero {D : ℝ} {A : Finset ℝ} (hj : below A b = 0) :
    positive D A = 4 := by
  unfold positive
  have hz (x : ℝ) : eligible D A x = 0 := Nat.eq_zero_of_le_zero (hj ▸ eligible_le D A x)
  simp [hj, indicator, hz]

private theorem prefix_tail_cap {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hSum : ∑ t ∈ A, t < 1) :
    positive D A ≤ debit D A + tail A := by
  by_cases hj : below A b = 0
  · rw [pair_case_zero hj]
    have hc : 1 ≤ below A c + indicator (below A c = 0) := by
      unfold indicator
      split <;> omega
    have hd : 1 ≤ below A d + indicator (below A d = 0) := by
      unfold indicator
      split <;> omega
    unfold debit tail
    rw [show indicator (below A b = 0) = 1 from ite_eq_left hj]
    omega
  · have hj' : 1 ≤ below A b := by omega
    have hC := below_split A (show b ≤ c by norm_num)
    have hD' := below_split A (show b ≤ d by norm_num)
    have hBal := low_balance hj' (lt_of_le_of_lt (card_filter_le _ _) (card_lt_thirteen ha hSum))
    have hPay := cross_paid hD ha
    have hTail : 1 ≤ tail A := by unfold tail; omega
    unfold positive debit
    rw [show indicator (below A b = 0) = 0 from ite_eq_right hj]
    have hI : indicator (below A b = 1) ≤ 1 := by unfold indicator; split <;> omega
    omega

private theorem exists_first_two {A : Finset ℝ} (hcard : 2 ≤ A.card) :
    ∃ x y, firstTwo A x y := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' hA
  have hx : x ∈ A := min'_mem _ _
  have hTail : (A.erase x).Nonempty := card_pos.mp (by
    have := card_erase_add_one hx
    omega)
  let y := (A.erase x).min' hTail
  have hyTail : y ∈ A.erase x := min'_mem _ _
  obtain ⟨hyne, hy⟩ := mem_erase.mp hyTail
  exact ⟨x, y, hx, hy, (min'_le A y hy).lt_of_ne hyne.symm, fun z hz => min'_le _ z hz⟩

private theorem first_le {A : Finset ℝ} {x y : ℝ} (h : firstTwo A x y) {z : ℝ} (hz : z ∈ A) :
    x ≤ z := by
  by_cases he : z = x
  · rw [he]
  · exact h.2.2.1.le.trans (h.2.2.2 _ (mem_erase.mpr ⟨he, hz⟩))

private theorem first_lt_of_count {A : Finset ℝ} {x y r : ℝ} (h : firstTwo A x y)
    (hr : 0 < below A r) : x < r := by
  obtain ⟨z, hz⟩ := card_pos.mp hr
  obtain ⟨hz, hzr⟩ := mem_filter.mp hz
  exact (first_le h hz).trans_lt hzr

private theorem second_ge_of_count_one {A : Finset ℝ} {x y r : ℝ} (h : firstTwo A x y)
    (hr : below A r ≤ 1) : r ≤ y := by
  by_contra! hy
  obtain ⟨hx, hyA, hxy, _⟩ := h
  have := two_below hx hyA hxy.ne (hxy.trans hy) hy
  omega

private theorem rest_ge_of_count_two {A : Finset ℝ} {x y r : ℝ}
    (h : firstTwo A x y) (hr : below A r ≤ 2) :
    ∀ z ∈ (A.erase x).erase y, r ≤ z := by
  intro z hz
  by_contra! hzr
  obtain ⟨hzy, hzt⟩ := mem_erase.mp hz
  obtain ⟨hzx, hzA⟩ := mem_erase.mp hzt
  obtain ⟨hx, hy, hxy, hfirst⟩ := h
  have hyr := (hfirst z hzt).trans_lt hzr
  have hxr := hxy.trans hyr
  have hCard : 2 < below A r := two_lt_card.mpr
    ⟨x, mem_filter.mpr ⟨hx, hxr⟩, y, mem_filter.mpr ⟨hy, hyr⟩,
      z, mem_filter.mpr ⟨hzA, hzr⟩, hxy.ne, hzx.symm, hzy.symm⟩
  omega

private theorem erase_pair_eqs {A : Finset ℝ} {x y : ℝ} (h : firstTwo A x y) :
    A.card = ((A.erase x).erase y).card + 2 ∧
      ∑ z ∈ A, z = x + y + ∑ z ∈ (A.erase x).erase y, z := by
  obtain ⟨hx, hy, hxy, _⟩ := h
  have hy' : y ∈ A.erase x := mem_erase.mpr ⟨hxy.ne', hy⟩
  constructor
  · have h1 := card_erase_add_one hx
    have h2 := card_erase_add_one hy'
    omega
  · have h1 := sum_erase_add A id hx
    have h2 := sum_erase_add (A.erase x) id hy'
    simp only [id_eq] at h1 h2
    linarith only [h1, h2]

private theorem first_two_under_square_edge {A : Finset ℝ} {x y : ℝ}
    (h : firstTwo A x y) (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hSum : ∑ t ∈ A, t < 1) : x + 2 * y ≤ 1 := by
  let R := (A.erase x).erase y
  obtain ⟨hcard, hsplit⟩ := erase_pair_eqs h
  have hR : R.Nonempty := card_pos.mp (by dsimp [R]; omega)
  obtain ⟨z, hz⟩ := hR
  have hyz := h.2.2.2 z (mem_of_mem_erase hz)
  have hzSum : z ≤ ∑ t ∈ R, t :=
    single_le_sum (fun t ht => (show 0 ≤ a by norm_num).trans
      (ha t (mem_of_mem_erase (mem_of_mem_erase ht)))) hz
  linarith only [hyz, hzSum, hsplit, hSum]

/-- The square-root equality stays in the corrected eight term. Otherwise
the unique least unmarked factor supplies the third label below the c cutoff. -/
theorem eight_or_third_mark {A : Finset ℝ} {x y : ℝ} (hxy : firstTwo A x y)
    (hx : b ≤ x) (hxd : x < d) (hy : d ≤ y) (hEdge : x + 2 * y ≤ 1) :
    (x, y) ∈ eightPairs A ∨
      ∃ z ∈ (A.erase x).erase y, y < z ∧ z < c ∧ x + y + 2 * z < 1 ∧
        ∀ w ∈ (A.erase x).erase y, z ≤ w := by
  let R := (A.erase x).erase y
  by_cases ht : ∀ z ∈ R, 1 ≤ x + y + 2 * z
  · exact Or.inl (mem_filter.mpr
      ⟨mem_product.mpr ⟨hxy.1, hxy.2.1⟩, hx, hxd, hy, hEdge, ht⟩)
  · push Not at ht
    obtain ⟨w, hw, hwEdge⟩ := ht
    let z := R.min' ⟨w, hw⟩
    have hz : z ∈ R := min'_mem _ _
    have hzw := min'_le R w hw
    have hzs := hxy.2.2.2 _ (mem_of_mem_erase hz)
    have hed : x + y + 2 * z < 1 := by linarith only [hwEdge, hzw]
    have hzc : z < c := by norm_num at hx hy ⊢; linarith only [hx, hy, hed]
    exact Or.inr ⟨z, hz, hzs.lt_of_ne (mem_erase.mp hz).1.symm, hzc, hed, fun v hv => min'_le R v hv⟩

private theorem one_eight_from_window {A : Finset ℝ} {x y : ℝ} (h : firstTwo A x y)
    (hk : 3 ≤ A.card) (hx : b ≤ x) (hxd : x < d) (hy : d ≤ y) (hLowN : below A c ≤ 2)
    (hEdge : x + 2 * y ≤ 1) (hWin : 3 / 4 ≤ ∑ z ∈ A, z) (hSum : ∑ z ∈ A, z < 1) :
    1 ≤ (eightPairs A).card := by
  let R := (A.erase x).erase y
  obtain ⟨hCard, hSplit⟩ := erase_pair_eqs h
  change A.card = R.card + 2 at hCard
  change ∑ z ∈ A, z = x + y + ∑ z ∈ R, z at hSplit
  have hTail (z : ℝ) (hz : z ∈ R) : c ≤ z := rest_ge_of_count_two h hLowN z hz
  have hSmall : R.card ≤ 1 := by
    by_contra! hBig
    have hSumR := sum_le_sum (s := R) hTail
    simp only [sum_const, nsmul_eq_mul] at hSumR
    have hc2 : (2 : ℝ) ≤ R.card := by exact_mod_cast hBig
    have hRc : 2 * c ≤ (R.card : ℝ) * c :=
      mul_le_mul_of_nonneg_right hc2 (by norm_num)
    have hTotal : 1 < b + d + 2 * c := by norm_num
    have hRest := hRc.trans hSumR
    linarith only [hRest, hTotal, hSplit, hSum, hx, hy]
  have hR1 : R.card = 1 := by omega
  apply card_pos.mpr
  refine ⟨(x, y), mem_filter.mpr
    ⟨mem_product.mpr ⟨h.1, h.2.1⟩, hx, hxd, hy, hEdge, ?_⟩⟩
  intro z hz
  have hOnly : R = {z} := by
    have hSub : ({z} : Finset ℝ) ⊆ R := singleton_subset_iff.mpr hz
    exact (eq_of_subset_of_card_le hSub (by simp [hR1])).symm
  rw [hOnly, sum_singleton] at hSplit
  have hyz := h.2.2.2 z (mem_of_mem_erase hz)
  norm_num at hy
  linarith only [hSplit, hWin, hy, hyz]

private theorem no_low_debit {A : Finset ℝ} (hj : below A b = 0)
    (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1) :
    4 ≤ below A c + below A d + s7 A + (eightPairs A).card +
      2 * highPair A c + 2 * highPair A d := by
  obtain ⟨x, y, hxy⟩ := exists_first_two (show 2 ≤ A.card by omega)
  have hx := hxy.1
  have hxb := not_below_of_zero hx hj
  have hEdge := first_two_under_square_edge hxy hk ha hSum
  by_cases hC : c ≤ x
  · have hc : highPair A c = 1 := by
      exact ite_eq_left ⟨x, y, hxy, hC, hEdge⟩
    have hd : highPair A d = 1 := by
      exact ite_eq_left ⟨x, y, hxy, (show d ≤ c by norm_num).trans hC, hEdge⟩
    omega
  · have hxC : x < c := lt_of_not_ge hC
    have hu := below_of_lt hx hxC
    have hSeven (hU : below A c ≤ 1) : s7 A = 1 :=
      ite_eq_left ⟨x, y, hxy, hxC, second_ge_of_count_one hxy hU, hEdge⟩
    by_cases hD : d ≤ x
    · have hd : highPair A d = 1 := ite_eq_left ⟨x, y, hxy, hD, hEdge⟩
      by_cases hU : below A c ≤ 1
      · have := hSeven hU
        omega
      · omega
    · have hxD : x < d := lt_of_not_ge hD
      have hv := below_of_lt hx hxD
      have hvu := cutoff_monotone A (show d ≤ c by norm_num)
      by_cases hP : 4 ≤ below A c + below A d
      · omega
      · have hv1 : below A d ≤ 1 := by omega
        have hu2 : below A c ≤ 2 := by omega
        have hyd := second_ge_of_count_one hxy hv1
        have h8 := one_eight_from_window hxy hk hxb hxD hyd hu2 hEdge hWin hSum
        by_cases hU : below A c ≤ 1
        · have := hSeven hU
          omega
        · omega

private theorem composite_debit {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1) :
    positive D A ≤ debit D A := by
  by_cases hj : below A b = 0
  · rw [pair_case_zero hj]
    have := no_low_debit hj hk ha hWin hSum
    unfold debit
    omega
  · have hj' : 1 ≤ below A b := by omega
    have hC := below_split A (show b ≤ c by norm_num)
    have hD' := below_split A (show b ≤ d by norm_num)
    have hBal := low_balance hj' (lt_of_le_of_lt (card_filter_le _ _) (card_lt_thirteen ha hSum))
    unfold positive debit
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
        have hPay := cross_paid hD ha
        omega
      · have hPay := cross_paid_at_one hD ha h1
        omega
    · have hPay := cross_paid hD ha
      rw [show indicator (below A b = 1) = 0 from ite_eq_right h1] at hBal
      omega

/-- Corrected Cai inequality, with the four tail indicators paid only when
the companion has more than the chosen number of prime factors. -/
theorem pointwise_bound {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hWin : 3 / 4 ≤ ∑ t ∈ A, t)
    (hSum : ∑ t ∈ A, t < 1) (companionFactors budget : ℕ) :
    positive D A ≤ debit D A + 4 * indicator (A.card ≤ 2 ∧ companionFactors ≤ budget) +
      indicator (budget < companionFactors) * tail A := by
  by_cases hA : A.card ≤ 2
  · by_cases hb : companionFactors ≤ budget
    · have h := prefix_tail_cap hD ha hSum
      have ht := coarse_tail_bound A
      have h' : ¬ budget < companionFactors := by omega
      rw [show indicator (A.card ≤ 2 ∧ companionFactors ≤ budget) = 1 from ite_eq_left ⟨hA, hb⟩,
        show indicator (budget < companionFactors) = 0 from ite_eq_right h']
      omega
    · have h' : budget < companionFactors := by omega
      rw [show indicator (A.card ≤ 2 ∧ companionFactors ≤ budget) = 0 from
          ite_eq_right (fun h => hb h.2),
        show indicator (budget < companionFactors) = 1 from ite_eq_left h', mul_zero, add_zero,
        one_mul]
      exact prefix_tail_cap hD ha hSum
  · have h := composite_debit hD (show 3 ≤ A.card by omega) ha hWin hSum
    omega

#print axioms eight_or_third_mark
#print axioms pointwise_bound

end
end Chen39CaiPointwise
