import Chen39CaiExactFourMark

namespace Chen39CaiSlidingEight

open Finset Chen39CaiPointwise Chen39CaiPhysicalPointwise
open scoped Classical
noncomputable section

open private cutoff_monotone below_of_lt not_below_of_zero sum_indicator_below
  card_lt_thirteen low_balance exists_first_two first_lt_of_count second_ge_of_count_one
  rest_ge_of_count_two erase_pair_eqs first_two_under_square_edge from Chen39CaiPointwise
open private physical_sum_bounds from Chen39CaiPhysicalPointwise

structure Cuts where
  middle : ℝ
  edge : ℝ
  middle_le_edge : middle ≤ edge
  edge_le_c : edge ≤ c
  quarter_le_edge : 1 / 4 ≤ edge
  exclude_four : 1 < middle + edge + 2 * c

def shiftedCuts : Cuts where
  middle := 23 / 200
  edge := d
  middle_le_edge := by norm_num
  edge_le_c := by norm_num
  quarter_le_edge := by norm_num
  exclude_four := by norm_num

private def high (C : Cuts) (A : Finset ℝ) : Finset ℝ := A.filter (C.middle ≤ ·)

private def eligible (C : Cuts) (D : ℝ) (A : Finset ℝ) (x : ℝ) : ℕ :=
  (A.filter fun t => t < C.middle ∧ t + x ≤ D - 2 * a).card

def positive (C : Cuts) (D : ℝ) (A : Finset ℝ) : ℕ :=
  3 + indicator (below A C.middle = 0) + (below A C.middle).choose 2 +
    ∑ x ∈ high C A, eligible C D A x

/-- Only the ordered two smallest factors of a three-factor point are charged. -/
def eight (C : Cuts) (A : Finset ℝ) : ℕ :=
  indicator (∃ x y, firstTwo A x y ∧ C.middle ≤ x ∧ x < C.edge ∧ C.edge ≤ y ∧
    x + 2 * y ≤ 1 ∧ A.card = 3 ∧ ∀ z ∈ (A.erase x).erase y, c ≤ z ∧ 1 ≤ x + y + 2 * z)

def debit (C : Cuts) (D : ℝ) (A : Finset ℝ) : ℕ :=
  below A c + below A C.edge + s7 A + eight C A +
    2 * highPair A c + 2 * highPair A C.edge + (below A C.middle - 2).choose 2 +
    ∑ x ∈ high C A, (eligible C D A x - 2)

def tail (C : Cuts) (A : Finset ℝ) : ℕ :=
  1 + indicator (below A C.middle = 0) + indicator (below A c = 0) +
    indicator (below A C.edge = 0)

private theorem below_split_at (C : Cuts) (A : Finset ℝ) {r : ℝ} (hr : C.middle ≤ r) :
    below A r = below A C.middle + below (high C A) r := by
  let L := A.filter (· < C.middle)
  let H := (high C A).filter (· < r)
  have hDis : Disjoint L H := disjoint_left.mpr fun _ hx hy =>
    (not_le_of_gt (mem_filter.mp hx).2) (mem_filter.mp (mem_filter.mp hy).1).2
  have hUnion : A.filter (· < r) = L ∪ H := by
    ext x
    simp only [L, H, high, mem_union, mem_filter]
    constructor
    · rintro ⟨hx, hxr⟩
      rcases lt_or_ge x C.middle with hl | hh
      · exact Or.inl ⟨hx, hl⟩
      · exact Or.inr ⟨⟨hx, hh⟩, hxr⟩
    · rintro (⟨hx, hxl⟩ | ⟨⟨hx, _⟩, hxr⟩)
      · exact ⟨hx, hxl.trans_le hr⟩
      · exact ⟨hx, hxr⟩
  exact (congrArg card hUnion).trans (card_union_of_disjoint hDis)

private theorem eligible_le_below (C : Cuts) (D : ℝ) (A : Finset ℝ) (x : ℝ) :
    eligible C D A x ≤ below A C.middle := by
  apply card_le_card
  intro t ht
  obtain ⟨htA, htB, _⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨htA, htB⟩

private theorem eligible_crosses_two_cutoffs {C : Cuts} {D x : ℝ} {A : Finset ℝ}
    (hD : D ≤ 19 / 40) (ha : ∀ t ∈ A, a ≤ t) (h : 0 < eligible C D A x) :
    x < C.edge ∧ x < c := by
  obtain ⟨t, ht⟩ := card_pos.mp h
  obtain ⟨htA, _, htX⟩ := mem_filter.mp ht
  have htA' := ha t htA
  have hx : x < 1 / 4 := by
    norm_num at htA' htX ⊢
    linarith only [htA', htX, hD]
  exact ⟨hx.trans_le C.quarter_le_edge, hx.trans_le (C.quarter_le_edge.trans C.edge_le_c)⟩

private theorem cross_paid {C : Cuts} {D : ℝ} {A : Finset ℝ}
    (hD : D ≤ 19 / 40) (ha : ∀ t ∈ A, a ≤ t) :
    (∑ x ∈ high C A, eligible C D A x) ≤
      (∑ x ∈ high C A, (eligible C D A x - 2)) + below (high C A) c + below (high C A) C.edge := by
  rw [← sum_indicator_below, ← sum_indicator_below, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases he : 0 < eligible C D A x
  · obtain ⟨hxE, hxC⟩ := eligible_crosses_two_cutoffs hD ha he
    simp only [indicator, ite_eq_left hxE, ite_eq_left hxC]
    omega
  · omega

private theorem cross_paid_at_one {C : Cuts} {D : ℝ} {A : Finset ℝ}
    (hD : D ≤ 19 / 40) (ha : ∀ t ∈ A, a ≤ t) (hj : below A C.middle = 1) :
    (∑ x ∈ high C A, eligible C D A x) ≤ below (high C A) C.edge := by
  rw [← sum_indicator_below]
  apply sum_le_sum
  intro x _
  have hE := eligible_le_below C D A x
  by_cases he : 0 < eligible C D A x
  · have hxE := (eligible_crosses_two_cutoffs hD ha he).1
    simp only [indicator, ite_eq_left hxE]
    omega
  · omega

private theorem positive_at_zero {C : Cuts} {D : ℝ} {A : Finset ℝ}
    (hj : below A C.middle = 0) : positive C D A = 4 := by
  have hEligible (x : ℝ) : eligible C D A x = 0 :=
    Nat.eq_zero_of_le_zero (hj ▸ eligible_le_below C D A x)
  simp [positive, hj, indicator, hEligible]

private theorem one_eight {C : Cuts} {A : Finset ℝ} {x y : ℝ} (h : firstTwo A x y)
    (hk : 3 ≤ A.card) (hx : C.middle ≤ x) (hxE : x < C.edge) (hy : C.edge ≤ y)
    (hLow : below A c ≤ 2) (hEdge : x + 2 * y ≤ 1)
    (hWin : 3 / 4 ≤ ∑ z ∈ A, z) (hSum : ∑ z ∈ A, z < 1) : eight C A = 1 := by
  let R := (A.erase x).erase y
  obtain ⟨hCard, hSplit⟩ := erase_pair_eqs h
  change A.card = R.card + 2 at hCard
  change ∑ z ∈ A, z = x + y + ∑ z ∈ R, z at hSplit
  have hLarge (z : ℝ) (hz : z ∈ R) : c ≤ z := rest_ge_of_count_two h hLow z hz
  have hR : R.card ≤ 1 := by
    by_contra! hBig
    have hSumR := sum_le_sum (s := R) hLarge
    simp only [sum_const, nsmul_eq_mul] at hSumR
    have hTwo : (2 : ℝ) ≤ R.card := by exact_mod_cast hBig
    have hBound := (mul_le_mul_of_nonneg_right hTwo (show 0 ≤ c by norm_num)).trans hSumR
    linarith only [hBound, C.exclude_four, hSplit, hSum, hx, hy]
  have hR1 : R.card = 1 := by omega
  apply ite_eq_left
  refine ⟨x, y, h, hx, hxE, hy, hEdge, by omega, ?_⟩
  intro z hz
  refine ⟨hLarge z hz, ?_⟩
  have hSingle : R = {z} := by
    have hSub : ({z} : Finset ℝ) ⊆ R := singleton_subset_iff.mpr hz
    exact (eq_of_subset_of_card_le hSub (by simp [hR1])).symm
  rw [hSingle, sum_singleton] at hSplit
  have hyz := h.2.2.2 z (mem_of_mem_erase hz)
  linarith only [hSplit, hWin, hy, hyz, C.quarter_le_edge]

private theorem no_low_debit {C : Cuts} {A : Finset ℝ} (hj : below A C.middle = 0)
    (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1) :
    4 ≤ below A c + below A C.edge + s7 A + eight C A + 2 * highPair A c + 2 * highPair A C.edge := by
  obtain ⟨x, y, hxy⟩ := exists_first_two (show 2 ≤ A.card by omega)
  have hEdge := first_two_under_square_edge hxy hk ha hSum
  by_cases hC : c ≤ x
  · have hc : highPair A c = 1 := ite_eq_left ⟨x, y, hxy, hC, hEdge⟩
    have he : highPair A C.edge = 1 := ite_eq_left ⟨x, y, hxy, C.edge_le_c.trans hC, hEdge⟩
    omega
  · have hxC := lt_of_not_ge hC
    have hu := below_of_lt hxy.1 hxC
    have hSeven (hU : below A c ≤ 1) : s7 A = 1 :=
      ite_eq_left ⟨x, y, hxy, hxC, second_ge_of_count_one hxy hU, hEdge⟩
    by_cases hE : C.edge ≤ x
    · have he : highPair A C.edge = 1 := ite_eq_left ⟨x, y, hxy, hE, hEdge⟩
      by_cases hU : below A c ≤ 1
      · have := hSeven hU
        omega
      · omega
    · have hxE := lt_of_not_ge hE
      have hv := below_of_lt hxy.1 hxE
      have hvu := cutoff_monotone A C.edge_le_c
      by_cases hPaid : 4 ≤ below A c + below A C.edge
      · omega
      · have hy := second_ge_of_count_one hxy (show below A C.edge ≤ 1 by omega)
        have hx := not_below_of_zero hxy.1 hj
        have h8 := one_eight hxy hk hx hxE hy (show below A c ≤ 2 by omega) hEdge hWin hSum
        by_cases hU : below A c ≤ 1
        · have := hSeven hU
          omega
        · omega

private theorem composite_debit {C : Cuts} {D : ℝ} {A : Finset ℝ}
    (hD : D ≤ 19 / 40) (hk : 3 ≤ A.card) (ha : ∀ t ∈ A, a ≤ t)
    (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1) :
    positive C D A ≤ debit C D A := by
  by_cases hj : below A C.middle = 0
  · rw [positive_at_zero hj]
    have hDep := no_low_debit hj hk ha hWin hSum
    unfold debit
    omega
  · have hC := below_split_at C A (C.middle_le_edge.trans C.edge_le_c)
    have hE := below_split_at C A C.middle_le_edge
    have hBal := low_balance (show 1 ≤ below A C.middle by omega)
      (lt_of_le_of_lt (card_filter_le _ _) (card_lt_thirteen ha hSum))
    have hPay := cross_paid (C := C) hD ha
    unfold positive debit
    rw [show indicator (below A C.middle = 0) = 0 from ite_eq_right hj]
    by_cases hOne : below A C.middle = 1
    · rw [show indicator (below A C.middle = 1) = 1 from ite_eq_left hOne] at hBal
      by_cases hHighC : below (high C A) c = 0
      · obtain ⟨x, y, hxy⟩ := exists_first_two (show 2 ≤ A.card by omega)
        have hxB := first_lt_of_count hxy (show 0 < below A C.middle by omega)
        have hyB := second_ge_of_count_one hxy (show below A C.middle ≤ 1 by omega)
        have hyC := not_below_of_zero (mem_filter.mpr ⟨hxy.2.1, hyB⟩) hHighC
        have h7 : s7 A = 1 :=
          ite_eq_left ⟨x, y, hxy, hxB.trans_le (C.middle_le_edge.trans C.edge_le_c), hyC,
            first_two_under_square_edge hxy hk ha hSum⟩
        omega
      · have hPayOne := cross_paid_at_one hD ha hOne
        omega
    · rw [show indicator (below A C.middle = 1) = 0 from ite_eq_right hOne] at hBal
      omega

private theorem tail_bound {C : Cuts} {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hSum : ∑ t ∈ A, t < 1) :
    positive C D A ≤ debit C D A + tail C A := by
  by_cases hj : below A C.middle = 0
  · rw [positive_at_zero hj]
    have hEach (r : ℝ) : 1 ≤ below A r + indicator (below A r = 0) := by
      unfold indicator
      split <;> omega
    unfold tail debit
    rw [show indicator (below A C.middle = 0) = 1 from ite_eq_left hj]
    have hC := hEach c
    have hE := hEach C.edge
    omega
  · have hC := below_split_at C A (C.middle_le_edge.trans C.edge_le_c)
    have hE := below_split_at C A C.middle_le_edge
    have hBal := low_balance (show 1 ≤ below A C.middle by omega)
      (lt_of_le_of_lt (card_filter_le _ _) (card_lt_thirteen ha hSum))
    have hPay := cross_paid (C := C) hD ha
    have hInd : indicator (below A C.middle = 1) ≤ 1 := by
      unfold indicator
      split <;> omega
    have hTail : 1 ≤ tail C A := by
      unfold tail
      omega
    unfold positive debit
    rw [show indicator (below A C.middle = 0) = 0 from ite_eq_right hj]
    omega

theorem pointwise_bound {C : Cuts} {D : ℝ} {A : Finset ℝ} (hD : D ≤ 19 / 40)
    (ha : ∀ t ∈ A, a ≤ t) (hWin : 3 / 4 ≤ ∑ t ∈ A, t) (hSum : ∑ t ∈ A, t < 1)
    (factors budget : ℕ) :
    positive C D A ≤ debit C D A + 4 * indicator (A.card ≤ 2 ∧ factors ≤ budget) +
      indicator (A.card ≤ 2 ∧ budget < factors) * tail C A := by
  by_cases hA : A.card ≤ 2
  · have hTail := tail_bound (C := C) hD ha hSum
    by_cases hF : factors ≤ budget
    · have hLe : tail C A ≤ 4 := by
        unfold tail indicator
        split <;> split <;> split <;> omega
      rw [show indicator (A.card ≤ 2 ∧ factors ≤ budget) = 1 from ite_eq_left ⟨hA, hF⟩]
      omega
    · rw [show indicator (A.card ≤ 2 ∧ budget < factors) = 1 from
        ite_eq_left ⟨hA, lt_of_not_ge hF⟩]
      omega
  · have h := composite_debit (C := C) hD (show 3 ≤ A.card by omega) ha hWin hSum
    omega

theorem pointwise_original {C : Cuts} {X q : ℕ} {D : ℝ} (hX : 32 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) (hD : D ≤ 19 / 40)
    (hSq : Squarefree (q + 2)) (hCut : ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13)
    (budget : ℕ) :
    let A := exponents X (q + 2)
    let k := (q + 6).primeFactorsList.length
    positive C D A ≤ debit C D A + 4 * indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ k ≤ budget) +
      indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ budget < k) * tail C A := by
  intro A k
  obtain ⟨hL, hU⟩ := mem_Ioc.mp hq
  have hOne : 1 < X := by omega
  obtain ⟨hWin, hSum⟩ := physical_sum_bounds (show 16 ≤ X by omega)
    (show X ≤ 2 * (q + 2) by omega) (show q + 2 < X by omega) hSq
  have hLow : ∀ t ∈ A, a ≤ t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    exact (exponent_cut_iff (u := 1) hOne (Nat.prime_of_mem_primeFactors hr).pos
      (show 0 < 13 by decide)).mpr (by simpa only [pow_one] using hCut r hr)
  have hBound := pointwise_bound (C := C) hD hLow hWin hSum k budget
  rw [exponents_card hOne hSq] at hBound
  exact hBound

#print axioms shiftedCuts
#print axioms pointwise_bound
#print axioms pointwise_original

end
end Chen39CaiSlidingEight
