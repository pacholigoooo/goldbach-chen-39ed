import Chen39PrimeQTwoCompanions

/-! Finite pointwise inequality for the lowered half-mark cutoff and
the split companion tail debit. -/

namespace Chen39LowerMarkerPointwise

open Finset ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.ChenMinor
open scoped Classical

noncomputable section

def marks {ι : Type*} (s : Finset ι) (e : ι → ℝ) (L : ℝ) : Finset ι :=
  s.filter (fun i => e i ≤ L)

theorem two_marks_of_four {ι : Type*} [DecidableEq ι] {s : Finset ι} {e : ι → ℝ}
    {a L : ℝ} (ha : 0 ≤ a) (hCut : a + 3 * L = 1) (hSum : ∑ i ∈ s, e i ≤ 1)
    (hRough : ∀ i ∈ s, a < e i) (hFour : 4 ≤ s.card) :
    2 ≤ (marks s e L).card := by
  let m := marks s e L
  have hMS : m ⊆ s := filter_subset _ _
  by_contra! hBad
  change m.card < 2 at hBad
  have hUnmarked : 3 ≤ (s \ m).card := by
    rw [card_sdiff_of_subset hMS]
    omega
  obtain ⟨A, hA, hACard⟩ := exists_subset_card_eq hUnmarked
  have hAS : A ⊆ s := fun i hi => (mem_sdiff.mp (hA hi)).1
  obtain ⟨k, hkS, hkA⟩ : ∃ i ∈ s, i ∉ A := by
    by_contra! h
    have hSize := card_le_card h
    omega
  have hPos : A.Nonempty := card_pos.mp (by omega)
  have hLarge (i : ι) (hi : i ∈ A) : L < e i := by
    by_contra! hSmall
    have hiU := mem_sdiff.mp (hA hi)
    exact hiU.2 (mem_filter.mpr ⟨hiU.1, hSmall⟩)
  have hTriple : 3 * L < ∑ i ∈ A, e i := by
    calc
      _ = ∑ _i ∈ A, L := by simp [hACard, nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty hPos hLarge
  have hSubset : insert k A ⊆ s := insert_subset hkS hAS
  have hPartial : ∑ i ∈ insert k A, e i ≤ ∑ i ∈ s, e i :=
    sum_le_sum_of_subset_of_nonneg hSubset (fun i hi _ => ha.trans (hRough i hi).le)
  rw [sum_insert hkA] at hPartial
  linarith [hRough k hkS]

def tScore (factors marked : ℕ) : ℝ :=
  1 - (marked : ℝ) / 2
    - (if factors = 3 ∧ marked = 1 then (1 : ℝ) else 0) / 2
    - (if factors = 3 ∧ marked = 0 then (1 : ℝ) else 0)

def envelope (marked : ℕ) : ℝ :=
  1/2 + (if marked = 0 then (1 : ℝ) else 0) / 2

theorem score_le_envelope (factors marked : ℕ) :
    tScore factors marked ≤ envelope marked := by
  unfold tScore envelope
  by_cases hz : marked = 0
  · simp only [hz, Nat.cast_zero, zero_div, sub_zero, and_true]
    split_ifs <;> norm_num
  · have hm : (1 : ℝ) ≤ marked := by exact_mod_cast (show 1 ≤ marked by omega)
    simp only [hz, ite_false, zero_div, add_zero, and_false, sub_zero]
    split_ifs <;> linarith

theorem score_le_factor_test {factors marked : ℕ}
    (hMany : 4 ≤ factors → 2 ≤ marked) :
    tScore factors marked ≤ (if factors ≤ 2 then (1 : ℝ) else 0) := by
  by_cases hGood : factors ≤ 2
  · have hThree : factors ≠ 3 := by omega
    simp only [tScore, hThree, false_and, ite_false, zero_div, sub_zero, hGood, ite_true]
    exact sub_le_self _ (by positivity)
  · simp only [hGood, ite_false]
    by_cases hm : 2 ≤ marked
    · have hmm : (2 : ℝ) ≤ marked := by exact_mod_cast hm
      unfold tScore
      split_ifs <;> linarith
    · have hF : factors = 3 := by
        by_contra h
        exact hm (hMany (by omega))
      interval_cases marked <;> norm_num [tScore, hF]

def badTail (K factors : ℕ) : ℝ :=
  if K < factors then 1 else 0

theorem joint_score_le_factor_test (K factors marked vFactors uFactors : ℕ)
    (hMany : 4 ≤ factors → 2 ≤ marked) :
    tScore factors marked - envelope marked * (badTail K vFactors + badTail K uFactors) ≤
      (if factors ≤ 2 ∧ vFactors ≤ K ∧ uFactors ≤ K then (1 : ℝ) else 0) := by
  have hT := score_le_factor_test hMany
  have hE := score_le_envelope factors marked
  have hPos : 0 ≤ envelope marked := by unfold envelope; split_ifs <;> norm_num
  by_cases hV : vFactors ≤ K <;> by_cases hU : uFactors ≤ K
  · simpa [badTail, not_lt_of_ge hV, not_lt_of_ge hU, hV, hU] using hT
  · simp [badTail, not_lt_of_ge hV, lt_of_not_ge hU, hV, hU]
    linarith
  · simp [badTail, lt_of_not_ge hV, not_lt_of_ge hU, hV, hU]
    linarith
  · simp [badTail, lt_of_not_ge hV, lt_of_not_ge hU, hV, hU]
    linarith

def exponent (X r : ℕ) : ℝ :=
  Real.log (r : ℝ) / Real.log (X : ℝ)

def factorMarks (X t : ℕ) (L : ℝ) : ℕ :=
  (marks t.primeFactors (exponent X) L).card

private theorem actual_factor_data {X t : ℕ} {a : ℝ}
    (hX : 1 < X) (ht : t ≤ X) (hSF : Squarefree t) (hRough : Clean (powerFloor X a) t) :
    t.primeFactors.card = t.primeFactorsList.length ∧
      (∀ r ∈ t.primeFactors, a < exponent X r) ∧
      (∑ r ∈ t.primeFactors, exponent X r) ≤ 1 := by
  have hCard : t.primeFactors.card = t.primeFactorsList.length := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hSF.nodup_primeFactorsList]
  have hRealX : (1 : ℝ) < X := by exact_mod_cast hX
  have hLogX : 0 < Real.log (X : ℝ) := Real.log_pos hRealX
  have hExp (r : ℕ) (hr : r ∈ t.primeFactors) : a < exponent X r := by
    obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hr
    have hPow : (X : ℝ)^a < r := by
      by_contra! h
      have hFloor : r ≤ powerFloor X a := (Nat.le_floor_iff (by positivity)).mpr h
      exact hRough r (Nat.mem_primesLE.mpr ⟨hFloor, hPrime⟩) hDvd
    unfold exponent
    apply (lt_div_iff₀ hLogX).mpr
    have hXPos : (0 : ℝ) < X := zero_lt_one.trans hRealX
    simpa only [Real.log_rpow hXPos] using Real.log_lt_log (Real.rpow_pos_of_pos hXPos a) hPow
  have hExponentSum : ∑ r ∈ t.primeFactors, exponent X r ≤ 1 := by
    have hLog : ∑ r ∈ t.primeFactors, Real.log (r : ℝ) = Real.log (t : ℝ) := by
      rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hr).1.ne_zero),
        ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hSF]
    simp only [exponent, ← sum_div, hLog]
    apply (div_le_iff₀ hLogX).mpr
    have htPos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero hSF.ne_zero
    simpa using Real.log_le_log htPos (by exact_mod_cast ht)
  exact ⟨hCard, hExp, hExponentSum⟩

theorem actual_joint_score_le_factor_test {X t v u K : ℕ} {a L : ℝ}
    (hX : 1 < X) (ht : t ≤ X) (hSF : Squarefree t) (ha : 0 ≤ a)
    (hCut : a + 3 * L = 1) (hRough : Clean (powerFloor X a) t) :
    tScore t.primeFactorsList.length (factorMarks X t L) -
        envelope (factorMarks X t L) *
          (badTail K v.primeFactorsList.length + badTail K u.primeFactorsList.length) ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ K ∧
        u.primeFactorsList.length ≤ K then (1 : ℝ) else 0) := by
  obtain ⟨hCard, hExp, hExponentSum⟩ := actual_factor_data hX ht hSF hRough
  apply joint_score_le_factor_test
  intro hCount
  exact two_marks_of_four ha hCut hExponentSum hExp (hCard.symm ▸ hCount)

#print axioms two_marks_of_four
#print axioms joint_score_le_factor_test
#print axioms actual_joint_score_le_factor_test

/-- A second mark is forced once there are at least five factors. -/
theorem two_marks_of_five {ι : Type*} [DecidableEq ι] {s : Finset ι} {e : ι → ℝ}
    {a L : ℝ} (ha : 0 ≤ a) (hCut : 1 ≤ a + 4 * L) (hSum : ∑ i ∈ s, e i ≤ 1)
    (hRough : ∀ i ∈ s, a < e i) (hFive : 5 ≤ s.card) :
    2 ≤ (marks s e L).card := by
  let m := marks s e L
  have hMS : m ⊆ s := filter_subset _ _
  by_contra! hBad
  change m.card < 2 at hBad
  have hUnmarked : 4 ≤ (s \ m).card := by
    rw [card_sdiff_of_subset hMS]
    omega
  obtain ⟨A, hA, hACard⟩ := exists_subset_card_eq hUnmarked
  have hAS : A ⊆ s := fun i hi => (mem_sdiff.mp (hA hi)).1
  obtain ⟨k, hkS, hkA⟩ : ∃ i ∈ s, i ∉ A := by
    by_contra! h
    have hSize := card_le_card h
    omega
  have hPos : A.Nonempty := card_pos.mp (by omega)
  have hLarge (i : ι) (hi : i ∈ A) : L < e i := by
    by_contra! hSmall
    have hiU := mem_sdiff.mp (hA hi)
    exact hiU.2 (mem_filter.mpr ⟨hiU.1, hSmall⟩)
  have hQuad : 4 * L < ∑ i ∈ A, e i := by
    calc
      _ = ∑ _i ∈ A, L := by simp [hACard, nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty hPos hLarge
  have hSubset : insert k A ⊆ s := insert_subset hkS hAS
  have hPartial : ∑ i ∈ insert k A, e i ≤ ∑ i ∈ s, e i :=
    sum_le_sum_of_subset_of_nonneg hSubset (fun i hi _ => ha.trans (hRough i hi).le)
  rw [sum_insert hkA] at hPartial
  linarith [hRough k hkS]

theorem one_mark_of_four {ι : Type*} [DecidableEq ι] {s : Finset ι} {e : ι → ℝ}
    {L : ℝ} (hCut : 1 ≤ 4 * L) (hSum : ∑ i ∈ s, e i ≤ 1)
    (hNonneg : ∀ i ∈ s, 0 ≤ e i) (hFour : 4 ≤ s.card) :
    1 ≤ (marks s e L).card := by
  let m := marks s e L
  have hMS : m ⊆ s := filter_subset _ _
  by_contra! hBad
  change m.card < 1 at hBad
  have hUnmarked : 4 ≤ (s \ m).card := by
    rw [card_sdiff_of_subset hMS]
    omega
  obtain ⟨A, hA, hACard⟩ := exists_subset_card_eq hUnmarked
  have hAS : A ⊆ s := fun i hi => (mem_sdiff.mp (hA hi)).1
  have hPos : A.Nonempty := card_pos.mp (by omega)
  have hLarge (i : ι) (hi : i ∈ A) : L < e i := by
    by_contra! hSmall
    have hiU := mem_sdiff.mp (hA hi)
    exact hiU.2 (mem_filter.mpr ⟨hiU.1, hSmall⟩)
  have hQuad : 4 * L < ∑ i ∈ A, e i := by
    calc
      _ = ∑ _i ∈ A, L := by simp [hACard, nsmul_eq_mul]
      _ < _ := sum_lt_sum_of_nonempty hPos hLarge
  have hPartial : ∑ i ∈ A, e i ≤ ∑ i ∈ s, e i :=
    sum_le_sum_of_subset_of_nonneg hAS (fun i hi _ => hNonneg i hi)
  linarith

def tScoreFour (factors marked : ℕ) : ℝ :=
  tScore factors marked - (if factors = 4 ∧ marked = 1 then (1 : ℝ) else 0) / 2

theorem score_four_le_factor_test {factors marked : ℕ}
    (hFive : 5 ≤ factors → 2 ≤ marked) (hFour : 4 ≤ factors → 1 ≤ marked) :
    tScoreFour factors marked ≤ (if factors ≤ 2 then (1 : ℝ) else 0) := by
  by_cases hMark : 2 ≤ marked
  · have hT := score_le_factor_test (factors := factors) (marked := marked) (fun _ => hMark)
    exact (sub_le_self _ (by split_ifs <;> norm_num)).trans hT
  · have hSmall : marked ≤ 1 := by omega
    have hFac : factors ≤ 4 := by omega
    interval_cases marked <;> interval_cases factors <;> norm_num [tScoreFour,tScore] at *

theorem joint_score_four_le_factor_test (Kv Ku factors marked vFactors uFactors : ℕ)
    (hFive : 5 ≤ factors → 2 ≤ marked) (hFour : 4 ≤ factors → 1 ≤ marked) :
    tScoreFour factors marked - envelope marked * (badTail Kv vFactors + badTail Ku uFactors) ≤
      (if factors ≤ 2 ∧ vFactors ≤ Kv ∧ uFactors ≤ Ku then (1 : ℝ) else 0) := by
  have hT := score_four_le_factor_test hFive hFour
  have hE : tScoreFour factors marked ≤ envelope marked :=
    (sub_le_self _ (by split_ifs <;> norm_num)).trans (score_le_envelope factors marked)
  have hPos : 0 ≤ envelope marked := by unfold envelope; split_ifs <;> norm_num
  by_cases hV : vFactors ≤ Kv <;> by_cases hU : uFactors ≤ Ku
  · simpa [badTail, not_lt_of_ge hV, not_lt_of_ge hU, hV, hU] using hT
  · simp [badTail, not_lt_of_ge hV, lt_of_not_ge hU, hV, hU]
    linarith
  · simp [badTail, lt_of_not_ge hV, not_lt_of_ge hU, hV, hU]
    linarith
  · simp [badTail, lt_of_not_ge hV, lt_of_not_ge hU, hV, hU]
    linarith

#print axioms joint_score_four_le_factor_test

theorem actual_joint_score_four_le_factor_test {X t v u Kv Ku : ℕ} {a L : ℝ}
    (hX : 1 < X) (ht : t ≤ X) (hSF : Squarefree t) (ha : 0 ≤ a)
    (hCut : 1 ≤ a + 4 * L) (hFour : 1 ≤ 4 * L)
    (hRough : Clean (powerFloor X a) t) :
    tScoreFour t.primeFactorsList.length (factorMarks X t L) -
        envelope (factorMarks X t L) *
          (badTail Kv v.primeFactorsList.length + badTail Ku u.primeFactorsList.length) ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ Kv ∧
        u.primeFactorsList.length ≤ Ku then (1 : ℝ) else 0) := by
  obtain ⟨hCard, hExp, hExponentSum⟩ := actual_factor_data hX ht hSF hRough
  apply joint_score_four_le_factor_test
  · intro hCount
    exact two_marks_of_five ha hCut hExponentSum hExp (hCard.symm ▸ hCount)
  · intro hCount
    exact one_mark_of_four hFour hExponentSum (fun r hr => ha.trans (hExp r hr).le)
      (hCard.symm ▸ hCount)

#print axioms actual_joint_score_four_le_factor_test


end
end Chen39LowerMarkerPointwise
