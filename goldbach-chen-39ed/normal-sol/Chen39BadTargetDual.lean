import Chen39FourRootUpper
import ChenFixedRightEndpoint
import Mathlib.Tactic.NormNum.Prime

/-! Dual tests of the genuine failure set and finite estimates from genuine right anchors. -/

namespace Chen39BadTargetDual

open Finset Filter Sol39ChenObstruction
open scoped Classical

open private Chen39NextPositive.eventually_scale_ratio_ge from Chen39NextPositive

noncomputable def badWindow (X s : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
    n % 6 = 4 ∧ n % 30 = s ∧ ¬HasRepresentation n

def IsBad (B : Finset ℕ) : Prop := ∀ n ∈ B, ¬HasRepresentation n

theorem badWindow_isBad (X s : ℕ) : IsBad (badWindow X s) :=
  fun _ hn => (mem_filter.mp hn).2.2.2

theorem badWindow_bounded (X s : ℕ) : badWindow X s ⊆ range (2 * X + 1) :=
  fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)

theorem representation_from_add {p q : ℕ} (hp : LeftEndpoint p) (hq : RightEndpoint q) :
    HasRepresentation (p + q) := by
  exact ⟨p, mem_range.mpr (by omega), hp, by simpa using hq⟩

theorem swap_target_not_bad {B : Finset ℕ} (hB : IsBad B) {q r : ℕ}
    (hq : LeftEndpoint q) (hr : LeftEndpoint r)
    (hTrue : RightEndpoint q ∨ RightEndpoint r) : q + r ∉ B := by
  intro hMem
  rcases hTrue with hqR | hrR
  · exact hB _ hMem (by simpa only [Nat.add_comm] using representation_from_add hr hqR)
  · exact hB _ hMem (representation_from_add hq hrR)

noncomputable def offRight (f : ℕ → ℝ) (q : ℕ) : ℝ :=
  if RightEndpoint q then 0 else f q

noncomputable def badSwapForm (B Q : Finset ℕ) (test f g : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q, if q + r ∈ B then test (q + r) * f q * g r else 0

/-- Restricting to failures erases every true-right row and column of the swap. -/
theorem badSwapForm_eq_offRight (B Q : Finset ℕ) (hB : IsBad B)
    (hQ : ∀ q ∈ Q, LeftEndpoint q) (test f g : ℕ → ℝ) :
    badSwapForm B Q test f g = badSwapForm B Q test (offRight f) (offRight g) := by
  unfold badSwapForm
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  by_cases h : q + r ∈ B
  · have hqR : ¬RightEndpoint q :=
      fun hR => swap_target_not_bad hB (hQ q hq) (hQ r hr) (Or.inl hR) h
    have hrR : ¬RightEndpoint r :=
      fun hR => swap_target_not_bad hB (hQ q hq) (hQ r hr) (Or.inr hR) h
    simp only [offRight, ite_eq_left h, ite_eq_right hqR, ite_eq_right hrR]
  · simp [h]

/-- For a true weight minus a nonnegative reference, the bad-set swap has the
nonnegative direction. This also holds after any nonnegative pair cutoff. -/
theorem weighted_badSwap_nonneg_of_offRight_nonpos {B Q : Finset ℕ} (hB : IsBad B)
    (hQ : ∀ q ∈ Q, LeftEndpoint q) (test f : ℕ → ℝ) (cut : ℕ → ℕ → ℝ)
    (hTest : ∀ n ∈ B, 0 ≤ test n)
    (hCut : ∀ q ∈ Q, ∀ r ∈ Q, 0 ≤ cut q r)
    (hF : ∀ q ∈ Q, ¬RightEndpoint q → f q ≤ 0) :
    0 ≤ ∑ q ∈ Q, ∑ r ∈ Q,
      if q + r ∈ B then test (q + r) * cut q r * f q * f r else 0 := by
  apply sum_nonneg
  intro q hq
  apply sum_nonneg
  intro r hr
  by_cases hMem : q + r ∈ B
  · have hqR : ¬RightEndpoint q := fun h =>
      swap_target_not_bad hB (hQ q hq) (hQ r hr) (Or.inl h) hMem
    have hrR : ¬RightEndpoint r := fun h =>
      swap_target_not_bad hB (hQ q hq) (hQ r hr) (Or.inr h) hMem
    rw [ite_eq_left hMem]
    simpa only [mul_assoc] using
      mul_nonneg (mul_nonneg (hTest _ hMem) (hCut q hq r hr))
        (mul_nonneg_of_nonpos_of_nonpos (hF q hq hqR) (hF r hr hrR))
  · rw [ite_eq_right hMem]

theorem badSwapForm_nonneg_of_offRight_nonpos {B Q : Finset ℕ} (hB : IsBad B)
    (hQ : ∀ q ∈ Q, LeftEndpoint q) (test f : ℕ → ℝ)
    (hTest : ∀ n ∈ B, 0 ≤ test n) (hF : ∀ q ∈ Q, ¬RightEndpoint q → f q ≤ 0) :
    0 ≤ badSwapForm B Q test f f := by
  simpa only [badSwapForm, mul_one] using
    weighted_badSwap_nonneg_of_offRight_nonpos hB hQ test f (fun _ _ => 1) hTest
      (fun _ _ _ _ => zero_le_one) hF

noncomputable def hardChen (p : ℕ) : ℝ := if LeftEndpoint p then 1 else 0

noncomputable def onTargets (B : Finset ℕ) (test : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ B then test n else 0

noncomputable def dualAt (B : Finset ℕ) (N : ℕ) (test : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ range (N + 1), onTargets B test (p + q) * hardChen p

noncomputable def targetVariation (B : Finset ℕ) (N M : ℕ) (test : ℕ → ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), |onTargets B test (n + M) - onTargets B test n|

theorem dualAt_true_right_zero (B : Finset ℕ) (N : ℕ) (test : ℕ → ℝ)
    (hB : IsBad B) {q : ℕ} (hq : RightEndpoint q) :
    dualAt B N test q = 0 := by
  unfold dualAt
  apply sum_eq_zero
  intro p _
  by_cases hMem : p + q ∈ B
  · have hp : ¬ LeftEndpoint p := fun hp => hB _ hMem (representation_from_add hp hq)
    simp [onTargets, hardChen, hMem, hp]
  · simp [onTargets, hMem]

theorem dualAt_eq_targets {B : Finset ℕ} {N : ℕ} (hB : B ⊆ range (N + 1))
    (test : ℕ → ℝ) (q : ℕ) :
    dualAt B N test q =
      ∑ n ∈ B, test n * (if q ≤ n then hardChen (n - q) else 0) := by
  unfold dualAt
  have hL :
      (∑ p ∈ range (N + 1), onTargets B test (p + q) * hardChen p) =
        ∑ p ∈ (range (N + 1)).filter (fun p => p + q ∈ B), test (p + q) * hardChen p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hMem : p + q ∈ B <;> simp [onTargets, hMem]
  rw [hL]
  have hR :
      (∑ n ∈ B, test n * (if q ≤ n then hardChen (n - q) else 0)) =
        ∑ n ∈ B.filter (q ≤ ·), test n * hardChen (n - q) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : q ≤ n <;> simp [h]
  rw [hR]
  refine sum_bij' (fun p _ => p + q) (fun n _ => n - q) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, by omega⟩
  · intro n hn
    obtain ⟨hnB, hqn⟩ := mem_filter.mp hn
    have hnN := mem_range.mp (hB hnB)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa only [Nat.sub_add_cancel hqn]⟩
  · intro p _
    omega
  · intro n hn
    have hqn := (mem_filter.mp hn).2
    omega
  · intro p _
    simp

theorem dual_sum_eq_targets {B : Finset ℕ} {N : ℕ} (hB : B ⊆ range (N + 1))
    (Q : Finset ℕ) (f test : ℕ → ℝ) :
    (∑ q ∈ Q, f q * dualAt B N test q) =
      ∑ n ∈ B, test n * ∑ q ∈ Q, f q * (if q ≤ n then hardChen (n - q) else 0) := by
  simp_rw [dualAt_eq_targets hB, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro q _
  ring

/-- A contribution off the genuine right set must also evade all tested anchor shifts of the bad set. -/
theorem dualAt_eq_avoiding_anchor_shifts {B A : Finset ℕ} {N : ℕ}
    (hB : IsBad B) (hBN : B ⊆ range (N + 1)) (hA : ∀ a ∈ A, RightEndpoint a)
    (test : ℕ → ℝ) (q : ℕ) :
    dualAt B N test q =
      ∑ n ∈ B.filter (fun n => q ≤ n ∧ ∀ a ∈ A, n - q + a ∉ B),
        test n * hardChen (n - q) := by
  rw [dualAt_eq_targets hBN, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hqn : q ≤ n
  · by_cases hShift : ∀ a ∈ A, n - q + a ∉ B
    · rw [ite_eq_left hqn, ite_eq_left (And.intro hqn hShift)]
    · have hNot : ¬ LeftEndpoint (n - q) := by
        intro hp
        have hExists : ∃ a ∈ A, n - q + a ∈ B := by
          by_contra! hn
          exact hShift hn
        obtain ⟨a, ha, hMem⟩ := hExists
        exact hB _ hMem (representation_from_add hp (hA a ha))
      have hFail : ¬ (q ≤ n ∧ ∀ a ∈ A, n - q + a ∉ B) := fun h => hShift h.2
      rw [ite_eq_left hqn, ite_eq_right hFail, hardChen, ite_eq_right hNot, mul_zero]
  · simp [hqn]

private theorem variation_nonneg (B : Finset ℕ) (N M : ℕ) (test : ℕ → ℝ) :
    0 ≤ targetVariation B N M test := sum_nonneg fun _ _ => abs_nonneg _

private theorem one_step {B : Finset ℕ} {N : ℕ} (hB : B ⊆ range (N + 1))
    (M : ℕ) (test : ℕ → ℝ) (q : ℕ) :
    |dualAt B N test (q + M) - dualAt B N test q| ≤ targetVariation B N M test := by
  let d := fun n : ℕ => onTargets B test (n + M) - onTargets B test n
  have hZero {n : ℕ} (hn : N < n) : d n = 0 := by
    have hnB : n ∉ B := fun h => by
      have hn' := mem_range.mp (hB h)
      omega
    have hmB : n + M ∉ B := fun h => by
      have hm' := mem_range.mp (hB h)
      omega
    simp [d, onTargets, hnB, hmB]
  unfold dualAt
  simp_rw [← sum_sub_distrib, ← sub_mul, ← Nat.add_assoc]
  change |∑ p ∈ range (N + 1), d (p + q) * hardChen p| ≤ _
  calc
    _ ≤ ∑ p ∈ range (N + 1), |d (p + q) * hardChen p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ range (N + 1), |d (p + q)| := by
      apply sum_le_sum
      intro p _
      by_cases hp : LeftEndpoint p
      · rw [hardChen, ite_eq_left hp, mul_one]
      · rw [hardChen, ite_eq_right hp, mul_zero, abs_zero]
        exact abs_nonneg _
    _ = ∑ p ∈ (range (N + 1)).filter (fun p => p + q ≤ N), |d (p + q)| := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : p + q ≤ N
      · simp [h]
      · simp [h, hZero (by omega : N < p + q)]
    _ = ∑ n ∈ ((range (N + 1)).filter (fun p => p + q ≤ N)).image (· + q), |d n| := by
      symm
      apply sum_image
      intro x _ y _ he
      exact Nat.add_right_cancel he
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
      · intro n _ _
        exact abs_nonneg (d n)

theorem steps_bound {B : Finset ℕ} {N : ℕ} (hB : B ⊆ range (N + 1))
    (M : ℕ) (test : ℕ → ℝ) (q k : ℕ) :
    |dualAt B N test (q + M * k) - dualAt B N test q| ≤
      (k : ℝ) * targetVariation B N M test := by
  induction k with
  | zero => simp
  | succ k hk =>
    have hIndex : q + M * (k + 1) = (q + M * k) + M := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [hIndex]
    let C := dualAt B N test
    have hDiag : C (q + M * k + M) - C q =
        (C (q + M * k + M) - C (q + M * k)) + (C (q + M * k) - C q) := by ring
    change |C (q + M * k + M) - C q| ≤ _
    rw [hDiag]
    calc
      _ ≤ |C (q + M * k + M) - C (q + M * k)| + |C (q + M * k) - C q| := abs_add_le _ _
      _ ≤ targetVariation B N M test + (k : ℝ) * targetVariation B N M test :=
        add_le_add (one_step hB M test (q + M * k)) hk
      _ = _ := by push_cast; ring

theorem bound_by_anchor {B : Finset ℕ} {N : ℕ} (hB : IsBad B) (hBN : B ⊆ range (N + 1))
    (M : ℕ) (test : ℕ → ℝ) {a q k : ℕ} (ha : RightEndpoint a)
    (hShift : q = a + M * k ∨ a = q + M * k) :
    |dualAt B N test q| ≤ (k : ℝ) * targetVariation B N M test := by
  have hZero := dualAt_true_right_zero B N test hB ha
  rcases hShift with h | h
  · have hh := steps_bound hBN M test a k
    rwa [← h, hZero, sub_zero] at hh
  · have hh := steps_bound hBN M test q k
    rwa [← h, hZero, zero_sub, abs_neg] at hh

/-- Any signed right weight supported on short progression blocks of genuine anchors. -/
theorem dual_bound_by_anchors {B : Finset ℕ} {N : ℕ} (hB : IsBad B)
    (hBN : B ⊆ range (N + 1)) (Q : Finset ℕ) (M H : ℕ) (f test : ℕ → ℝ)
    (hAnchor : ∀ q ∈ Q, ∃ a k, RightEndpoint a ∧ k ≤ H ∧
      (q = a + M * k ∨ a = q + M * k)) :
    |∑ q ∈ Q, f q * dualAt B N test q| ≤
      (H : ℝ) * targetVariation B N M test * ∑ q ∈ Q, |f q| := by
  calc
    _ ≤ ∑ q ∈ Q, |f q * dualAt B N test q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Q, ((H : ℝ) * targetVariation B N M test) * |f q| := by
      apply sum_le_sum
      intro q hq
      obtain ⟨a, k, ha, hk, hShift⟩ := hAnchor q hq
      have h := (bound_by_anchor hB hBN M test ha hShift).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (variation_nonneg B N M test))
      rw [abs_mul, mul_comm ((H : ℝ) * targetVariation B N M test)]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by rw [mul_sum]

theorem lower_tail_card_of_anchors {B : Finset ℕ} {N : ℕ} (hB : IsBad B)
    (hBN : B ⊆ range (N + 1)) (Q : Finset ℕ) (M H : ℕ) (f : ℕ → ℝ) (t : ℝ)
    (hAnchor : ∀ q ∈ Q, ∃ a k, RightEndpoint a ∧ k ≤ H ∧
      (q = a + M * k ∨ a = q + M * k))
    (hLow : ∀ n ∈ B, (∑ q ∈ Q, f q * (if q ≤ n then hardChen (n - q) else 0)) ≤ -t) :
    (B.card : ℝ) * t ≤
      (H : ℝ) * targetVariation B N M (fun _ => 1) * ∑ q ∈ Q, |f q| := by
  have hSum : (∑ n ∈ B, ∑ q ∈ Q, f q * (if q ≤ n then hardChen (n - q) else 0)) ≤
      -(B.card : ℝ) * t := by
    calc
      _ ≤ ∑ _ ∈ B, -t := sum_le_sum hLow
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hSigned := dual_bound_by_anchors hB hBN Q M H f (fun _ => 1) hAnchor
  rw [dual_sum_eq_targets hBN] at hSigned
  simp only [one_mul] at hSigned
  have hAbs := neg_le_abs
    (∑ n ∈ B, ∑ q ∈ Q, f q * (if q ≤ n then hardChen (n - q) else 0))
  linarith

noncomputable def progression (M s L : ℕ) : Finset ℕ :=
  (range L).image fun j => s + M * j

noncomputable def signedResponse (Q : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, f q * (if q ≤ n then hardChen (n - q) else 0)

/-- At an interior point every right position can be exchanged for its genuine anchor
at another target in the same failure block. This uses the hard left test including small primes. -/
theorem response_zero_at_progression_inner {B : Finset ℕ} (hB : IsBad B)
    (Q : Finset ℕ) (f : ℕ → ℝ) (M H s L j : ℕ)
    (hBlock : progression M s L ⊆ B) (hStart : H ≤ j) (hEnd : j + H < L)
    (hAnchor : ∀ q ∈ Q, ∃ a k, RightEndpoint a ∧ k ≤ H ∧
      (q = a + M * k ∨ a = q + M * k)) :
    signedResponse Q f (s + M * j) = 0 := by
  unfold signedResponse
  apply sum_eq_zero
  intro q hq
  by_cases hqn : q ≤ s + M * j
  · rw [ite_eq_left hqn]
    have hNot : ¬ LeftEndpoint (s + M * j - q) := by
      intro hLeft
      obtain ⟨a, k, ha, hk, hShift⟩ := hAnchor q hq
      apply hB (s + M * j - q + a) _ (representation_from_add hLeft ha)
      apply hBlock
      rcases hShift with h | h
      · have hkj := hk.trans hStart
        have hMul := Nat.mul_add M (j - k) k
        rw [Nat.sub_add_cancel hkj] at hMul
        exact mem_image.mpr ⟨j - k, mem_range.mpr (by omega), by omega⟩
      · have hMul := Nat.mul_add M j k
        exact mem_image.mpr ⟨j + k, mem_range.mpr (by omega), by omega⟩
    simp [hardChen, hNot]
  · rw [ite_eq_right hqn, mul_zero]

/-- A failure set which is a union of short-complexity progression blocks and
has nonzero response everywhere has at most two boundary strips per block. -/
theorem card_le_of_failure_progression_union {B : Finset ℕ} (hB : IsBad B)
    (blocks : Finset (ℕ × ℕ)) (M H : ℕ)
    (hUnion : B = blocks.biUnion (fun block => progression M block.1 block.2))
    (Q : Finset ℕ) (f : ℕ → ℝ)
    (hAnchor : ∀ q ∈ Q, ∃ a k, RightEndpoint a ∧ k ≤ H ∧
      (q = a + M * k ∨ a = q + M * k))
    (hResponse : ∀ n ∈ B, signedResponse Q f n ≠ 0) :
    B.card ≤ 2 * H * blocks.card := by
  calc
    B.card ≤ ∑ block ∈ blocks, (progression M block.1 block.2).card := by
      rw [hUnion]
      exact card_biUnion_le
    _ ≤ ∑ _ ∈ blocks, 2 * H := by
      apply sum_le_sum
      rintro ⟨s, L⟩ hBlock
      have hSub : progression M s L ⊆ B := by
        intro n hn
        rw [hUnion]
        exact mem_biUnion.mpr ⟨(s, L), hBlock, hn⟩
      have hLength : L ≤ 2 * H := by
        by_contra! hh
        have hHere : s + M * H ∈ B :=
          hSub (mem_image.mpr ⟨H, mem_range.mpr (by omega), rfl⟩)
        exact hResponse _ hHere
          (response_zero_at_progression_inner hB Q f M H s L H hSub le_rfl
            (by omega) hAnchor)
      exact card_image_le.trans ((card_range L).le.trans hLength)
    _ = _ := by simp [mul_comm]

theorem fixed_five_nonright_4547 :
    LeftEndpoint 4547 ∧ (911 : ℕ).Prime ∧ 4547 + 8 = 5 * 911 ∧
      (4547 : ℕ) % 150 = 47 % 150 ∧ (4547 + 6 : ℕ).minFac = 29 ∧ ¬RightEndpoint 4547 := by
  have hQ : (4547 : ℕ).Prime := by norm_num
  have hQ2 : (4547 + 2 : ℕ).Prime := by norm_num
  have hLeft : LeftEndpoint 4547 := by
    refine ⟨hQ, ?_⟩
    change (4547 + 2 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime hQ2]
    decide
  exact ⟨hLeft, by norm_num, by decide, by decide, by norm_num, fun h => (by norm_num :
    ¬ (4547 + 6 : ℕ).Prime) h.2.1⟩

private theorem eq_of_dvd_between_zero_and_double {p v : ℕ} (h0 : 0 < v) (h₂ : v < 2 * p)
    (hd : p ∣ v) : v = p := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hk
    omega
  by_cases hk1 : k = 1
  · simpa [hk1] using hk
  · have h := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    rw [← hk, Nat.mul_comm p 2] at h
    omega

/-- Finitely many genuine anchors can all be obstructed without obstructing
the hard left Chen condition at the fixed corrected right input 4547. -/
theorem admissible_AP_avoids_finite_anchors (anchors : Finset ℕ)
    (hAnchors : ∀ a ∈ anchors, RightEndpoint a) (b : ℕ) (hb : b = 17 ∨ b = 29) :
    ∃ D u T : ℕ, 0 < D ∧ 30 ∣ D ∧ u < D ∧ u % 30 = b ∧
      (u * (u + 2)).Coprime D ∧
      ∀ p ≥ T, p ≡ u [MOD D] → ∀ a ∈ anchors, ¬ (p + 4547 - a).Prime := by
  revert hAnchors
  induction anchors using Finset.induction_on with
  | empty =>
    intro _
    rcases hb with rfl | rfl
    · exact ⟨30, 17, 0, by decide, by decide, by decide, by decide, by decide, by simp⟩
    · exact ⟨30, 29, 0, by decide, by decide, by decide, by decide, by decide, by simp⟩
  | @insert a A ha ih =>
    intro hAnchors
    obtain ⟨D, u, T, hD, h30, hu, hu30, hCo, hOld⟩ :=
      ih fun r hr => hAnchors r (mem_insert_of_mem hr)
    obtain ⟨l, hl, hlP⟩ := Nat.exists_infinite_primes (D + a + 4550)
    have haTrue := hAnchors a (mem_insert_self _ _)
    have haNe : a ≠ 4547 := fun h => fixed_five_nonright_4547.2.2.2.2.2 (h ▸ haTrue)
    have haNe2 : a + 2 ≠ 4547 := by
      intro h
      have he : a = 4545 := by omega
      exact (show ¬ (4545 : ℕ).Prime by norm_num) (he ▸ haTrue.1.1)
    have hDl : D.Coprime l := (hlP.coprime_iff_not_dvd.mpr (fun hd => by
      have hm := Nat.le_of_dvd hD hd
      omega)).symm
    let r := a + l - 4547
    have hrCo : (r * (r + 2)).Coprime l := by
      apply (hlP.coprime_iff_not_dvd.mpr ?_).symm
      intro h
      rcases hlP.dvd_mul.mp h with hr | hr
      · have he := eq_of_dvd_between_zero_and_double (show 0 < r by dsimp [r]; omega)
          (show r < 2 * l by dsimp [r]; omega) hr
        dsimp [r] at he
        omega
      · have he := eq_of_dvd_between_zero_and_double (show 0 < r + 2 by omega)
          (show r + 2 < 2 * l by dsimp [r]; omega) hr
        dsimp [r] at he
        omega
    let z := Nat.chineseRemainder hDl u r
    have huZ : (z : ℕ) ≡ u [MOD D] := z.prop.1
    have hrZ : (z : ℕ) ≡ r [MOD l] := z.prop.2
    refine ⟨D * l, z, max T (l + a + 1), Nat.mul_pos hD hlP.pos,
      h30.trans (dvd_mul_right D l), Nat.chineseRemainder_lt_mul hDl u r hD.ne' hlP.ne_zero,
      (show (z : ℕ) % 30 = u % 30 from huZ.of_dvd h30).trans hu30, ?_, ?_⟩
    · exact (by
        unfold Nat.Coprime
        rw [(huZ.mul (huZ.add_right 2)).gcd_eq]
        exact hCo : ((z : ℕ) * ((z : ℕ) + 2)).Coprime D).mul_right (by
        unfold Nat.Coprime
        rw [(hrZ.mul (hrZ.add_right 2)).gcd_eq]
        exact hrCo)
    · intro p hp hCong x hx
      rcases mem_insert.mp hx with hx | hx
      · subst x
        have hpR := (hCong.of_dvd (dvd_mul_left l D)).trans hrZ
        have hrAdd : r + 4547 = a + l := by dsimp [r]; omega
        have hEq : p + 4547 ≡ a [MOD l] := by
          have hh := hpR.add_right 4547
          rw [hrAdd] at hh
          exact hh.trans (by
            change (a + l) % l = a % l
            rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod])
        have hShift : p + 4547 - a ≡ 0 [MOD l] := by
          apply Nat.ModEq.add_right_cancel' a
          simpa only [Nat.sub_add_cancel (show a ≤ p + 4547 by omega), zero_add] using hEq
        intro hPrime
        have hDvd := Nat.modEq_zero_iff_dvd.mp hShift
        have hp' := le_trans (le_max_right T (l + a + 1)) hp
        rcases (Nat.dvd_prime hPrime).mp hDvd with he | he <;> omega
      · exact hOld p ((le_max_left _ _).trans hp)
          ((hCong.of_dvd (dvd_mul_right D l)).trans huZ) x hx

noncomputable def anchorAvoidingTargets (X s : ℕ) (anchors : Finset ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 30 = s ∧ 4547 ≤ n ∧
    LeftEndpoint (n - 4547) ∧ ∀ a ∈ anchors, ¬(n - a).Prime

private theorem shifted_hits_card_le {X s D u T : ℕ} {anchors : Finset ℕ}
    (hX : T + 47 ≤ X) (h30 : 30 ∣ D) (hS : (u + 4547) % 30 = s)
    (hAvoid : ∀ p ≥ T, p ≡ u [MOD D] → ∀ a ∈ anchors, ¬ (p + 4547 - a).Prime) :
    (ChenFixedRightEndpoint.fixedRightHits X D ((u + 47) % D) 47).card ≤
      (anchorAvoidingTargets X s anchors).card + 4500 := by
  let hits := ChenFixedRightEndpoint.fixedRightHits X D ((u + 47) % D) 47
  let keep := hits.filter fun n => n + 4500 ≤ 2 * X
  let tail := hits.filter fun n => ¬n + 4500 ≤ 2 * X
  have hPart : keep.card + tail.card = hits.card :=
    card_filter_add_card_filter_not (s := hits) (fun n => n + 4500 ≤ 2 * X)
  have hKeep : keep.card ≤ (anchorAvoidingTargets X s anchors).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n + 4500)
    · intro n hn
      change n + 4500 ∈ anchorAvoidingTargets X s anchors
      obtain ⟨hnH, hnUpper⟩ := mem_filter.mp hn
      obtain ⟨hnI, hnD, _, p, hnP, hp, _, _⟩ := mem_filter.mp hnH
      have hnLow := (mem_Icc.mp hnI).1
      have hpD : p ≡ u [MOD D] := by
        apply Nat.ModEq.add_right_cancel' 47
        change (p + 47) % D = (u + 47) % D
        rwa [hnP]
      have hpT : T ≤ p := by omega
      have hEq : n + 4500 = p + 4547 := by omega
      have hnS : (n + 4500) % 30 = s := by
        rw [hEq]
        exact (show (p + 4547) % 30 = (u + 4547) % 30 from
          (hpD.of_dvd h30).add_right 4547).trans hS
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnUpper⟩, hnS, by omega, ?_, ?_⟩
      · rwa [show n + 4500 - 4547 = p by omega]
      · intro a ha
        rw [hEq]
        exact hAvoid p hpT hpD a ha
    · intro p _ q _ he
      exact Nat.add_right_cancel he
  have hTail : tail.card ≤ 4500 := by
    calc
      _ ≤ (Ioc (2 * X - 4500) (2 * X)).card := by
        apply card_le_card
        intro n hn
        obtain ⟨hnH, hnUpper⟩ := mem_filter.mp hn
        have hnTop := (mem_Icc.mp (mem_filter.mp hnH).1).2
        have hnStart := (mem_Icc.mp (mem_filter.mp hnH).1).1
        exact mem_Ioc.mpr ⟨by omega, hnTop⟩
      _ ≤ _ := by rw [Nat.card_Ioc]; omega
  change hits.card ≤ _
  omega

private theorem sample_chen_of_two_primes {q a b : ℕ} (hq : q.Prime) (ha : a.Prime)
    (hb : b.Prime) (hEq : q + 2 = a * b) : ChenSquareSample.IsChen q := by
  have hLength := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at hLength
  refine ⟨hq, ?_⟩
  rw [hEq]
  simpa using hLength.le

/-- Excluding any fixed finite family of genuine anchors leaves many genuine
left positions for the same admissible right input outside the right endpoint set. -/
theorem finite_anchor_relaxation_log_two (anchors : Finset ℕ)
    (hAnchors : ∀ a ∈ anchors, RightEndpoint a) (s : ℕ) (hs : s = 4 ∨ s = 16) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ (anchorAvoidingTargets X s anchors).card := by
  let b := if s = 4 then 17 else 29
  have hb : b = 17 ∨ b = 29 := by
    by_cases h : s = 4 <;> simp [b, h]
  obtain ⟨D, u, T, hD, h30, _, hu, hCo, hAvoid⟩ :=
    admissible_AP_avoids_finite_anchors anchors hAnchors b hb
  have hu6 : u % 6 = 5 := by omega
  have hS : (u + 4547) % 30 = s := by
    rcases hs with rfl | rfl <;> norm_num [b] at hu <;> omega
  have h47 : ChenSquareSample.IsChen 47 :=
    sample_chen_of_two_primes (a := 7) (b := 7) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h53 : ChenSquareSample.IsChen (47 + 6) :=
    sample_chen_of_two_primes (a := 5) (b := 11) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨c, hc, X₀, hHits⟩ := ChenFixedRightEndpoint.fixed_right_log_sq_of_admissible
    (q := 47) (a := u) (r := (u + 47) % D) hD rfl hu6 hCo (by decide) h47 h53
  refine ⟨c / 2, by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (T + 47),
    eventually_ge_atTop (2 : ℕ), Chen39NextPositive.eventually_scale_ratio_ge 2 hc 9000 (by norm_num)]
    with X hX₀ hXT hX2 hGrowth
  have hCount : ((ChenFixedRightEndpoint.fixedRightHits X D ((u + 47) % D) 47).card : ℝ) ≤
      (anchorAvoidingTargets X s anchors).card + 4500 := by
    exact_mod_cast shifted_hits_card_le hXT h30 hS hAvoid
  have hX : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hScale : Real.log (X : ℝ) ≤ Chen39NextPositive.scaleLog X := by
    have h := Real.log_le_log hX (show (X : ℝ) ≤ ((3 * X : ℕ) : ℝ) + 1 by
      push_cast
      linarith)
    unfold Chen39NextPositive.scaleLog
    linarith
  have hGrow : (9000 : ℝ) ≤ c * (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
    hGrowth.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hLog)
      (pow_le_pow_left₀ hLog.le hScale 2))
  have hHalf : c / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2 =
      (c * (X : ℝ) / Real.log (X : ℝ) ^ 2) / 2 := by ring
  rw [hHalf]
  linarith only [hGrow, hHits X hX₀, hCount]

#print axioms badSwapForm_eq_offRight
#print axioms badSwapForm_nonneg_of_offRight_nonpos
#print axioms dualAt_eq_avoiding_anchor_shifts
#print axioms lower_tail_card_of_anchors
#print axioms card_le_of_failure_progression_union
#print axioms finite_anchor_relaxation_log_two

end Chen39BadTargetDual
