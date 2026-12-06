import Mathlib

namespace Chen39SieveCutoff

/-- Inclusion–exclusion cancels all squarefree divisors of a nonempty set
of prime factors, including the empty product. -/
theorem signed_subsets (s : Finset ℕ) :
    (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card) = if s = ∅ then 1 else 0 := by
  classical
  have h := (Finset.prod_one_add (R := ℤ) (f := fun _ : ℕ => -1) s).symm
  by_cases hs : s = ∅
  · simp [hs]
  · have hc : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simpa [Finset.prod_const, hs, hc] using h

/-- For the factors of a given physical integer, relaxing an arbitrary
set of sieve primes costs one indicator, even when several removed primes divide it. -/
theorem remove_band (kept removed : Finset ℕ) :
    (∑ t ∈ (kept ∪ removed).powerset, (-1 : ℤ) ^ t.card) =
    (∑ t ∈ kept.powerset, (-1 : ℤ) ^ t.card) -
      (if kept = ∅ ∧ removed ≠ ∅ then 1 else 0) := by
  rw [signed_subsets, signed_subsets]
  by_cases hk : kept = ∅ <;> by_cases hr : removed = ∅ <;> simp [hk, hr]

/-- Keeping the empty choice and every singleton from the marked primes
leaves a correction supported on at least two distinct marked primes. -/
theorem keep_one_mark (outside marked : Finset ℕ) :
    (∑ t ∈ (outside ∪ marked).powerset, (-1 : ℤ) ^ t.card) =
    (∑ t ∈ outside.powerset, (-1 : ℤ) ^ t.card) * (1 - (marked.card : ℤ)) +
    (if outside = ∅ then max ((marked.card : ℤ) - 1) 0 else 0) := by
  rw [signed_subsets, signed_subsets]
  by_cases ho : outside = ∅
  · by_cases hm : marked = ∅
    · simp [ho, hm]
    · have hp : 0 < (marked.card : ℤ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hm)
      simp [ho, hm, max_eq_left (show 0 ≤ (marked.card : ℤ) - 1 by omega)]
  · simp [ho]

/-- An ordered list with all entries at most cap has a prefix hitting any
nonnegative threshold up to its total, with overshoot at most cap. -/
theorem first_crossing {cap : ℝ} (hcap : 0 ≤ cap) (xs : List ℝ)
    (hx : ∀ x ∈ xs, x ≤ cap) (l : ℝ) (hl : 0 ≤ l) (ht : l ≤ xs.sum) :
    ∃ pre post : List ℝ, xs = pre ++ post ∧ l ≤ pre.sum ∧ pre.sum ≤ l + cap := by
  induction xs generalizing l with
  | nil =>
    refine ⟨[], [], rfl, ?_, ?_⟩
    · simpa using ht
    · simpa using add_nonneg hl hcap
  | cons x xs ih =>
    by_cases h : l ≤ x
    · have hbound := hx x (by simp)
      exact ⟨[x], xs, rfl, by simpa using h, by simpa using (by linarith : x ≤ l + cap)⟩
    · have htail : ∀ y ∈ xs, y ≤ cap := fun y hy => hx y (List.mem_cons_of_mem x hy)
      have hsum : l - x ≤ xs.sum := by
        simp only [List.sum_cons] at ht
        linarith
      obtain ⟨pre, post, hsplit, hlow, hhigh⟩ := ih htail (l-x) (by linarith) hsum
      exact ⟨x :: pre, post, by simp [hsplit], by simp only [List.sum_cons]; linarith,
        by simp only [List.sum_cons]; linarith⟩

/-- A single marked step need only fit under the upper endpoint. Take it
first, and use the usual overshoot bound on the remaining steps. -/
theorem first_crossing_one_mark {cap marked lo hi : ℝ} (xs : List ℝ)
    (hc : 0 ≤ cap) (hm : marked ≤ hi) (hw : lo + cap ≤ hi)
    (hx : ∀ x ∈ xs, x ≤ cap) (ht : lo ≤ marked + xs.sum) :
    ∃ pre post : List ℝ, xs = pre ++ post ∧
      lo ≤ marked + pre.sum ∧ marked + pre.sum ≤ hi := by
  by_cases h : lo ≤ marked
  · exact ⟨[], xs, rfl, by simpa using h, by simpa using hm⟩
  · obtain ⟨pre, post, hs, hl, hu⟩ :=
      first_crossing hc xs hx (lo - marked) (by linarith) (by linarith)
    exact ⟨pre, post, hs, by linarith, by linarith⟩

/-- With a sufficiently large prime factor, one of the divisors d or P
supplies both strict splitting margins. All variables are logarithms to base X. -/
theorem large_prime_split {t p b m e : ℝ} (he : 0 < e) (ht : t ≤ b)
    (hbal : b + 2*e ≤ m) (hm : m ≤ 2/3 + e)
    (hp : p ≤ 1/3 - 3*e) (hbig : 3*b-1+4*e ≤ p) :
    ∃ r : ℝ, (r = t ∨ r = p) ∧ r ≤ 1-m-e ∧ 2*t-r ≤ m-e := by
  by_cases h : m ≤ 1-b-2*e
  · exact ⟨t, Or.inl rfl, by linarith, by linarith⟩
  · exact ⟨p, Or.inr rfl, by linarith, by linarith⟩

/-- For an allowed pair, the full divisor, its two marked factors, or the
complement of the smaller marked prime supplies both splitting margins. -/
theorem balanced_pair_cover {a c t b u m e : ℝ} (he : 0 < e) (ht : t ≤ b)
    (ha : u ≤ a) (hc : u ≤ c) (hsmall : 3*b-1+4*e ≤ 2*u)
    (hlo : b+e ≤ m) (hhi : m ≤ 2/3+e) (hcap : b-u ≤ 1/3-3*e)
    (hpair : 2*a+c ≤ 1-b-2*e) :
    ∃ r : ℝ, (r = t ∨ r = a+c ∨ r = t-a) ∧ r ≤ 1-m-e ∧ 2*t-r ≤ m-e := by
  by_cases h₁ : m ≤ 1-t-e
  · exact ⟨t, Or.inl rfl, by linarith, by linarith⟩
  by_cases h₂ : m ≤ 1-a-c-e
  · exact ⟨a+c, Or.inr (Or.inl rfl), by linarith, by linarith⟩
  · exact ⟨t-a, Or.inr (Or.inr rfl), by linarith, by linarith⟩

/-- In the open gap of a two-prime divisor, none of its four divisors
meets even the zero-margin splitting inequalities. -/
theorem pure_pair_gap {a c t m r : ℝ} (ht : t = a+c)
    (hac : a ≤ c) (hlo : 1-t < m) (hhi : m < t+a)
    (hr : r = 0 ∨ r = a ∨ r = c ∨ r = t) :
    ¬(r ≤ 1-m ∧ 2*t-r ≤ m) := by
  rintro ⟨h₁, h₂⟩
  rcases hr with h | h | h | h <;> subst r <;> linarith

/-- Select factors in the given order while their exponent fits. -/
noncomputable def chooseBelow (hi r : ℝ) : List ℝ → ℝ
  | [] => r
  | x :: xs => if r+x ≤ hi then chooseBelow hi (r+x) xs else chooseBelow hi r xs

/-- If each step exceeds the remaining tail by at most the width of the
window, the greedy choice ends in the window. -/
theorem suffix_greedy (xs : List ℝ) {lo hi r : ℝ} (hr : r ≤ hi)
    (ht : lo ≤ r + xs.sum)
    (hg : ∀ pre x post, xs = pre ++ x :: post → x ≤ post.sum + hi - lo) :
    lo ≤ chooseBelow hi r xs ∧ chooseBelow hi r xs ≤ hi := by
  induction xs generalizing r with
  | nil => simpa [chooseBelow] using And.intro (by simpa using ht : lo ≤ r) hr
  | cons x xs ih =>
    have htail : ∀ pre y post, xs = pre ++ y :: post → y ≤ post.sum + hi - lo := by
      intro pre y post hs
      exact hg (x::pre) y post (by simp [hs])
    have hx := hg [] x xs rfl
    by_cases h : r+x ≤ hi
    · simp [chooseBelow, h]
      apply ih h _ htail
      simp only [List.sum_cons] at ht
      linarith
    · simp [chooseBelow, h]
      exact ih hr (by linarith) htail

#print axioms signed_subsets
#print axioms remove_band
#print axioms keep_one_mark
#print axioms first_crossing
#print axioms first_crossing_one_mark
#print axioms large_prime_split
#print axioms balanced_pair_cover
#print axioms pure_pair_gap
#print axioms suffix_greedy

end Chen39SieveCutoff
