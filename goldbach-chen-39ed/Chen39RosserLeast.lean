import Chen39SieveCutoff

namespace Chen39RosserLeast

/-- Consecutive primes are in decreasing order. A Rosser test at the current
prime or at its predecessor controls the prefix ending at the current prime. -/
theorem adjacent_test {s a previous level : ℝ} (ha : 0 ≤ a)
    (horder : a ≤ previous)
    (htest : s + 3*a ≤ level ∨ s - previous + 3*previous ≤ level) :
    s + 2*a ≤ level := by
  rcases htest with h | h <;> linarith

/-- The number returned by the greedy selection comes from an actual sublist. -/
theorem selected_sublist (hi r : ℝ) (xs : List ℝ) :
    ∃ ys : List ℝ, ys.Sublist xs ∧ Chen39SieveCutoff.chooseBelow hi r xs = r + ys.sum := by
  induction xs generalizing r with
  | nil => exact ⟨[], .slnil, by simp [Chen39SieveCutoff.chooseBelow]⟩
  | cons a xs ih =>
    by_cases h : r+a ≤ hi
    · obtain ⟨ys, hsub, heq⟩ := ih (r+a)
      exact ⟨a::ys, hsub.cons_cons a, by
        simp only [Chen39SieveCutoff.chooseBelow, ite_eq_left h, heq, List.sum_cons]
        ring⟩
    · obtain ⟨ys, hsub, heq⟩ := ih r
      exact ⟨ys, hsub.cons a, by simpa [Chen39SieveCutoff.chooseBelow, h] using heq⟩

/-- Starting with the largest prime, every Rosser support divisor supplies a
real subset of its prime factors that meets both Type II margins. -/
theorem rosser_split (first : ℝ) (xs : List ℝ) {level m e : ℝ}
    (hstart : first ≤ 1-m-e) (ht : first + xs.sum ≤ level)
    (hm : level + e ≤ m) (hmargin : 2*level+2*e ≤ 1)
    (hp : ∀ pre a post, xs = pre ++ a :: post → first+pre.sum+2*a ≤ level) :
    ∃ ys : List ℝ, ys.Sublist xs ∧ first+ys.sum ≤ 1-m-e ∧
      2*(first+xs.sum)-(first+ys.sum) ≤ m-e := by
  let lo := 2*(first+xs.sum)-m+e
  let hi := 1-m-e
  have hlow : lo ≤ first+xs.sum := by dsimp [lo]; linarith
  have hgap : ∀ pre a post, xs = pre ++ a :: post → a ≤ post.sum+hi-lo := by
    intro pre a post hx
    have hxsum : xs.sum = pre.sum+a+post.sum := by simp [hx, add_assoc]
    have hpre := hp pre a post hx
    dsimp [hi, lo]
    linarith
  obtain ⟨h₁,h₂⟩ := Chen39SieveCutoff.suffix_greedy xs hstart hlow hgap
  obtain ⟨ys, hsub, hvalue⟩ := selected_sublist hi first xs
  change lo ≤ Chen39SieveCutoff.chooseBelow hi first xs at h₁
  change Chen39SieveCutoff.chooseBelow hi first xs ≤ hi at h₂
  rw [hvalue] at h₁ h₂
  exact ⟨ys, hsub, h₂, by dsimp [lo] at h₁; linarith⟩

private theorem pow_len_le_prod (z : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, z ≤ x) :
    z^xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x List.mem_cons_self
    rw [List.length_cons, pow_succ, List.prod_cons, Nat.mul_comm (z^xs.length)]
    exact Nat.mul_le_mul hx htail

/-- Multiplicity is preserved because factors are entries of a list. -/
theorem at_most_four {z X : ℕ} (hz : 0 < z) (hX : X ≤ z^5) (xs : List ℕ)
    (hprod : xs.prod < X) (hfactors : ∀ x ∈ xs, z ≤ x) : xs.length ≤ 4 := by
  by_contra! hn
  have hlen : 5 ≤ xs.length := by omega
  have hpow := Nat.pow_le_pow_right hz hlen
  exact (not_le_of_gt hprod) (hX.trans (hpow.trans (pow_len_le_prod z xs hfactors)))

/-- The two least tags of a four-prime integer form a modulus at most
its square root. Repeated tags satisfy the same inequalities. -/
theorem four_factor_window {a x₁ x₂ x₃ x₄ : ℝ}
    (h₁ : a ≤ x₁) (h₂ : x₁ ≤ x₂) (h₃ : x₂ ≤ x₃) (h₄ : x₃ ≤ x₄)
    (hsize : x₁+x₂+x₃+x₄ ≤ 1) :
    x₄ ≤ 1-3*a ∧ 2*(x₁+x₂) ≤ x₁+x₂+x₃+x₄ := by
  constructor <;> linarith

/-- Exact ratio of the lower sieve coefficient and the single-tag debit
before taking logarithms, including its crossing at half the level. -/
theorem tag_budget_ratio {a b level : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < level) :
    ((level-a)/a)/(b*(level-a)/(a*(level-b))) = (level-b)/b ∧
    ((level-b)/b < 1 ↔ level < 2*b) := by
  have hbpos : 0 < b := ha.trans hab
  constructor
  · field_simp [ne_of_gt ha, ne_of_gt hbpos, ne_of_gt (sub_pos.mpr hb),
      ne_of_gt (sub_pos.mpr (hab.trans hb))]
  · rw [div_lt_iff₀ hbpos]
    constructor <;> intro h <;> linarith

#print axioms adjacent_test
#print axioms selected_sublist
#print axioms rosser_split
#print axioms at_most_four
#print axioms four_factor_window
#print axioms tag_budget_ratio

end Chen39RosserLeast
