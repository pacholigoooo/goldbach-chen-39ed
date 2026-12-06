import Mathlib

namespace Chen39SubexponentialTrueLeft

/-- The two prime factors may coincide. -/
def oneOrTwo (test : ℕ → Prop) (n : ℕ) : Prop :=
  test n ∨ ∃ a b : ℕ, test a ∧ test b ∧ n = a * b

theorem multiplicity_iff {n : ℕ} (hn : 2 ≤ n) :
    oneOrTwo Nat.Prime n ↔ n.primeFactorsList.length ≤ 2 := by
  constructor
  · rintro (hp | ⟨a, b, ha, hb, rfl⟩)
    · simp [Nat.primeFactorsList_prime hp]
    · have h := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
      simpa [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] using h.le
  · intro hlen
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    cases he : n.primeFactorsList with
    | nil => simp [he] at hprod; omega
    | cons a rest =>
      have ha := Nat.prime_of_mem_primeFactorsList (show a ∈ n.primeFactorsList by simp [he])
      cases rest with
      | nil =>
        have han : a = n := by simpa [he] using hprod
        exact Or.inl (han ▸ ha)
      | cons b tail =>
        have ht : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [he, List.length_cons, List.length_cons] at hlen
          omega
        have hb := Nat.prime_of_mem_primeFactorsList (show b ∈ n.primeFactorsList by simp [he])
        exact Or.inr ⟨a, b, ha, hb, by simpa [he, ht] using hprod.symm⟩

theorem false_companion_has_divisor {test : ℕ → Prop} {n : ℕ}
    (ht : oneOrTwo test n) (hf : ¬ oneOrTwo Nat.Prime n) :
    ∃ d, test d ∧ ¬ d.Prime ∧ d ∣ n := by
  rcases ht with h | ⟨a, b, ha, hb, rfl⟩
  · exact ⟨n, h, fun hp => hf (Or.inl hp), dvd_refl n⟩
  · by_cases hpa : a.Prime
    · exact ⟨b, hb, fun hpb => hf (Or.inr ⟨a, b, hpa, hpb, rfl⟩), dvd_mul_left b a⟩
    · exact ⟨a, ha, hpa, dvd_mul_right a b⟩

/-- The same right argument is tested in the two centers and both companions. -/
def right (test : ℕ → Prop) (q : ℕ) : Prop :=
  test q ∧ test (q + 6) ∧ oneOrTwo test (q + 2) ∧ oneOrTwo test (q + 8)

theorem right_inclusion {test : ℕ → Prop} (h : ∀ p, p.Prime → test p) {q : ℕ} :
    right Nat.Prime q → right test q := by
  have lift (m : ℕ) : oneOrTwo Nat.Prime m → oneOrTwo test m := by
    rintro (hp | ⟨a, b, ha, hb, he⟩)
    · exact Or.inl (h m hp)
    · exact Or.inr ⟨a, b, h a ha, h b hb, he⟩
  rintro ⟨hq, hq6, hq2, hq8⟩
  exact ⟨h _ hq, h _ hq6, lift _ hq2, lift _ hq8⟩

theorem false_right_has_divisor {test : ℕ → Prop} {q : ℕ}
    (ht : right test q) (hf : ¬ right Nat.Prime q) :
    ∃ d, test d ∧ ¬ d.Prime ∧ (d ∣ q ∨ d ∣ q + 6 ∨ d ∣ q + 2 ∨ d ∣ q + 8) := by
  rcases ht with ⟨hq, h6, h2, h8⟩
  by_cases a : q.Prime
  · by_cases b : (q+6).Prime
    · by_cases c : oneOrTwo Nat.Prime (q+2)
      · obtain ⟨d, hd, hp, hv⟩ := false_companion_has_divisor h8 (fun e => hf ⟨a, b, c, e⟩)
        exact ⟨d, hd, hp, Or.inr (Or.inr (Or.inr hv))⟩
      · obtain ⟨d, hd, hp, hv⟩ := false_companion_has_divisor h2 c
        exact ⟨d, hd, hp, Or.inr (Or.inr (Or.inl hv))⟩
    · exact ⟨q+6, h6, b, Or.inr (Or.inl (dvd_refl _))⟩
  · exact ⟨q, hq, a, Or.inl (dvd_refl _)⟩

theorem order_divides_cofactor {r c h : ℕ} (hr : 0 < r) (hc : 0 < c)
    (hp : h ∣ r-1) (hf : h ∣ r*c-1) : h ∣ c-1 := by
  have he : r*c-1 = (r-1)*c+(c-1) := by
    cases r <;> cases c <;> simp_all [Nat.succ_mul]
  rw [he] at hf
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hp c)).mp hf

theorem weighted_left_bound {u nu model err debit : ℝ} (hu : 0 ≤ u)
    (hn : u*nu = nu) (hm : u*model = model) (h : model + err - debit ≤ nu) :
    model + u*err - u*debit ≤ nu := by
  have H := mul_le_mul_of_nonneg_left h hu
  rwa [mul_sub, mul_add, hn, hm] at H

end Chen39SubexponentialTrueLeft
