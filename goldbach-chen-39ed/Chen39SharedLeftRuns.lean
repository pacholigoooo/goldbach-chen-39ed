import Mathlib

namespace Chen39SharedLeftRuns

abbrev Chen (m : ℕ) : Prop := m.Prime ∧ (m + 2).primeFactorsList.length ≤ 2

/-- The targets n, n+6, ... use the same left Chen prime p. -/
def sharedLeft (n p k : ℕ) : Prop :=
  ∃ q : ℕ, n = p + q ∧ Chen p ∧
    ∀ j : ℕ, j < k → Chen (q + 6 * j) ∧ Chen (q + 6 * j + 6)

private theorem five_primes (q : ℕ) (h₀ : q.Prime) (h₁ : (q + 6).Prime)
    (h₂ : (q + 12).Prime) (h₃ : (q + 18).Prime) (h₄ : (q + 24).Prime) : q = 5 := by
  have uniqueFive {m : ℕ} (hm : m.Prime) (hd : 5 ∣ m) : m = 5 :=
    ((Nat.dvd_prime hm).mp hd |>.resolve_left (by decide)).symm
  have divides : 5 ∣ q ∨ 5 ∣ q + 6 ∨ 5 ∣ q + 12 ∨ 5 ∣ q + 18 ∨ 5 ∣ q + 24 := by
    omega
  rcases divides with h | h | h | h | h
  · exact uniqueFive h₀ h
  · have := uniqueFive h₁ h; omega
  · have := uniqueFive h₂ h; omega
  · have := uniqueFive h₃ h; omega
  · have := uniqueFive h₄ h; omega

theorem four_iff (n p : ℕ) : sharedLeft n p 4 ↔ Chen p ∧ n = p + 5 := by
  constructor
  · rintro ⟨q, hn, hp, h⟩
    have h₀ : q.Prime := by simpa using (h 0 (by decide)).1.1
    have h₁ : (q + 6).Prime := by simpa using (h 0 (by decide)).2.1
    have h₂ : (q + 12).Prime := by
      simpa [Nat.add_assoc] using (h 1 (by decide)).2.1
    have h₃ : (q + 18).Prime := by
      exact (h 2 (by decide)).2.1
    have h₄ : (q + 24).Prime := by
      exact (h 3 (by decide)).2.1
    exact ⟨hp, hn.trans (congrArg (p + ·) (five_primes q h₀ h₁ h₂ h₃ h₄))⟩
  · rintro ⟨hp, hn⟩
    refine ⟨5, hn, hp, ?_⟩
    have primeComp {m : ℕ} (hm : m.Prime) (hc : (m + 2).Prime) : Chen m := by
      refine ⟨hm, ?_⟩
      rw [Nat.primeFactorsList_prime hc]
      exact Nat.le_succ 1
    have h23 : Chen 23 := by
      refine ⟨by decide, ?_⟩
      change ((5 : ℕ) ^ 2).primeFactorsList.length ≤ 2
      rw [(by decide : Nat.Prime 5).primeFactorsList_pow, List.length_replicate]
    intro j hj
    interval_cases j <;> constructor <;>
      first | exact h23 | exact primeComp (by decide) (by decide)

theorem no_five (n p : ℕ) : ¬ sharedLeft n p 5 := by
  rintro ⟨q, hn, hp, h⟩
  have hfour : sharedLeft n p 4 :=
    ⟨q, hn, hp, fun j hj => h j (by omega)⟩
  have hn₅ := ((four_iff n p).mp hfour).2
  have hq : q = 5 := by omega
  subst q
  exact (by decide : ¬ Nat.Prime 35) (h 4 (by decide)).2.1

end Chen39SharedLeftRuns

#print axioms Chen39SharedLeftRuns.four_iff
#print axioms Chen39SharedLeftRuns.no_five
