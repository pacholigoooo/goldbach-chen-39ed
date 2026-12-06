import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-! The brokered GRH proof satisfies the actual premise of both verified consumers. -/

namespace Chen39GRHAudit

theorem dirichlet_nonvanishing_seven_eighths {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re)
    (hp : ¬ (χ = 1 ∧ s = 1)) : χ.LFunction s ≠ 0 := by
  apply LFunction_ne_zero_of_half_lt_re q χ s (lt_trans (by norm_num) hs)
  by_cases hχ : χ = 1
  · exact Or.inr (fun hz => hp ⟨hχ, hz⟩)
  · exact Or.inl hχ

theorem progression_error :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re

def primeGoldbachExceptions (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun n =>
    4 ≤ n ∧ n % 2 = 0 ∧ ((Finset.range (n + 1)).filter (fun p =>
      Nat.Prime p ∧ Nat.Prime (n - p))).card = 0)

theorem prime_goldbach_exception_bound :
    ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      ((primeGoldbachExceptions X).card : ℝ) ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
  Conjectures.Goldbach.GrhGoldbachExceptionDensity LFunction_eq_zero_re

end Chen39GRHAudit

#print axioms riemannHypothesis
#print axioms riemannZeta_eq_zero_re
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_eq_zero_re
#print axioms LFunction_eq_zero_re_of_isPrimitive
#print axioms Chen39GRHAudit.dirichlet_nonvanishing_seven_eighths
#print axioms Chen39GRHAudit.progression_error
#print axioms Chen39GRHAudit.prime_goldbach_exception_bound
