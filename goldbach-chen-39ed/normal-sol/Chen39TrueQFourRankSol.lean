import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

namespace Chen39TrueQFourRankSol

def rankDebit (actual cap : ℕ) : ℤ :=
  if actual ≤ cap then 0 else 1

def score (marked vRank tRank uRank vCap tCap uCap : ℕ) : ℤ :=
  let head := (vCap : ℤ) - (marked : ℤ)
  let tail := if marked = 0 then (vCap : ℤ) else (vCap : ℤ) - 1
  head - rankDebit vRank vCap * max head 0 -
    tail * (rankDebit tRank tCap + rankDebit uRank uCap)

theorem score_le_indicator (marked vRank tRank uRank vCap tCap uCap : ℕ)
    (hcap : 0 < vCap) :
    score marked vRank tRank uRank vCap tCap uCap ≤
      if vRank ≤ vCap ∧ tRank ≤ tCap ∧ uRank ≤ uCap then (vCap : ℤ) else 0 := by
  by_cases hv : vRank ≤ vCap <;> by_cases ht : tRank ≤ tCap <;>
    by_cases hu : uRank ≤ uCap <;> by_cases hm : marked = 0 <;>
    by_cases hz : (vCap : ℤ) - (marked : ℤ) ≤ 0 <;>
    simp [score, rankDebit, hv, ht, hu, hm, max_def, hz, mul_two] <;> omega

theorem physical_rank_bounds {q u marked vCap tCap uCap : ℕ} (hcap : 0 < vCap)
    (h : 0 < score marked (q + 2).primeFactorsList.length
      (q + 6).primeFactorsList.length u.primeFactorsList.length vCap tCap uCap) :
    (q + 2).primeFactorsList.length ≤ vCap ∧
    (q + 6).primeFactorsList.length ≤ tCap ∧
    u.primeFactorsList.length ≤ uCap := by
  by_contra hb
  have hupper := score_le_indicator marked (q + 2).primeFactorsList.length
    (q + 6).primeFactorsList.length u.primeFactorsList.length vCap tCap uCap hcap
  simp [hb] at hupper
  exact (not_lt_of_ge hupper) h

theorem five_keeps_one_factor {q u : ℕ} (hu : u ≠ 0) (h : q + 8 = 5 * u) :
    (q + 8).primeFactorsList.length = u.primeFactorsList.length + 1 := by
  rw [h]
  have hperm := Nat.perm_primeFactorsList_mul (a := 5) (b := u) (by decide) hu
  have hfive : Nat.Prime 5 := by decide
  simpa [Nat.primeFactorsList_prime hfive, Nat.add_comm] using hperm.length_eq

theorem physical_rank_bounds_five {q u marked vCap tCap uCap : ℕ}
    (hcap : 0 < vCap) (hu : u ≠ 0) (hwheel : q + 8 = 5 * u)
    (h : 0 < score marked (q + 2).primeFactorsList.length
      (q + 6).primeFactorsList.length u.primeFactorsList.length vCap tCap uCap) :
    (q + 2).primeFactorsList.length ≤ vCap ∧
    (q + 6).primeFactorsList.length ≤ tCap ∧
    (q + 8).primeFactorsList.length ≤ uCap + 1 := by
  obtain ⟨hv, ht, huRank⟩ := physical_rank_bounds hcap h
  refine ⟨hv, ht, ?_⟩
  rw [five_keeps_one_factor hu hwheel]
  omega

#print axioms score_le_indicator
#print axioms physical_rank_bounds_five

end Chen39TrueQFourRankSol
