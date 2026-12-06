import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace Chen39VariableGapFive

/-- All six centres and companions avoid five for some right residue. -/
def avoidsFive (b h : ZMod 5) : Prop :=
  ∃ q : ZMod 5, q ≠ 0 ∧ q+2 ≠ 0 ∧ q+h ≠ 0 ∧ q+h+2 ≠ 0 ∧
    b-q ≠ 0 ∧ b-q+2 ≠ 0

theorem forbiddenCells : ∀ b h : ZMod 5, ¬ avoidsFive b h ↔
    (b = 0 ∧ h = 4) ∨ (b = 1 ∧ h = 1) ∨ (b = 2 ∧ h = 2) ∨
    (b = 2 ∧ h = 4) ∨ (b = 4 ∧ h = 1) ∨ (b = 4 ∧ h = 3) := by
  unfold avoidsFive
  decide

theorem hardBranches : ∀ p q h : ZMod 5, p + q = 1 → h = 1 →
    p ≠ 0 → q ≠ 0 → q+h ≠ 0 →
    (q = 2 ∧ q+h+2 = 0) ∨ (q = 3 ∧ p+2 = 0 ∧ q+2 = 0) := by
  decide

open ArithmeticFunction

theorem chenForcedQuotient {t u : ℕ} (ht : 5 < t) (he : t+2 = 5*u)
    (hP : (t+2).primeFactorsList.length ≤ 2) : u.Prime := by
  have hu : 1 < u := by omega
  have hu0 : u ≠ 0 := by omega
  have hlen := (Nat.perm_primeFactorsList_mul (by decide : (5:ℕ) ≠ 0) hu0).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hlen
  rw [he] at hP
  have hpos := cardFactors_pos_iff_one_lt.mpr hu
  change 0 < u.primeFactorsList.length at hpos
  apply cardFactors_eq_one_iff_prime.mp
  change u.primeFactorsList.length = 1
  simp only [List.length_cons, List.length_nil] at hlen
  omega

theorem forcedFiveIff {p v : ℕ} (hp : 5 < p) (he : p + 2 = 5 * v) :
    (p + 2).primeFactorsList.length ≤ 2 ↔ v.Prime := by
  refine ⟨chenForcedQuotient hp he, ?_⟩
  intro hv
  have hlen := (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) hv.ne_zero).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
      Nat.primeFactorsList_prime hv] at hlen
  rw [he]
  simp only [List.length_cons, List.length_nil] at hlen
  omega

theorem fixed83Right : Nat.Prime 83 ∧ Nat.Prime 89 ∧
    (83 + 2 : ℕ).primeFactorsList.length = 2 ∧
    (89 + 2 : ℕ).primeFactorsList.length = 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · change cardFactors (5 * 17) = 2
    rw [cardFactors_mul (by decide) (by decide), cardFactors_apply_prime (by decide : Nat.Prime 5),
        cardFactors_apply_prime (by decide : Nat.Prime 17)]
  · change cardFactors (7 * 13) = 2
    rw [cardFactors_mul (by decide) (by decide), cardFactors_apply_prime (by decide : Nat.Prime 7),
        cardFactors_apply_prime (by decide : Nat.Prime 13)]

theorem fixed83Progression (k : ℕ) :
    let n := 1050 * (k + 1) + 16
    n - 83 = 1050 * k + 983 ∧ n - 83 + 2 = 5 * (210 * k + 197) := by
  dsimp
  omega

theorem fixed83Examples : Nat.Prime 983 ∧ Nat.Prime 197 ∧ Nat.Prime 7283 ∧
    (7283 + 2 : ℕ).primeFactorsList.length = 3 ∧ 7283 + 2 = 5 * 31 * 47 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by decide⟩
  change cardFactors ((5 * 31) * 47) = 3
  rw [cardFactors_mul (by decide : (5 * 31 : ℕ) ≠ 0) (by decide),
      cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime (by decide : Nat.Prime 5),
      cardFactors_apply_prime (by decide : Nat.Prime 31),
      cardFactors_apply_prime (by decide : Nat.Prime 47)]

#print axioms forbiddenCells
#print axioms hardBranches
#print axioms chenForcedQuotient
#print axioms forcedFiveIff
#print axioms fixed83Right
#print axioms fixed83Progression
#print axioms fixed83Examples

end Chen39VariableGapFive
