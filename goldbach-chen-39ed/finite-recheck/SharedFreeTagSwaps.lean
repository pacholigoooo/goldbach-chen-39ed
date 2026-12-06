import Mathlib

namespace Chen39SharedFreeTagSwaps

def allowedA (a : Fin 7) : Bool := a.val != 0 && a.val != 1 && a.val != 6
def allowedB (b : Fin 7) : Bool := b.val != 0 && b.val != 1 && b.val != 5

theorem hard_residue :
    ∀ a b : Fin 7, allowedA a = true → allowedB b = true →
      (a.val+b.val+6)%7 = 2 → a.val = 4 ∧ b.val = 6 := by decide

theorem other_hard_residue :
    ∀ a b : Fin 7, allowedA a = true → allowedB b = true →
      (a.val+b.val+6)%7 = 1 → a.val = 5 ∨ b.val = 6 := by decide

theorem same_core_residue :
    ∀ a : Fin 7, (a.val = 3 ∨ a.val = 4 ∨ a.val = 5) →
      a.val != 3 → a.val != 5 → a.val = 4 ∧
      (a.val+6)%7 = 3 ∧ (16-a.val-6)%7 = 6 := by decide

theorem cofactor_residue :
    ∀ s : Fin 30, (7*s.val)%30 = 1 → s.val = 13 := by decide

theorem swap_identity (s v t : ℤ) :
    (s*v-2) + (s*t-8) + 6 + 4 = s*(v+t) := by ring

theorem root_collision (v : ℤ) :
    (8*v-14)*(2*v-14)*(6*v-14) =
      8*(4*v-7)*(v-7)*(3*v-7) := by ring

theorem sample_primes :
    Nat.Prime 7 ∧ Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 83 ∧ Nat.Prime 89 ∧
    Nat.Prime 60733 ∧ Nat.Prime 157907 ∧ Nat.Prime 789527 ∧ Nat.Prime 789533 := by
  norm_num

theorem sample_factors :
    789616%1050 = 16 ∧ 789616 = 789527+89 ∧ 789616 = 83+789533 ∧
    789527+2 = 13*60733 ∧ 789527+6 = 789533 ∧ 789527+8 = 5*157907 ∧
    83+2 = 5*17 ∧ 83+6 = 89 ∧ 83+8 = 7*13 := by decide

theorem third_right_sample :
    Nat.Prime 113 ∧ Nat.Prime 557 ∧ Nat.Prime 563 ∧ Nat.Prime 569 ∧
    Nat.Prime 503 ∧ Nat.Prime 509 ∧ Nat.Prime 571 ∧ Nat.Prime 7 ∧
    Nat.Prime 5 ∧ Nat.Prime 73 ∧ Nat.Prime 101 ∧ Nat.Prime 13 ∧ Nat.Prime 43 ∧
    557+509 = 1066 ∧ 563+503 = 1066 ∧ 557+8 = 5*113 ∧ 557+2 = 13*43 ∧
    509+2 = 7*73 ∧ 503+2 = 5*101 ∧ 563+8 = 571 ∧ 563+6 = 569 := by norm_num

#print axioms hard_residue
#print axioms other_hard_residue
#print axioms same_core_residue
#print axioms cofactor_residue
#print axioms swap_identity
#print axioms root_collision
#print axioms sample_primes
#print axioms sample_factors
#print axioms third_right_sample

end Chen39SharedFreeTagSwaps
