import Chen39TripleSwitch

/-! One uniformly admissible modulus-210 row and its modulus-1050 switch. -/

namespace Chen39TripleSwitch

def sevenClass (n : ℕ) : ℕ := if n % 7 = 0 ∨ n % 7 = 2 then 131 else 191

def productClass (n : ℕ) : ℕ := 5 * sevenClass n - 2

theorem seven_class_units (n : ℕ) :
    (sevenClass n).Coprime 210 ∧ (productClass n).Coprime 1050 ∧ sevenClass n % 30 = 11 := by
  unfold productClass sevenClass
  split <;> decide

theorem chosen_seven_root_avoided (n : ℕ) :
    (productClass n : ZMod 7) ∉ sixRoots n 7 := by
  have hN : n % 7 < 7 := Nat.mod_lt _ (by decide)
  unfold productClass sevenClass sixRoots
  rw [← ZMod.natCast_mod n 7]
  generalize h : n % 7 = k at *
  interval_cases k <;> decide

theorem chosen_switch_modEq {t u : ℕ} (n : ℕ) (ht : t + 2 = 5 * u) :
    u ≡ sevenClass n [MOD 210] ↔ t ≡ productClass n [MOD 1050] := by
  apply switch_modEq ht
  unfold sevenClass
  split <;> decide

theorem endpoint_multiple {A B : ℕ} (hAB : A ≤ B) (hA : 1 ≤ A) :
    (5 * B - 2) - (5 * A - 2) = 5 * (B - A) := by omega

theorem modulus_phi_multiple : Nat.totient 1050 = 5 * Nat.totient 210 :=
  Nat.totient_mul_of_dvd (p := 5) (n := 210) (by decide)

#print axioms seven_class_units
#print axioms chosen_seven_root_avoided
#print axioms chosen_switch_modEq
#print axioms endpoint_multiple
#print axioms modulus_phi_multiple

end Chen39TripleSwitch
