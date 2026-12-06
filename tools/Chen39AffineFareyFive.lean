import Chen39AffineFareyRoots

/-! The exact factor-five root behavior for composite and prime-power moduli. -/

namespace Chen39AffineFareyFive

open Finset Chen39AffineFareyRoots
open scoped BigOperators Classical

theorem roots_five_pow (r : ℕ) : roots (5^r) = ({0}:Finset ℕ) := by
  ext v
  rw [roots,mem_filter,mem_range,five_pow_dvd_iff,mem_singleton]
  constructor
  · rintro ⟨hlt,hd⟩
    by_contra h
    exact hlt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  · rintro rfl
    exact ⟨pow_pos (by decide) _,dvd_zero _⟩

theorem roots_card_five_part {r e : ℕ} (he : 0<e) (hc : (5^r).Coprime e) :
    (roots (5^r*e)).card=(roots e).card := by
  have h := sum_reduced (pow_pos (by decide : 0<5) r) he hc (fun _ => (1:ℂ))
  simp [roots_five_pow] at h
  exact_mod_cast h

theorem five_pow_collision (r a b : ℕ) :
    5^r∣collision a b ↔ a≡b [MOD 5^r] := by
  let z := (a:ℤ)-b
  have h1 : Nat.Coprime 5 (Int.natAbs (5*z+2)) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by
      intro h
      have hh := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
      omega)
  have h2 : Nat.Coprime 5 (Int.natAbs (5*z-2)) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by
      intro h
      have hh := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
      omega)
  have hK := (h1.mul_right h2).pow_left r
  have he : collision a b = z.natAbs*((5*z+2).natAbs*(5*z-2).natAbs) := by
    unfold collision collisionValue
    simp only [Int.natAbs_mul,mul_assoc,z]
  rw [he,Nat.modEq_iff_dvd]
  have hNeg : (b:ℤ)-a = -z := by dsimp only [z]; ring
  rw [hNeg,dvd_neg]
  constructor
  · intro h
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hK.dvd_of_dvd_mul_right h))
  · intro h
    exact (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)).trans (dvd_mul_right ..)

#print axioms roots_five_pow
#print axioms roots_card_five_part
#print axioms five_pow_collision

end Chen39AffineFareyFive
