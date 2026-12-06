import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Chen39ABThreeMark

def threeK (a b c : ℝ) : ℝ :=
  1 - max 0 (1-a) - max 0 (1-b) - max 0 (1-c) +
    max 0 (1-a-b) + max 0 (1-a-c) + max 0 (1-b-c) -
    max 0 (1-a-b-c)

/-- The exact negative part of the continuous three-marker kernel. -/
theorem threeK_negative_part {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) :
    max 0 (-threeK a b c) =
      max 0 (min a (min (1-c) (min (a+b+c-1) (2-(a+b+c))))) := by
  have h1a : max 0 (1-a) = 1-a := max_eq_right (by linarith)
  have h1b : max 0 (1-b) = 1-b := max_eq_right (by linarith)
  have h1c : max 0 (1-c) = 1-c := max_eq_right (by linarith)
  by_cases hs : a+b+c ≤ 1
  · have hzero : threeK a b c = 0 := by
      unfold threeK
      rw [h1a, h1b, h1c, max_eq_right (show 0 ≤ 1-a-b by linarith),
        max_eq_right (show 0 ≤ 1-a-c by linarith),
        max_eq_right (show 0 ≤ 1-b-c by linarith),
        max_eq_right (show 0 ≤ 1-a-b-c by linarith)]
      ring
    have hmin : min a (min (1-c) (min (a+b+c-1) (2-(a+b+c)))) ≤ 0 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by linarith)))
    simp [hzero, max_eq_left hmin]
  · have ht : max 0 (1-a-b-c) = 0 := max_eq_left (by linarith)
    by_cases hbc' : b+c ≤ 1
    · have hval : threeK a b c = -(a+b+c-1) := by
        unfold threeK
        rw [h1a, h1b, h1c, max_eq_right (show 0 ≤ 1-a-b by linarith),
          max_eq_right (show 0 ≤ 1-a-c by linarith),
          max_eq_right (show 0 ≤ 1-b-c by linarith), ht]
        ring
      rw [hval, neg_neg, min_eq_left (show a+b+c-1 ≤ 2-(a+b+c) by linarith),
        min_eq_right (show a+b+c-1 ≤ 1-c by linarith),
        min_eq_right (show a+b+c-1 ≤ a by linarith)]
    · by_cases hac' : a+c ≤ 1
      · have hval : threeK a b c = -a := by
          unfold threeK
          rw [h1a, h1b, h1c, max_eq_right (show 0 ≤ 1-a-b by linarith),
            max_eq_right (show 0 ≤ 1-a-c by linarith),
            max_eq_left (show 1-b-c ≤ 0 by linarith), ht]
          ring
        have hmin : a ≤ min (1-c) (min (a+b+c-1) (2-(a+b+c))) :=
          le_min (by linarith) (le_min (by linarith) (by linarith))
        rw [hval, neg_neg, min_eq_left hmin]
      · by_cases hab' : a+b ≤ 1
        · have hval : threeK a b c = -(1-c) := by
            unfold threeK
            rw [h1a, h1b, h1c, max_eq_right (show 0 ≤ 1-a-b by linarith),
              max_eq_left (show 1-a-c ≤ 0 by linarith),
              max_eq_left (show 1-b-c ≤ 0 by linarith), ht]
            ring
          rw [hval, neg_neg, min_eq_left (show 1-c ≤ min (a+b+c-1) (2-(a+b+c)) from
              le_min (by linarith) (by linarith)),
            min_eq_right (show 1-c ≤ a by linarith)]
        · have hval : threeK a b c = -(2-(a+b+c)) := by
            unfold threeK
            rw [h1a, h1b, h1c, max_eq_left (show 1-a-b ≤ 0 by linarith),
              max_eq_left (show 1-a-c ≤ 0 by linarith),
              max_eq_left (show 1-b-c ≤ 0 by linarith), ht]
            ring
          rw [hval, neg_neg, min_eq_right (show 2-(a+b+c) ≤ a+b+c-1 by linarith),
            min_eq_right (show 2-(a+b+c) ≤ 1-c by linarith),
            min_eq_right (show 2-(a+b+c) ≤ a by linarith)]

/-- The ordered true-prime pairs from opposite branches have different lower
members at any integral indices. -/
theorem no_identical_lower_member (u v : ℤ) : 5*u-8 ≠ 5*v-2 := by omega

theorem no_integral_negative_reflection (u v : ℤ) : 5*v-2 ≠ -(5*u-2) := by omega

theorem no_cross_collisions_at_nonzero_integer_offset (h : ℤ) (hh : h ≠ 0) :
    (-8 : ℤ) ≠ 5*h-2 ∧ (-8 : ℤ) ≠ 5*h+4 ∧
    (-2 : ℤ) ≠ 5*h-2 ∧ (-2 : ℤ) ≠ 5*h+4 := by
  omega

/-- The two possible pairings of the branch roots cannot preserve zero modulo
a prime at least seven. The congruences are written after clearing the slope 5. -/
theorem no_mark_preserving_local_pairing {p : ℕ} (hpp : p.Prime) (hp : 7 ≤ p) (a : ℤ) :
    ¬ ((((p : ℤ) ∣ 8*a-2) ∧ ((p : ℤ) ∣ 2*a+4)) ∨
      (((p : ℤ) ∣ 8*a+4) ∧ ((p : ℤ) ∣ 2*a-2))) := by
  have h2 : ¬ p ∣ 2 := fun hd => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hd)
  have h3 : ¬ p ∣ 3 := fun hd => (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) hd)
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · have h := dvd_sub (dvd_mul_of_dvd_right hb (4 : ℤ)) ha
    rw [show 4*(2*a+4)-(8*a-2) = (18 : ℤ) by ring] at h
    have hn : p ∣ (18 : ℕ) := by exact_mod_cast h
    have hx : p ∣ 2*(3*3) := hn
    rcases hpp.dvd_mul.mp hx with ht | ht
    · exact h2 ht
    · rcases hpp.dvd_mul.mp ht with ht | ht <;> exact h3 ht
  · have h := dvd_sub ha (dvd_mul_of_dvd_right hb (4 : ℤ))
    rw [show (8*a+4)-4*(2*a-2) = (12 : ℤ) by ring] at h
    have hn : p ∣ (12 : ℕ) := by exact_mod_cast h
    have hx : p ∣ 3*(2*2) := hn
    rcases hpp.dvd_mul.mp hx with ht | ht
    · exact h3 ht
    · rcases hpp.dvd_mul.mp ht with ht | ht <;> exact h2 ht

#print axioms threeK_negative_part
#print axioms no_identical_lower_member
#print axioms no_integral_negative_reflection
#print axioms no_cross_collisions_at_nonzero_integer_offset
#print axioms no_mark_preserving_local_pairing

end Chen39ABThreeMark
