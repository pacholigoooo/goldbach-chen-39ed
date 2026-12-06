import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Chen39SignedLongDivisors

open Finset
open scoped BigOperators

noncomputable def coefficient (d : ℕ) : ℝ :=
  -(ArithmeticFunction.moebius d : ℝ) * Real.log d

noncomputable def shortPart (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ D), coefficient d

noncomputable def longPart (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (D < ·), coefficient d

theorem short_add_long (D n : ℕ) :
    shortPart D n + longPart D n = ArithmeticFunction.vonMangoldt n := by
  have hFilters : n.divisors.filter (D < ·) = n.divisors.filter (fun d => ¬ d ≤ D) := by
    ext d
    simp only [mem_filter, not_le]
  unfold shortPart longPart
  rw [hFilters, sum_filter_add_sum_filter_not]
  unfold coefficient
  simp only [neg_mul, sum_neg_distrib, ← ArithmeticFunction.log_apply,
    ArithmeticFunction.sum_moebius_mul_log_eq, neg_neg]

/-- For a prime above the cutoff, its full Mangoldt mass belongs to the hard long part. -/
theorem prime_parts {D p : ℕ} (hD : 1 ≤ D) (hp : p.Prime) (hCut : D < p) :
    shortPart D p = 0 ∧ longPart D p = Real.log p := by
  constructor
  · simp [shortPart, hp.divisors, filter_insert, filter_singleton, hD, hCut.not_ge, coefficient]
  · simp [longPart, hp.divisors, filter_insert, filter_singleton, hD.not_gt, hCut, coefficient,
      ArithmeticFunction.moebius_apply_prime hp]

private theorem divisors_of_two_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a * b).divisors = {1, a, b, a * b} := by
  ext d
  rw [Nat.mem_divisors, and_iff_left (mul_ne_zero ha.ne_zero hb.ne_zero)]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨e, he⟩
    have haDe : a ∣ d * e := by rw [← he]; exact dvd_mul_right a b
    rcases ha.dvd_mul.mp haDe with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hbEq : b = k * e := Nat.eq_of_mul_eq_mul_left ha.pos (by simpa only [mul_assoc] using he)
      rcases (Nat.dvd_prime hb).mp (show k ∣ b from ⟨e, hbEq⟩) with h | h <;> simp [h]
    · have hbEq : b = d * k := Nat.eq_of_mul_eq_mul_left ha.pos (by
        calc a * b = d * (a * k) := he
             _ = a * (d * k) := by ring)
      rcases (Nat.dvd_prime hb).mp (show d ∣ b from ⟨k, hbEq⟩) with h | h <;> simp [h]
  · rintro (h | h | h | h)
    · rw [h]; exact one_dvd _
    · rw [h]; exact dvd_mul_right a b
    · rw [h]; exact dvd_mul_left b a
    · rw [h]

/-- Across the cutoff, a squarefree semiprime makes a negative long contribution
of exactly the size of the smaller prime's positive short contribution. -/
theorem semiprime_parts {D a b : ℕ} (ha : a.Prime) (hb : b.Prime) (haD : a ≤ D) (hDb : D < b) :
    shortPart D (a * b) = Real.log a ∧ longPart D (a * b) = -Real.log a := by
  have hD₁ : 1 ≤ D := ha.one_lt.le.trans haD
  have hab : a < b := haD.trans_lt hDb
  have hbMul : b < a * b := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right ha.one_lt hb.pos
  have hDMul : D < a * b := hDb.trans hbMul
  have hCoprime : a.Coprime b := ha.coprime_iff_not_dvd.mpr (fun h => by
    rcases (Nat.dvd_prime hb).mp h with h | h
    · exact ha.ne_one h
    · exact hab.ne h)
  have hMu : ArithmeticFunction.moebius (a * b) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hCoprime,
      ArithmeticFunction.moebius_apply_prime ha, ArithmeticFunction.moebius_apply_prime hb]
    norm_num
  have hLog : Real.log ((a : ℝ) * (b : ℝ)) = Real.log a + Real.log b :=
    Real.log_mul (by exact_mod_cast ha.ne_zero) (by exact_mod_cast hb.ne_zero)
  have hShort : (a * b).divisors.filter (· ≤ D) = {1, a} := by
    simp [divisors_of_two_primes ha hb, filter_insert, filter_singleton, hD₁, haD,
      hDb.not_ge, hDMul.not_ge]
  have hLong : (a * b).divisors.filter (D < ·) = {b, a * b} := by
    simp [divisors_of_two_primes ha hb, filter_insert, filter_singleton, hD₁.not_gt, haD.not_gt,
      hDb, hDMul]
  constructor
  · rw [shortPart, hShort, sum_pair ha.ne_one.symm]
    simp [coefficient, ArithmeticFunction.moebius_apply_prime ha]
  · rw [longPart, hLong, sum_pair hbMul.ne]
    simp [coefficient, ArithmeticFunction.moebius_apply_prime hb, hMu, hLog]

/-- Above the cutoff, the true fixed-gap prime mass is exactly the doubly long part. -/
theorem true_six_prime_mass_is_long_long (A : Finset ℕ) (w : ℕ → ℝ) {D : ℕ} (hD : 1 ≤ D)
    (hPair : ∀ q ∈ A, D < q ∧ q.Prime ∧ (q + 6).Prime) :
    (∑ q ∈ A, w q * longPart D q * longPart D (q + 6)) =
      ∑ q ∈ A, w q * Real.log q * Real.log (q + 6 : ℕ) := by
  apply sum_congr rfl
  intro q hq
  obtain ⟨hCut, hp, hpSix⟩ := hPair q hq
  rw [(prime_parts hD hp hCut).2, (prime_parts hD hpSix (by omega)).2]

/-- A product of separate representation sums contains all unequal-witness pairs as well. -/
theorem split_witness_product (P Q : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ p ∈ P, f p) * (∑ p ∈ Q, g p) =
      (∑ v ∈ (P ×ˢ Q).filter (fun v => v.1 = v.2), f v.1 * g v.2) +
      (∑ v ∈ (P ×ˢ Q).filter (fun v => v.1 ≠ v.2), f v.1 * g v.2) := by
  rw [sum_filter_add_sum_filter_not, sum_product]
  simp only [sum_mul, mul_sum]
  exact sum_comm

#print axioms short_add_long
#print axioms prime_parts
#print axioms semiprime_parts
#print axioms true_six_prime_mass_is_long_long
#print axioms split_witness_product

end Chen39SignedLongDivisors
