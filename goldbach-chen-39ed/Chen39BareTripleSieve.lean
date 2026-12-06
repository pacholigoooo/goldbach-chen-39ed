import GapSixNecessary

namespace Chen39BareTripleSieve

open Sol39Chen

/-- A true triple and its remaining almost-prime give both Chen endpoints. -/
theorem branch_A {j : ℕ} (hr : (6*j+5).Prime) (hq : (30*j+17).Prime)
    (ht : (30*j+23).Prime) (hm : (30*j+19).primeFactorsList.length ≤ 2) :
    ChenPrime (30*j+17) ∧ ChenPrime (30*j+17+6) := by
  have h5 : Nat.Prime 5 := by decide
  constructor
  · exact ⟨hq, by simpa only [show 30*j+17+2 = 30*j+19 by omega] using hm⟩
  · refine ⟨by simpa only [show 30*j+17+6 = 30*j+23 by omega] using ht, ?_⟩
    rw [show 30*j+17+6+2 = 5*(6*j+5) by omega]
    exact (h5.mul_isAlmostPrime_two hr).2.le

theorem branch_B {j : ℕ} (hr : (6*j+5).Prime) (hq : (30*j+23).Prime)
    (ht : (30*j+29).Prime) (hm : (30*j+31).primeFactorsList.length ≤ 2) :
    ChenPrime (30*j+23) ∧ ChenPrime (30*j+23+6) := by
  have h5 : Nat.Prime 5 := by decide
  constructor
  · refine ⟨hq, ?_⟩
    rw [show 30*j+23+2 = 5*(6*j+5) by omega]
    exact (h5.mul_isAlmostPrime_two hr).2.le
  · exact ⟨by simpa only [show 30*j+23+6 = 30*j+29 by omega] using ht,
      by simpa only [show 30*j+23+6+2 = 30*j+31 by omega] using hm⟩

/-- All four right forms and the two left forms are tested at both wheel primes. -/
def wheelFits (n j : ℕ) (branchA : Bool) : Bool :=
  let q := if branchA then 30*j+17 else 30*j+23
  let m := if branchA then q+2 else q+8
  j % 5 == 1 && [5, 7].all fun l =>
    q % l != 0 && (q+6) % l != 0 && (6*j+5) % l != 0 && m % l != 0 &&
    n % l != q % l && (n+2) % l != q % l

theorem wheel_cover : ∀ n : Fin 35, ∃ j : Fin 35,
    wheelFits n j (n.val % 5 == 1 || n.val % 5 == 3 || n.val % 5 == 4) = true := by
  decide +kernel

/-- Positive Richert margin at effective level exponent 6/11. -/
theorem richert_margin :
    (0 : ℝ) < (26/27 : ℝ) * Real.log 3 - Real.log (18/5) + (1/9 : ℝ)*Real.log (15/2) := by
  have h : (18/5 : ℝ)^27 < (3 : ℝ)^26 * (15/2 : ℝ)^3 := by norm_num
  have hl := Real.log_lt_log (by positivity : 0 < (18/5 : ℝ)^27) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hl]

#print axioms branch_A
#print axioms branch_B
#print axioms wheel_cover
#print axioms richert_margin

end Chen39BareTripleSieve
