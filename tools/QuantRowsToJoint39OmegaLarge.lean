import QuantRowsToJoint39Omega
import Mathlib.Data.Nat.MaxPrimeFac

/-!
# Large prime divisors on the same physical line

The logarithmic cutoff for the sum of the two factor counts forces large
prime divisors of both additional forms. The two divisors are distinct.
-/

namespace QuantRowsToJoint39OmegaLarge

open Finset Filter ChenAllResidueRows
open ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39Omega QuantRowsToJoint39Auxiliary
open scoped Classical

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows

private theorem max_prime_at_least_pow {B n v : ℕ} (hn : 1 < n) (hv : 0 < v)
    (hB : B ≤ n ^ 2) (hLength : 2 * n.primeFactorsList.length ≤ v) :
    (B : ℝ) ^ (1 / (v : ℝ)) ≤ (n.maxPrimeFac : ℝ) := by
  have hp := Nat.prime_maxPrimeFac_of_one_lt hn
  have hn₀ : n ≠ 0 := by omega
  have hprod : n ≤ n.maxPrimeFac ^ n.primeFactorsList.length := by
    exact (Nat.prod_primeFactorsList hn₀).symm.le.trans
      (List.prod_le_pow_length _ _ (fun p h => Nat.le_maxPrimeFac hn₀
        (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)))
  have hpower : B ≤ n.maxPrimeFac ^ v := calc
    _ ≤ n ^ 2 := hB
    _ ≤ (n.maxPrimeFac ^ n.primeFactorsList.length) ^ 2 := pow_le_pow_left' hprod 2
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right' hp.one_lt.le (by omega)
  have hvR : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
  have hExpo : (v : ℝ) * (1 / (v : ℝ)) = 1 := by field_simp
  calc
    _ ≤ ((n.maxPrimeFac : ℝ) ^ v) ^ (1 / (v : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg B) (by exact_mod_cast hpower) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n.maxPrimeFac), hExpo,
        Real.rpow_one]

private theorem le_five_mul_strip (t : ℕ) : t ≤ 5 * stripFive t := by
  by_cases h : 5 ∣ t
  · simp only [stripFive, ite_eq_left h, Nat.mul_comm 5, Nat.div_mul_cancel h, le_rfl]
  · simp only [stripFive, ite_eq_right h]
    omega

/-- Both extra forms have a prime factor at least `(3N)^(1/(2K))`.
    At least one of the same two factors is at least `(3N)^(1/K)`. -/
theorem bounded_joint_large_distinct_primes {N T w Y K q : ℕ} (hN : 75 ≤ N)
    (hq : q ∈ boundedJoint N T w Y K) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ q + 6 ∧ s ∣ stripFive (q + 8) ∧
      ((3 * N : ℕ) : ℝ) ^ (1 / (2 * (K : ℝ))) ≤ (r : ℝ) ∧
      ((3 * N : ℕ) : ℝ) ^ (1 / (2 * (K : ℝ))) ≤ (s : ℝ) ∧
      (((3 * N : ℕ) : ℝ) ^ (1 / (K : ℝ)) ≤ (r : ℝ) ∨
        ((3 * N : ℕ) : ℝ) ^ (1 / (K : ℝ)) ≤ (s : ℝ)) := by
  obtain ⟨hqS, hK⟩ := mem_filter.mp hq
  obtain ⟨hJoint, _, _⟩ := mem_filter.mp hqS
  obtain ⟨hqI, _, _, _, _, _, _, _, hSix, _, _, _, _⟩ := mem_filter.mp hJoint
  have hqlo := (mem_Ioc.mp hqI).1
  let a := q + 6
  let b := stripFive (q + 8)
  have ha : 1 < a := by unfold a; omega
  have hb₀ : q + 8 ≤ 5 * b := le_five_mul_strip (q + 8)
  have hb : 1 < b := by omega
  have haSq : 3 * N ≤ a ^ 2 := by
    have h := Nat.mul_le_mul_right N (show 3 ≤ a by omega)
    have h' := Nat.mul_le_mul_left a (show N ≤ a by unfold a; omega)
    nlinarith only [h, h']
  have hbSq : 3 * N ≤ b ^ 2 := by
    have h₁ := Nat.mul_le_mul_left N hN
    have h₂ := pow_le_pow_left' (show N ≤ 5 * b by omega) 2
    nlinarith only [h₁, h₂]
  change a.primeFactorsList.length + b.primeFactorsList.length < K at hK
  have hK₀ : 0 < K := by omega
  have hLarge (n : ℕ) (hn : 1 < n) (hSq : 3 * N ≤ n ^ 2)
      (hnK : n.primeFactorsList.length ≤ K) :
      ((3 * N : ℕ) : ℝ) ^ (1 / (2 * (K : ℝ))) ≤ (n.maxPrimeFac : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (max_prime_at_least_pow (v := 2 * K) hn (by omega) hSq (by omega))
  have hrP := Nat.prime_maxPrimeFac_of_one_lt ha
  have hsP := Nat.prime_maxPrimeFac_of_one_lt hb
  have hrD : a.maxPrimeFac ∣ a := Nat.maxPrimeFac_dvd
  have hsD : b.maxPrimeFac ∣ b := Nat.maxPrimeFac_dvd
  refine ⟨a.maxPrimeFac, b.maxPrimeFac, hrP, hsP, ?_, hrD, hsD,
    hLarge a ha haSq (by omega), hLarge b hb hbSq (by omega), ?_⟩
  · intro hEq
    have h₈ : a.maxPrimeFac ∣ q + 8 := by
      rw [hEq]
      exact dvd_trans hsD (ChenAllResidueRows.strip_dvd (q + 8))
    have hDiff := Nat.dvd_sub h₈ hrD
    have hTwo : a.maxPrimeFac ∣ 2 := by
      simpa only [show q + 8 - a = 2 by unfold a; omega] using hDiff
    have hTwoLe := Nat.le_of_dvd (by decide : 0 < 2) hTwo
    have hPrimeLe := hrP.two_le
    have hEqTwo : a.maxPrimeFac = 2 := by omega
    rw [hEqTwo] at hrD
    unfold a at hrD
    omega
  · by_cases h : 2 * a.primeFactorsList.length ≤ K
    · exact Or.inl (max_prime_at_least_pow ha hK₀ haSq h)
    · exact Or.inr (max_prime_at_least_pow hb hK₀ hbSq (by omega))

/-- For every sufficiently large rank, the two guaranteed exponents are
    above the exponent used for the original small-prime cutoff. -/
theorem eventually_mask_lt_inverse_factor_cap (K₀ D b' : ℕ) :
    ∀ᶠ Q : ℕ in atTop, 0 < logFactorCap K₀ D Q ∧
      maskExponent (rankAlpha Q) Q b' < 1 / (2 * (logFactorCap K₀ D Q : ℝ)) := by
  let J := 4 * D + 12
  let A := K₀ + 2 * J
  filter_upwards [eventually_ge_atTop (2 * A + 1)] with Q hQ
  let K := logFactorCap K₀ D Q
  let x : ℝ := Q
  have hQ₁ : 1 ≤ Q := by omega
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hQ₁
  have hK₀ : 0 < K := by unfold K logFactorCap; positivity
  refine ⟨hK₀, ?_⟩
  have hK : K ≤ A * Q := calc
    _ ≤ K₀ + J * (Q + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left J (Nat.succ_le_succ (Nat.log_le_self 2 Q))) _
    _ ≤ _ := by
      have h₁ := Nat.mul_le_mul_left K₀ hQ₁
      have h₂ := Nat.mul_le_mul_left J (show Q + 1 ≤ 2 * Q by omega)
      unfold A
      nlinarith only [h₁, h₂]
  have hDen : (1 : ℝ) ≤ (2 : ℝ)^40 * (x + (b' : ℝ) + 1) := by
    have h : 1 ≤ x + (b' : ℝ) + 1 := by linarith only [hx₁, Nat.cast_nonneg (α := ℝ) b']
    exact one_le_mul_of_one_le_of_one_le (by norm_num) h
  have hMask : maskExponent (rankAlpha Q) Q b' ≤ 1 / x^3 := by
    change (1 / x^3) / ((2 : ℝ)^40 * (x + (b' : ℝ) + 1)) ≤ 1 / x^3
    exact div_le_self (by positivity) hDen
  have hExp : (0 : ℝ) < 2 * (K : ℝ) := by exact mul_pos (by norm_num) (Nat.cast_pos.mpr hK₀)
  apply (lt_div_iff₀ hExp).mpr
  have hA : 2 * (A : ℝ) < x := by
    change 2 * (A : ℝ) < (Q : ℝ)
    exact_mod_cast (show 2 * A < Q by omega)
  have hKP : 2 * (K : ℝ) < x^3 := calc
    _ ≤ (2 * (A : ℝ)) * x := by
      have hKr : (K : ℝ) ≤ (A : ℝ) * x := by
        change (K : ℝ) ≤ (A : ℝ) * (Q : ℝ)
        exact_mod_cast hK
      linarith only [hKr]
    _ < x ^ 2 := by
      simpa only [pow_two] using mul_lt_mul_of_pos_right hA (zero_lt_one.trans_le hx₁)
    _ ≤ _ := pow_le_pow_right₀ hx₁ (by decide)
  calc
    _ ≤ (1 / x^3) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_right hMask hExp.le
    _ < 1 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_lt_one (by positivity)).mpr hKP

#print axioms bounded_joint_large_distinct_primes
#print axioms eventually_mask_lt_inverse_factor_cap

end QuantRowsToJoint39OmegaLarge
