import Mathlib

namespace Chen39GaussianDivisorProjection

/-- An axis with k+1 distinct prime factors has this excess on squarefree support. -/
def excess (k : ℕ) : ℕ := 2 ^ k - 1

def phaseRe (k : ℕ) : ℝ :=
  if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

def phaseIm (k : ℕ) : ℤ :=
  if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0

theorem fourthRootReal (n : ℕ) : (Complex.I ^ n).re = phaseRe n := by
  have four : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_mul_I]
  calc
    (Complex.I ^ n).re = (Complex.I ^ (n % 4)).re := by
      conv_lhs => rw [show n = n % 4 + 4 * (n / 4) by omega]
      rw [pow_add, pow_mul, four, one_pow, mul_one]
    _ = phaseRe n := by
      have hbound : n % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases h : n % 4 <;> norm_num [phaseRe, h, pow_succ, Complex.I_mul_I]

@[simp] theorem excess_zero : excess 0 = 0 := rfl

theorem excess_succ (k : ℕ) : excess (k + 1) = 2 * excess k + 1 := by
  have h : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold excess
  rw [pow_succ]
  omega

noncomputable def directed (u : ℝ) (k l : ℕ) : ℝ :=
  phaseRe (excess k + 2 * excess l) * u ^ (excess k + 2 * excess l)

@[simp] theorem directed_two_primes (u : ℝ) : directed u 0 0 = 1 := by
  norm_num [directed, phaseRe]

theorem directed_first_composite (u : ℝ) (k l : ℕ) :
    directed u (k + 1) l = 0 := by
  have h : (excess (k + 1) + 2 * excess l) % 4 = 1 ∨
           (excess (k + 1) + 2 * excess l) % 4 = 3 := by
    rw [excess_succ]
    omega
  rcases h with h | h <;> simp [directed, phaseRe, h]

theorem directed_second_composite (u : ℝ) (l : ℕ) :
    directed u 0 (l + 1) = -(u ^ (2 * excess (l + 1))) := by
  have h : (2 * excess (l + 1)) % 4 = 2 := by rw [excess_succ]; omega
  simp [directed, phaseRe, h]

theorem directed_lower (u : ℝ) (hu : 0 ≤ u) (k l : ℕ) :
    directed u k l ≤ if k = 0 ∧ l = 0 then 1 else 0 := by
  cases k with
  | zero =>
    cases l with
    | zero => simp
    | succ l =>
      rw [directed_second_composite]
      simp only [Nat.succ_ne_zero, and_false, ite_false]
      exact neg_nonpos.mpr (pow_nonneg hu _)
  | succ k => simp [directed_first_composite]

theorem total_real (k l : ℕ) :
    phaseRe (excess (k + l)) = if k = 0 ∧ l = 0 then 1 else 0 := by
  by_cases h : k + l = 0
  · have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    norm_num [hk, hl, phaseRe]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hodd : excess (k + l) % 4 = 1 ∨ excess (k + l) % 4 = 3 := by
      rw [hj, excess_succ]
      omega
    have hn : ¬(k = 0 ∧ l = 0) := by omega
    rcases hodd with e | e <;> norm_num [phaseRe, e, hn]

theorem total_negative_imaginary (k : ℕ) : phaseIm (excess (k + 2)) = -1 := by
  have h : excess (k + 2) % 4 = 3 := by
    rw [show k + 2 = (k + 1) + 1 by omega, excess_succ, excess_succ]
    omega
  norm_num [phaseIm, h]

end Chen39GaussianDivisorProjection
