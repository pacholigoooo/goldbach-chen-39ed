import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.Chebyshev

namespace ChenPrimeBandHarmonics

open Finset

def primeBand (L U : ℕ) : Finset ℕ :=
  (Icc L U).filter Nat.Prime

theorem primeBand_eq_filter_primesLE (L U : ℕ) :
    primeBand L U = U.primesLE.filter (fun p => L ≤ p) := by
  ext p
  simp only [primeBand, mem_filter, mem_Icc, Nat.mem_primesLE]
  tauto

theorem sum_log_primesLE_le (w : ℕ) :
    (∑ p ∈ w.primesLE, Real.log (p : ℝ)) ≤ Real.log 4 * (w : ℝ) := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg w)

private noncomputable def primeLog (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

private theorem primeLog_nonneg (p : ℕ) : 0 ≤ primeLog p := by
  unfold primeLog
  split <;> simp [Real.log_natCast_nonneg]

private theorem primeLog_partial_sum (j : ℕ) :
    (∑ p ∈ range (j + 1), primeLog p) = Chebyshev.theta (j : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_zero, sum_filter]
  rw [show range (j + 1) = Icc 0 j by ext p; simp]
  rfl

private theorem inv_succ_le_log_sub {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  have hnext : 0 < x + 1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hnext)
  rw [Real.log_div hx.ne' hnext.ne'] at hlog
  have hfrac : x / (x + 1) - 1 = -(x + 1)⁻¹ := by
    field_simp
    ring
  rw [hfrac] at hlog
  linarith only [hlog]

private theorem theta_step_le {j : ℕ} (hj : 0 < j) :
    ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹) * Chebyshev.theta (j : ℝ) ≤
      Real.log 4 * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
  have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj₁ : 0 < (j : ℝ) + 1 := by positivity
  have hCoeff : 0 ≤ (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hj₀ (by linarith))
  rw [Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ((j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹) * (Real.log 4 * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hj₀.le) hCoeff
    _ = Real.log 4 * ((j : ℝ) + 1)⁻¹ := by
      rw [mul_left_comm]
      congr 1
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_succ_le_log_sub hj₀) (by positivity)

/-- The log-weighted harmonic mass on a closed prime band, with an explicit
uniform Chebyshev constant. -/
theorem sum_log_div_primeBand_le {L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    (∑ p ∈ primeBand L U, Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) := by
  have hU : 0 < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSum :
      (∑ p ∈ primeBand L U, Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ Ico L (U + 1), (p : ℝ)⁻¹ * primeLog p := by
    rw [primeBand, sum_filter, Ico_add_one_right_eq_Icc]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [primeLog, hp, div_eq_mul_inv, mul_comm]
  have hAbel := sum_Ico_by_parts (fun p : ℕ => (p : ℝ)⁻¹) primeLog
    (m := L) (n := U + 1) (by omega)
  simp only [Nat.add_sub_cancel, smul_eq_mul, primeLog_partial_sum] at hAbel
  have hHead : (U : ℝ)⁻¹ * Chebyshev.theta (U : ℝ) ≤ Real.log 4 := by
    calc
      _ ≤ (U : ℝ)⁻¹ * (Real.log 4 * (U : ℝ)) := mul_le_mul_of_nonneg_left
        (Chebyshev.theta_le_log4_mul_x hU.le) (inv_nonneg.mpr hU.le)
      _ = _ := by rw [mul_left_comm, inv_mul_cancel₀ hU.ne', mul_one]
  have hBottom : 0 ≤ (L : ℝ)⁻¹ * ∑ p ∈ range L, primeLog p :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (sum_nonneg fun p _ => primeLog_nonneg p)
  have hTail :
      -(∑ p ∈ Ico L U, (((p + 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) * Chebyshev.theta (p : ℝ)) ≤
        Real.log 4 * (Real.log (U : ℝ) - Real.log (L : ℝ)) := by
    rw [← sum_neg_distrib]
    calc
      _ = ∑ p ∈ Ico L U,
          ((p : ℝ)⁻¹ - ((p + 1 : ℕ) : ℝ)⁻¹) * Chebyshev.theta (p : ℝ) := by
        apply sum_congr rfl
        intro p _
        ring
      _ ≤ ∑ p ∈ Ico L U, Real.log 4 * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) :=
        sum_le_sum fun p hp => theta_step_le (by have := (mem_Ico.mp hp).1; omega)
      _ = _ := by rw [← mul_sum, sum_Ico_sub (fun p : ℕ => Real.log (p : ℝ)) hLU]
  rw [hSum, hAbel]
  calc
    _ ≤ Real.log 4 + Real.log 4 * (Real.log (U : ℝ) - Real.log (L : ℝ)) := by
      linarith only [hHead, hBottom, hTail]
    _ = _ := by ring

theorem sum_inv_primeBand_le {L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    (∑ p ∈ primeBand L U, 1 / (p : ℝ)) ≤
      Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) / Real.log (L : ℝ) := by
  have hL₀ : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hLog : 0 < Real.log (L : ℝ) := Real.log_pos hL₀
  apply (le_div_iff₀ hLog).mpr
  rw [sum_mul]
  refine (sum_le_sum (fun p hp => ?_)).trans (sum_log_div_primeBand_le hL hLU)
  have hLp : L ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  calc
    1 / (p : ℝ) * Real.log (L : ℝ) = Real.log (L : ℝ) / (p : ℝ) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith only [hL₀]) (Nat.cast_le.mpr hLp)) (Nat.cast_nonneg p)

theorem sum_log_div_primesLE_le (w : ℕ) :
    (∑ p ∈ w.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log 4 * (1 + Real.log (w : ℝ)) := by
  by_cases hw : 2 ≤ w
  · have hBand : primeBand 2 w = w.primesLE := by
      rw [primeBand_eq_filter_primesLE]
      exact filter_true_of_mem fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
    have h := sum_log_div_primeBand_le (L := 2) (U := w) (by decide) hw
    rw [hBand] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  · have hEmpty : w.primesLE = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpw, hprime⟩ := Nat.mem_primesLE.mp hp
      exact hw (hprime.two_le.trans hpw)
    rw [hEmpty, sum_empty]
    positivity

#print axioms primeBand_eq_filter_primesLE
#print axioms sum_log_primesLE_le
#print axioms sum_log_div_primeBand_le
#print axioms sum_inv_primeBand_le
#print axioms sum_log_div_primesLE_le

end ChenPrimeBandHarmonics
