import ChenBalancedSemiprimeDebit
import ChenPrimeBandHarmonics

namespace ChenMarkedMiddleBand

open Finset ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open scoped Classical

private theorem punctured_density_eq {R : (p : ℕ) → Finset (ZMod p)} {w r : ℕ}
    (hr : r.Prime) (hw : w < r) : puncturedDensity R w r = density R w := by
  unfold puncturedDensity density
  congr 1
  apply filter_true_of_mem
  intro p hp hDiv
  have hpW := (Nat.mem_primesLE.mp hp).1
  have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hp) hr).mp hDiv
  exact (not_lt_of_ge hpW) (he.symm ▸ hw)

/-- Explicit weighted debit on a marked middle interval. Every marked
prime is above the sieve cutoff, so the original six-root density remains. -/
theorem weighted_middle_band_le {R : (p : ℕ) → Finset (ZMod p)} {n w L U : ℕ}
    (hwL : w < L) (hL : 2 ≤ L) (hLU : L ≤ U)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    (S : ℕ → Finset ℕ) (W : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ r ∈ ChenPrimeBandHarmonics.primeBand L U,
      S r ⊆ sifted (puncturedRoots R r) w 0 n)
    (hDiv : ∀ r ∈ ChenPrimeBandHarmonics.primeBand L U, ∀ q ∈ S r, r ∣ q + 6)
    (hW : ∀ r ∈ ChenPrimeBandHarmonics.primeBand L U, ∀ q ∈ S r, W q ≤ M) :
    (∑ r ∈ ChenPrimeBandHarmonics.primeBand L U, ∑ q ∈ S r,
      2 * Real.log (r : ℝ) * Real.log (((q + 6) / r : ℕ) : ℝ) * W q) ≤
      8 * M * (n : ℝ) * density R w * Real.log ((n + 6 : ℕ) : ℝ) * Real.log 4 *
          (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
        2 * M * Real.log ((n + 6 : ℕ) : ℝ) * (4 * density R w + (w : ℝ) ^ 4128) *
          (Real.log 4 * (U : ℝ)) := by
  let P := ChenPrimeBandHarmonics.primeBand L U
  let V := density R w
  let B := Real.log ((n + 6 : ℕ) : ℝ)
  let E := (w : ℝ) ^ 4128
  have hV : 0 ≤ V := prod_nonneg fun p hp => by linarith only [(hLocal p (Nat.prime_of_mem_primesLE hp)).2]
  have hB : 0 ≤ B := Real.log_natCast_nonneg _
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEach (r : ℕ) (hr : r ∈ P) :
      (∑ q ∈ S r, 2 * Real.log (r : ℝ) * Real.log (((q + 6) / r : ℕ) : ℝ) * W q) ≤
        (8 * M * (n : ℝ) * V * B) * (Real.log (r : ℝ) / (r : ℝ)) +
          (2 * M * B * (4 * V + E)) * Real.log (r : ℝ) := by
    obtain ⟨hrI, hrP⟩ := mem_filter.mp hr
    have hrW := hwL.trans_le (mem_Icc.mp hrI).1
    have hh := weighted_punctured_prime_slice_le hrP hLocal (hS r hr) (hDiv r hr) W hM (hW r hr)
    rw [punctured_density_eq hrP hrW] at hh
    refine hh.trans_eq ?_
    change 2 * Real.log (r : ℝ) * B * M * (4 * ((n : ℝ) / (r : ℝ) + 1) * V + E) = _
    ring
  have hTheta : (∑ r ∈ P, Real.log (r : ℝ)) ≤ Real.log 4 * (U : ℝ) := by
    have hSub : P ⊆ U.primesLE := by
      rw [show P = (U.primesLE).filter (L ≤ ·) from ChenPrimeBandHarmonics.primeBand_eq_filter_primesLE L U]
      exact filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun p _ _ => Real.log_natCast_nonneg p)).trans
      (ChenPrimeBandHarmonics.sum_log_primesLE_le U)
  calc
    _ ≤ ∑ r ∈ P, ((8 * M * (n : ℝ) * V * B) * (Real.log (r : ℝ) / (r : ℝ)) +
        (2 * M * B * (4 * V + E)) * Real.log (r : ℝ)) := sum_le_sum hEach
    _ = (8 * M * (n : ℝ) * V * B) * (∑ r ∈ P, Real.log (r : ℝ) / (r : ℝ)) +
        (2 * M * B * (4 * V + E)) * (∑ r ∈ P, Real.log (r : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ (8 * M * (n : ℝ) * V * B) * (Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ))) +
        (2 * M * B * (4 * V + E)) * (Real.log 4 * (U : ℝ)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (ChenPrimeBandHarmonics.sum_log_div_primeBand_le hL hLU)
          (show 0 ≤ 8 * M * (n : ℝ) * V * B by positivity))
        (mul_le_mul_of_nonneg_left hTheta (show 0 ≤ 2 * M * B * (4 * V + E) by positivity))
    _ = _ := by dsimp only [V, B, E]; ring

end ChenMarkedMiddleBand
