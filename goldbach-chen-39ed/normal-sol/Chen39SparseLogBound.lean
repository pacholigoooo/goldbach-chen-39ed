import Chen39FourRootUpper
import ChenLeastSparse

namespace Chen39SparseLogBound

open Finset Filter ChenLeastSparse
open scoped Classical Topology

private theorem log_at_least_one {q : ℕ} (hq : q % 6 = 5) :
    1 ≤ Real.log (q : ℝ) := by
  have hq₅ : (5 : ℝ) ≤ q := Nat.cast_le.mpr (show (5 : ℕ) ≤ q by omega)
  have he : Real.exp 1 ≤ (q : ℝ) := by linarith only [Real.exp_one_lt_d9, hq₅]
  simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos 1) he)

private theorem earlier_le_genuine (q : ℕ) :
    (smallerEndpoints q).card ≤ (Chen39FourRootUpper.genuineUpTo q).card := by
  apply card_le_card
  intro s hs
  obtain ⟨hRange, hChen, hSix⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hRange).trans (Nat.lt_succ_self q)), hChen, hSix⟩

private theorem log_le_endpoint_count {q : ℕ} (hq : q % 6 = 5) :
    Real.log (sparseModulus q : ℝ) ≤ Real.log 6 +
      (1 + ((Chen39FourRootUpper.genuineUpTo q).card : ℝ)) * Real.log (q : ℝ) := by
  have hq₀ : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq₀
  have hD : 0 < (sparseModulus q : ℝ) := Nat.cast_pos.mpr (sparseModulus_pos hq₀)
  have hP : (sparseModulus q : ℝ) ≤ 6 * (q : ℝ) ^ (1 + (smallerEndpoints q).card) := by
    exact_mod_cast sparseModulus_le q hq
  calc
    _ ≤ Real.log (6 * (q : ℝ) ^ (1 + (smallerEndpoints q).card)) := Real.log_le_log hD hP
    _ = Real.log 6 + (1 + ((smallerEndpoints q).card : ℝ)) * Real.log (q : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hqR.ne'), Real.log_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (Nat.cast_le.mpr (earlier_le_genuine q))) (Real.log_natCast_nonneg q))

private theorem eventually_log_four_le_nat : ∀ᶠ q : ℕ in atTop, Real.log (q : ℝ) ^ 4 ≤ (q : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), ChenRightWindowLogTwo.eventually_scale_log_pow_le 4
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with q hq hScale
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hq)
  have hBound : Real.log (q : ℝ) ≤ ChenRightWindowLogTwo.scaleLog q :=
    (Real.log_le_log hq₀ (by exact_mod_cast (show q ≤ 3 * q by omega))).trans
      (ChenRightWindowLogTwo.scale_log_ge_block_log q)
  exact (pow_le_pow_left₀ (Real.log_natCast_nonneg q) hBound _).trans (by
    simpa only [one_mul, Real.rpow_one] using hScale)

/-- The endpoint capacity reduces the logarithmic cost of the sparse modulus at large scales. -/
theorem sparse_modulus_log_mul_le_eventually : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
    q % 6 = 5 → Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ^ 3 ≤
      C * (q : ℝ) * (1 + Real.log (Real.log (q : ℝ))) ^ 2 := by
  obtain ⟨K, hK, hCount⟩ := Chen39FourRootUpper.endpoint_capacities
  have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  refine ⟨K + 1 + Real.log 6, by linarith, ?_⟩
  filter_upwards [hCount, eventually_log_four_le_nat] with q hCount hLog4 hq
  let L := Real.log (q : ℝ)
  let V := 1 + Real.log L
  have hL : 1 ≤ L := log_at_least_one hq
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hV : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hL]
  have hV₂ : (1 : ℝ) ≤ V ^ 2 := one_le_pow₀ hV
  have hBase : (q : ℝ) ≤ (q : ℝ) * V ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg q) hV₂
  have hL₄ : L ^ 4 ≤ (q : ℝ) * V ^ 2 := hLog4.trans hBase
  have hL₃ : L ^ 3 ≤ L ^ 4 := by
    rw [pow_succ L 3]
    exact le_mul_of_one_le_right (pow_nonneg hL₀ _) hL
  have hFixed := mul_le_mul_of_nonneg_left (hL₃.trans hL₄) h6
  have hScaled := mul_le_mul_of_nonneg_right (log_le_endpoint_count hq) (pow_nonneg hL₀ 3)
  have hQ : ((Chen39FourRootUpper.genuineUpTo q).card : ℝ) * L ^ 4 ≤ K * (q : ℝ) * V ^ 2 := hCount.1
  change Real.log (sparseModulus q : ℝ) * L ^ 3 ≤ (K + 1 + Real.log 6) * (q : ℝ) * V ^ 2
  change Real.log (sparseModulus q : ℝ) * L ^ 3 ≤
    (Real.log 6 + (1 + ((Chen39FourRootUpper.genuineUpTo q).card : ℝ)) * L) * L ^ 3 at hScaled
  nlinarith only [hScaled, hFixed, hL₄, hQ]

/-- A single constant works for every `q % 6 = 5`, including the finite initial range. -/
theorem sparse_modulus_log_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q % 6 = 5 →
    Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ^ 3 ≤
      C * (q : ℝ) * (1 + Real.log (Real.log (q : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hEv⟩ := sparse_modulus_log_mul_le_eventually
  obtain ⟨T, hT⟩ := eventually_atTop.mp hEv
  let remainder (q : ℕ) := (q : ℝ) * (1 + Real.log (Real.log (q : ℝ))) ^ 2
  let cost (q : ℕ) := Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ^ 3
  let initialCost := ∑ q ∈ range T, cost q / remainder q
  have hR₀ (q : ℕ) : 0 ≤ remainder q := mul_nonneg (Nat.cast_nonneg q) (sq_nonneg _)
  have hTerm (q : ℕ) : 0 ≤ cost q / remainder q := div_nonneg
    (mul_nonneg (Real.log_natCast_nonneg _) (pow_nonneg (Real.log_natCast_nonneg q) _)) (hR₀ q)
  have hPrefix : 0 ≤ initialCost := sum_nonneg fun q _ => hTerm q
  refine ⟨C + initialCost, add_pos_of_pos_of_nonneg hC hPrefix, ?_⟩
  intro q hq
  change cost q ≤ (C + initialCost) * (q : ℝ) * (1 + Real.log (Real.log (q : ℝ))) ^ 2
  rw [mul_assoc]
  change cost q ≤ (C + initialCost) * remainder q
  by_cases hqT : T ≤ q
  · have hBound : cost q ≤ C * remainder q := by simpa only [mul_assoc] using (hT q hqT hq)
    exact hBound.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hPrefix) (hR₀ q))
  · have hq₀ : 0 < q := by omega
    have hV : 1 ≤ 1 + Real.log (Real.log (q : ℝ)) := by
      linarith only [Real.log_nonneg (log_at_least_one hq)]
    have hR : 0 < remainder q := mul_pos (Nat.cast_pos.mpr hq₀) (pow_pos (zero_lt_one.trans_le hV) _)
    have hRatio : cost q / remainder q ≤ initialCost :=
      single_le_sum (fun i _ => hTerm i) (mem_range.mpr (lt_of_not_ge hqT))
    exact ((div_le_iff₀ hR).mp hRatio).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hR.le)

theorem sparse_modulus_log_le : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q % 6 = 5 →
    Real.log (sparseModulus q : ℝ) ≤
      C * (q : ℝ) * (1 + Real.log (Real.log (q : ℝ))) ^ 2 / Real.log (q : ℝ) ^ 3 := by
  obtain ⟨C, hC, h⟩ := sparse_modulus_log_mul_le
  refine ⟨C, hC, fun q hq => (le_div_iff₀ ?_).mpr (h q hq)⟩
  exact pow_pos (zero_lt_one.trans_le (log_at_least_one hq)) _

#print axioms sparse_modulus_log_mul_le
#print axioms sparse_modulus_log_le

end Chen39SparseLogBound
