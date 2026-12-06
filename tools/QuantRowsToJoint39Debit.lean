import QuantRowsToJoint39Moment

/-!
The original physical-space Chen debit is charged at the density of six
simultaneous rough forms, with a second smaller cutoff.
-/

namespace QuantRowsToJoint39Debit

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open QuantRowsToJoint39Moment
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos ChenSquareSample.BrunCut.rank_sum from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

/-- The original tolerance and envelope keep their exponential last-block
gain after the reflected line is sifted by six roots with a mixed cutoff. -/
theorem relative_debit_six (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (z Y b K : ℕ) (A : Finset ℕ) (α δ : ℝ),
        2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut X 131072 → D + 3 ≤ b →
        (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
        (∀ n ∈ A, 0 < n) →
        (∀ y ≤ z, slice A y ⊆ sifted R (min y Y) 0 X) →
        0 < α → α ≤ 1 → α * Real.log ((X : ℝ) + 3) ≤ Real.log (Y : ℝ) → 0 ≤ δ →
        (∑ n ∈ A, tolerance z n δ * pairEnvelope z b K n * divisorMoment m n) ≤
          C * (X : ℝ) * density R z * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D) := by
  obtain ⟨C, D, hC, hs⟩ := relative_divisor_moment_six (m + 2)
  refine ⟨C, D, hC, ?_⟩
  filter_upwards [hs] with X hX R z Y b K A α δ hY hYz hzX hb hLocal hA hSift hα ha hScaleY hδ
  have hz : 2 ≤ z := hY.trans hYz
  have hScaleZ : α * Real.log ((X : ℝ) + 3) ≤ Real.log (z : ℝ) :=
    hScaleY.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Y)) (Nat.cast_le.mpr hYz))
  let V := C * (X : ℝ) * density R z
  let coeff' (j : Index z) := (2 * (j.val : ℝ) + 3) ^ 2 / (2 : ℝ) ^ deg b K j
  let G := fun n : ℕ => divisorMoment (m + 2) n
  let incl := fun y n : ℕ => if Clean y n ∧ Clean y (n + 2) then G n else 0
  have hG (n : ℕ) : 0 ≤ G n := by dsimp only [G, divisorMoment]; positivity
  have hI (y n : ℕ) : 0 ≤ incl y n := by dsimp only [incl]; split_ifs <;> simp_all
  have hc (j : Index z) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    (QuantRowsToJoint39Moment.density_nonneg_local R z (fun p hp => (hLocal p hp).2))
  have hpt (n : ℕ) (hn : n ∈ A) : tolerance z n δ * pairEnvelope z b K n * divisorMoment m n ≤
      δ * incl z n + ∑ j : Index z, coeff' j * incl (bottom j) n := by
    have hn' := hA n hn
    have hrest : 0 ≤ ∑ j : Index z, coeff' j * incl (bottom j) n :=
      sum_nonneg (fun j _ => mul_nonneg (hc j) (hI _ _))
    by_cases h : Clean z n ∧ Clean z (n + 2)
    · have hm : divisorMoment m n ≤ G n := by
        apply mul_le_mul
        · exact pow_le_pow_right₀
            (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hn')) (by omega)
        · exact pow_le_pow_right₀
            (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))) (by omega)
        · positivity
        · positivity
      simp only [tolerance, ite_eq_left h, pairEnvelope, (envelope_clean hz h.1 b K).1,
        (envelope_clean hz h.2 b K).1, mul_one, incl]
      exact (mul_le_mul_of_nonneg_left hm hδ).trans (by linarith only [hrest])
    · simp only [tolerance, ite_eq_right h, one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hI z n)))
      by_cases he : pairEnvelope z b K n = 0
      · rw [he, zero_mul]
        exact hrest
      obtain ⟨j, h₁, h₂, hj⟩ := last_occupied hz hn' b K m h he
      apply le_trans _ (single_le_sum (s := (univ : Finset (Index z)))
        (f := fun i => coeff' i * incl (bottom i) n)
        (fun i _ => mul_nonneg (hc i) (hI _ _)) (mem_univ j))
      simpa only [incl, ite_eq_left (And.intro h₁ h₂), coeff', G] using hj
  let ratio (y : ℕ) := (1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))
  have hrow (y : ℕ) (hy : y ≤ z) : (∑ n ∈ A, incl y n) ≤ V * ratio (min y Y) ^ D := by
    dsimp only [incl]
    rw [← sum_filter]
    apply hX R (slice A y) (min y Y) z ((min_le_left ..).trans hy) hzX hLocal (hSift y hy)
    intro n hn
    obtain ⟨hnA, h1, h2⟩ := mem_filter.mp hn
    exact ⟨hA n hnA, fun p hp =>
      ⟨clean_mono (min_le_left ..) h1 p hp, clean_mono (min_le_left ..) h2 p hp⟩⟩
  have hratio (y : ℕ) : 0 ≤ ratio y := by
    dsimp only [ratio]
    have h₁ := Real.log_nonneg (show 1 ≤ (X : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) X])
    have h₂ := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hFullY : ratio Y ≤ 1 / α := full_log_ratio hα ha (by omega) hScaleY
  have hzRatio : ratio (min z Y) ≤ 1 / α := by simpa only [min_eq_right hYz] using hFullY
  have hzrow := (hrow z le_rfl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hratio (min z Y)) hzRatio D) hV)
  have hjRatio (j : Index z) : ratio (min (bottom j) Y) ≤ (2 : ℝ) ^ (j.val + 1) / α := by
    rcases le_total (bottom j) Y with h | h
    · rw [min_eq_left h]
      exact ChenSquareSample.RoughModel.edge_log_ratio hα ha (by omega) hScaleZ (j.val + 1)
    · rw [min_eq_right h]
      exact hFullY.trans (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hα.le)
  have hjrow (j : Index z) := (hrow (bottom j) (bottom_le hz j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hratio (min (bottom j) Y)) (hjRatio j) D) hV)
  apply (sum_le_sum hpt).trans
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hzrow hδ)
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjrow j) (hc j))).trans
  have hterm (j : Index z) :
      coeff' j * (V * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) =
        V * (coeff' j * (((2 : ℝ) ^ (j.val + 1)) / α) ^ D) := by ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (ChenSquareSample.BrunCut.rank_sum (z := z) b K D hb hα) hV
  apply (add_le_add le_rfl hh).trans_eq
  change δ * (V * (1 / α) ^ D) + V * (18 / ((2 : ℝ) ^ K * α ^ D)) =
    V * ((δ + 18 / (2 : ℝ) ^ K) / α ^ D)
  rw [one_div_pow]
  field_simp

#print axioms relative_debit_six

end QuantRowsToJoint39Debit
