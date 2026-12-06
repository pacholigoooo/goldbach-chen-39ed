import Chen39FiveAdjustedWeight
import Chen39RightProjection
import Mathlib.Algebra.BigOperators.Module

/-! A single right arithmetic progression for two exact target classes of 39ed. -/

namespace Chen39FixedFiveAPDual

open Finset Filter ArithmeticFunction Sol39Chen
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39Squarefree
open Chen39FiveAdjustedWeight
open scoped Classical Topology

open private Chen39FiveAdjustedWeight.weight_nonneg Chen39FiveAdjustedWeight.weight_upper
  Chen39FiveAdjustedWeight.sq_parts
  from Chen39FiveAdjustedWeight
open private Chen39RightProjection.left_upper from Chen39RightProjection

noncomputable section

def targetSlice (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 210 = 16 ∨ n % 210 = 184

def apInput (i : ℕ) : ℕ := 210 * i + 17

def apQuotient (i : ℕ) : ℕ := 42 * i + 5

def apLength (X : ℕ) : ℕ := (2 * (3 * X / 5)) / 210 + 1

private theorem clean_mod_ne_zero {z t l : ℕ} (hl : l.Prime) (hle : l ≤ z) (hc : Clean z t) :
    t % l ≠ 0 := by
  intro hz
  exact hc l (Nat.mem_primesLE.mpr ⟨hle, hl⟩) (Nat.dvd_of_mod_eq_zero hz)

private theorem offset_mod (q k m : ℕ) : (q + k) % m = (q % m + k) % m :=
  (Nat.mod_modEq q m).symm.add_right k

private theorem five_residue_gate {r s : ℕ} (hr : r < 5) (hs : s < 5)
    (hN : (s + r) % 5 = 1 ∨ (s + r) % 5 = 4)
    (h0 : r ≠ 0) (h2 : (r + 2) % 5 ≠ 0) (h6 : (r + 6) % 5 ≠ 0)
    (hp : s ≠ 0) (hp2 : (s + 2) % 5 ≠ 0) : r = 2 := by
  interval_cases r <;> interval_cases s <;> norm_num at *

private theorem seven_residue_gate {r s : ℕ} (hr : r < 7) (hs : s < 7)
    (hN : (s + r) % 7 = 2)
    (h0 : r ≠ 0) (h2 : (r + 2) % 7 ≠ 0) (h6 : (r + 6) % 7 ≠ 0) (h8 : (r + 8) % 7 ≠ 0)
    (hp : s ≠ 0) (hp2 : (s + 2) % 7 ≠ 0) : r = 3 := by
  interval_cases r <;> interval_cases s <;> norm_num at *

/-- The entire original candidate fiber in either selected target class has one right residue.
The actual six-form mask, including the squarefree product, remains the membership test. -/
theorem squarefree_reference_on_ap {X n q : ℕ} {γ : ℝ} (hz : 7 ≤ powerFloor X γ)
    (hn : n % 210 = 16 ∨ n % 210 = 184) (hq : q ∈ squarefreeFixedPowerRight X n γ) :
    q % 210 = 17 ∧ q ≤ 2 * (3 * X / 5) ∧ q ≤ n := by
  obtain ⟨ha, _⟩ := mem_filter.mp hq
  obtain ⟨hqI, hpI, _, _, hq₀, hq₂, hp₀, hp₂, hq₆, _, hq₆clean, hbclean, _⟩ :=
    mem_filter.mp (show q ∈ jointRight (3 * X / 5) n (powerFloor X γ) (powerFloor X γ) from ha)
  have hqU := (mem_Ioc.mp hqI).2
  have hpL := (mem_Ioc.mp hpI).1
  have hqN : q ≤ n := by omega
  have hn₅ : n % 5 = 1 ∨ n % 5 = 4 := by
    have h := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 210)
    rcases hn with h16 | h184
    · rw [h16] at h
      exact Or.inl h.symm
    · rw [h184] at h
      exact Or.inr h.symm
  have hn₇ : n % 7 = 2 := by
    have h := Nat.mod_mod_of_dvd n (by decide : 7 ∣ 210)
    rcases hn with h16 | h184
    · rw [h16] at h
      exact h.symm
    · rw [h184] at h
      exact h.symm
  have hfive (t : ℕ) (h : Clean (powerFloor X γ) t) : t % 5 ≠ 0 :=
    clean_mod_ne_zero (by decide) (by omega) h
  have hseven (t : ℕ) (h : Clean (powerFloor X γ) t) : t % 7 ≠ 0 :=
    clean_mod_ne_zero (by decide) hz h
  have hq₅ : q % 5 = 2 := by
    have hN : (((n - q) % 5) + q % 5) % 5 = n % 5 := by
      rw [← Nat.add_mod, Nat.sub_add_cancel hqN]
    refine five_residue_gate (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ?_
      (hfive _ hq₀) ?_ ?_ (hfive _ hp₀) ?_
    · rwa [hN]
    · rw [← offset_mod]
      exact hfive _ hq₂
    · rw [← offset_mod]
      exact hfive _ hq₆clean
    · rw [← offset_mod]
      exact hfive _ hp₂
  have hd5 : 5 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
  have hdiv : 5 * ((q + 8) / 5) = q + 8 := Nat.mul_div_cancel' hd5
  have h8₇ : (q + 8) % 7 ≠ 0 := by
    have hb := hseven _ hbclean
    rw [ChenAllResidueRows.stripFive, ite_eq_left hd5] at hb
    omega
  have hq₇ : q % 7 = 3 := by
    have hN : (((n - q) % 7) + q % 7) % 7 = 2 := by
      rwa [← Nat.add_mod, Nat.sub_add_cancel hqN]
    refine seven_residue_gate (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hN
      (hseven _ hq₀) ?_ ?_ ?_ (hseven _ hp₀) ?_
    · rw [← offset_mod]
      exact hseven _ hq₂
    · rw [← offset_mod]
      exact hseven _ hq₆clean
    · rwa [← offset_mod]
    · rw [← offset_mod]
      exact hseven _ hp₂
  have hq₃₀ : q ≡ 17 [MOD 30] := by
    change q % 30 = 17
    omega
  have hq₂₁₀ := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 30 7)).mp
    ⟨hq₃₀, (show q ≡ 17 [MOD 7] from hq₇)⟩
  exact ⟨hq₂₁₀, hqU, hqN⟩

theorem reference_left_slot {X n q : ℕ} {γ : ℝ} (hz : 7 ≤ powerFloor X γ)
    (hn : n % 210 = 16 ∨ n % 210 = 184) (hq : q ∈ squarefreeFixedPowerRight X n γ) :
    (n % 210 = 16 → (n - q) % 210 = 209) ∧
      (n % 210 = 184 → (n - q) % 210 = 167) := by
  obtain ⟨hr, _, hr'⟩ := squarefree_reference_on_ap hz hn hq
  constructor <;> omega

theorem adjusted_weight_in_ap (i : ℕ) :
    Chen39FiveAdjustedWeight.weight (apInput i) =
      (Real.log ((5 * apQuotient i - 2 : ℕ) : ℝ) * vonMangoldt (5 * apQuotient i - 2)) *
        (Real.log ((5 * apQuotient i : ℕ) : ℝ) * vonMangoldt (apQuotient i)) := by
  have h8 : apInput i + 8 = 5 * apQuotient i := by unfold apInput apQuotient; omega
  have h6 : apInput i + 6 = 5 * apQuotient i - 2 := by unfold apInput apQuotient; omega
  have hdiv : 5 ∣ apInput i + 8 := by rw [h8]; exact dvd_mul_right _ _
  unfold Chen39FiveAdjustedWeight.weight secondWeight
  rw [ite_eq_left hdiv, h6, h8, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]

private theorem sum_reference_in_ap {X n : ℕ} {γ : ℝ} (hz : 7 ≤ powerFloor X γ)
    (hn : n % 210 = 16 ∨ n % 210 = 184) (F : ℕ → ℝ) :
    (∑ q ∈ squarefreeFixedPowerRight X n γ, F q) =
      ∑ i ∈ range (apLength X),
        if apInput i ∈ squarefreeFixedPowerRight X n γ then F (apInput i) else 0 := by
  let S := squarefreeFixedPowerRight X n γ
  let I := (range (apLength X)).filter (fun i => apInput i ∈ S)
  have hSet : S = I.image apInput := by
    ext q
    constructor
    · intro hq
      obtain ⟨hr, hu, _⟩ := squarefree_reference_on_ap hz hn hq
      have hI : q / 210 ∈ range (apLength X) := by
        have hd : q / 210 ≤ (2 * (3 * X / 5)) / 210 := Nat.div_le_div_right hu
        apply mem_range.mpr
        exact Nat.lt_succ_of_le hd
      have hqI : apInput (q / 210) = q := by
        have hs := Nat.mod_add_div q 210
        unfold apInput
        omega
      exact mem_image.mpr ⟨q / 210, mem_filter.mpr ⟨hI, hqI.symm ▸ hq⟩, hqI⟩
    · intro hq
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hj).2
  have hInj : Function.Injective apInput := by intro i j h; unfold apInput at h; omega
  calc
    (∑ q ∈ S, F q) = ∑ q ∈ I.image apInput, F q := by rw [hSet]
    _ = ∑ i ∈ I, F (apInput i) := sum_image (fun i _ j _ hij => hInj hij)
    _ = ∑ i ∈ range (apLength X), if apInput i ∈ S then F (apInput i) else 0 :=
      sum_filter _ _

def apLoad (X : ℕ) (γ : ℝ) (B : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ n ∈ B, if apInput i ∈ squarefreeFixedPowerRight X n γ then 1 else 0

def projectionContains (X : ℕ) (γ : ℝ) (i : ℕ) : Prop :=
  ∃ n ∈ targetSlice X, apInput i ∈ squarefreeFixedPowerRight X n γ

def apResidual (X : ℕ) (γ price : ℝ) (i : ℕ) : ℝ :=
  if projectionContains X γ i then price - Chen39FiveAdjustedWeight.weight (apInput i) else 0

def projectionIndices (X : ℕ) (γ : ℝ) : Finset ℕ :=
  (range (apLength X)).filter (projectionContains X γ)

def positiveIndices (X : ℕ) (γ : ℝ) : Finset ℕ :=
  (projectionIndices X γ).filter (fun i => 0 < Chen39FiveAdjustedWeight.weight (apInput i))

private theorem ap_load_zero {X : ℕ} {γ : ℝ} {B : Finset ℕ} {i : ℕ}
    (hB : B ⊆ targetSlice X) (hP : ¬ projectionContains X γ i) :
    apLoad X γ B i = 0 := by
  unfold apLoad
  apply sum_eq_zero
  intro n hn
  exact ite_eq_right (fun hq => hP ⟨n, hB hn, hq⟩)

theorem indexed_dual_sum_eq {X : ℕ} {γ : ℝ} {B : Finset ℕ}
    (hz : 7 ≤ powerFloor X γ) (hB : B ⊆ targetSlice X) (F : ℕ → ℝ) :
    (∑ n ∈ B, ∑ q ∈ squarefreeFixedPowerRight X n γ, F q) =
      ∑ i ∈ range (apLength X), apLoad X γ B i * F (apInput i) := by
  calc
    _ = ∑ n ∈ B, ∑ i ∈ range (apLength X),
        if apInput i ∈ squarefreeFixedPowerRight X n γ then F (apInput i) else 0 := by
      apply sum_congr rfl
      intro n hn
      exact sum_reference_in_ap hz (mem_filter.mp (hB hn)).2 F
    _ = ∑ i ∈ range (apLength X), ∑ n ∈ B,
        if apInput i ∈ squarefreeFixedPowerRight X n γ then F (apInput i) else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [apLoad, sum_mul]
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp

theorem indexed_dual_residual_eq {X : ℕ} {γ price : ℝ} {B : Finset ℕ}
    (hz : 7 ≤ powerFloor X γ) (hB : B ⊆ targetSlice X) :
    (∑ n ∈ B, ∑ q ∈ squarefreeFixedPowerRight X n γ,
      (price - Chen39FiveAdjustedWeight.weight q)) =
      ∑ i ∈ range (apLength X), apLoad X γ B i * apResidual X γ price i := by
  rw [indexed_dual_sum_eq hz hB]
  apply sum_congr rfl
  intro i _
  by_cases hP : projectionContains X γ i
  · simp [apResidual, hP]
  · rw [ap_load_zero hB hP, zero_mul, zero_mul]

theorem projected_positive_weight_has_three_primes {X i : ℕ} {γ : ℝ}
    (hP : projectionContains X γ i) (hpos : 0 < Chen39FiveAdjustedWeight.weight (apInput i)) :
    (apQuotient i).Prime ∧ (apInput i).Prime ∧ (apInput i + 6).Prime := by
  obtain ⟨n, _, hq⟩ := hP
  obtain ⟨hJ, hsf⟩ := mem_filter.mp hq
  obtain ⟨_, _, hChen, _⟩ := mem_filter.mp (show
    apInput i ∈ jointRight (3 * X / 5) n (powerFloor X γ) (powerFloor X γ) from hJ)
  have hFar := (Chen39FiveAdjustedWeight.sq_parts hsf).2
  have hd : apQuotient i ∣ apInput i + 8 := ⟨5, by unfold apInput apQuotient; omega⟩
  have hbSq := hFar.squarefree_of_dvd hd
  have hPrime₆ := (Chen39FiveAdjustedWeight.support hsf hpos).1
  rw [adjusted_weight_in_ap] at hpos
  have hSecond := pos_of_mul_pos_right hpos
    (mul_nonneg (Real.log_natCast_nonneg _) vonMangoldt_nonneg)
  have hbPos := pos_of_mul_pos_right hSecond (Real.log_natCast_nonneg _)
  exact ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hbSq, vonMangoldt_pos_iff.mp hbPos⟩,
    hChen.1, hPrime₆⟩

theorem ap_load_le_left_pool (X : ℕ) (γ : ℝ) (B : Finset ℕ) (i : ℕ) :
    apLoad X γ B i ≤ (Chen39RightProjection.leftPool X γ).card := by
  let J := B.filter (fun n => apInput i ∈ squarefreeFixedPowerRight X n γ)
  have heq : apLoad X γ B i = (J.card : ℝ) := by
    rw [apLoad, ← sum_filter]
    simp [J]
  rw [heq]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n : ℕ => n - apInput i)
  · intro n hn
    have hq := (mem_filter.mp (show n ∈ J from hn)).2
    obtain ⟨_, hpI, _, _, _, _, hp₀, hp₂, _⟩ := mem_filter.mp (show
      apInput i ∈ jointRight (3 * X / 5) n (powerFloor X γ) (powerFloor X γ) from
        (mem_filter.mp hq).1)
    exact mem_filter.mpr ⟨hpI, hp₀, hp₂⟩
  · intro n hn n' hn' he
    have hleft (t : ℕ) (ht : t ∈ J) : apInput i ≤ t := by
      have hq := (mem_filter.mp ht).2
      have hpI := (mem_filter.mp (show
        apInput i ∈ jointRight (3 * X / 5) t (powerFloor X γ) (powerFloor X γ) from
          (mem_filter.mp hq).1)).2.1
      have hlow := (mem_Ioc.mp hpI).1
      omega
    have h₀ := hleft n hn
    have h₁ := hleft n' hn'
    change n - apInput i = n' - apInput i at he
    omega

theorem ap_reference_capacity {X : ℕ} {γ : ℝ} {B : Finset ℕ}
    (hz : 7 ≤ powerFloor X γ) (hB : B ⊆ targetSlice X) :
    (∑ n ∈ B, ((squarefreeFixedPowerRight X n γ).card : ℝ)) ≤
      ((Chen39RightProjection.leftPool X γ).card : ℝ) * (projectionIndices X γ).card := by
  have hEq := indexed_dual_sum_eq hz hB (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hEq
  rw [hEq]
  have hProj : (∑ i ∈ projectionIndices X γ, apLoad X γ B i) =
      ∑ i ∈ range (apLength X), apLoad X γ B i := by
    apply sum_subset (filter_subset _ _)
    intro i hi hi'
    apply ap_load_zero hB
    exact fun hP => hi' (mem_filter.mpr ⟨hi, hP⟩)
  rw [← hProj]
  calc
    _ ≤ ∑ _i ∈ projectionIndices X γ, ((Chen39RightProjection.leftPool X γ).card : ℝ) :=
      sum_le_sum (fun i _ => ap_load_le_left_pool X γ B i)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

def prefixSum (f : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, f i

theorem terminal_prefix_eq (X : ℕ) (γ price : ℝ) :
    prefixSum (apResidual X γ price) (apLength X) =
      price * ((projectionIndices X γ).card : ℝ) -
        ∑ i ∈ projectionIndices X γ, Chen39FiveAdjustedWeight.weight (apInput i) := by
  unfold prefixSum apResidual projectionIndices
  rw [← sum_filter, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm]

/-- Even the single terminal-prefix upper bound already requires a stock of
genuine right triples on this very progression. -/
theorem terminal_bound_forces_right_stock {X : ℕ} {γ price U : ℝ}
    (hU : prefixSum (apResidual X γ price) (apLength X) ≤ U) :
    price * ((projectionIndices X γ).card : ℝ) - U ≤
      (2 * Real.log ((2 * X + 8 : ℕ) : ℝ) ^ 4) * ((positiveIndices X γ).card : ℝ) := by
  have hM (i : ℕ) (hi : i ∈ positiveIndices X γ) :
      Chen39FiveAdjustedWeight.weight (apInput i) ≤ 2 * Real.log ((2 * X + 8 : ℕ) : ℝ) ^ 4 := by
    have hP := (mem_filter.mp (mem_filter.mp hi).1).2
    obtain ⟨n, _, hq⟩ := hP
    have hb := (mem_Ioc.mp (mem_filter.mp (show
      apInput i ∈ jointRight (3 * X / 5) n (powerFloor X γ) (powerFloor X γ) from
        (mem_filter.mp hq).1)).1).2
    exact Chen39FiveAdjustedWeight.weight_upper (by omega)
  rw [terminal_prefix_eq] at hU
  calc
    _ ≤ ∑ i ∈ projectionIndices X γ, Chen39FiveAdjustedWeight.weight (apInput i) := by linarith
    _ = ∑ i ∈ positiveIndices X γ, Chen39FiveAdjustedWeight.weight (apInput i) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hi'
      refine le_antisymm (le_of_not_gt ?_) (Chen39FiveAdjustedWeight.weight_nonneg _)
      exact fun hpos => hi' (mem_filter.mpr ⟨hi, hpos⟩)
    _ ≤ ∑ _i ∈ positiveIndices X γ, 2 * Real.log ((2 * X + 8 : ℕ) : ℝ) ^ 4 :=
      sum_le_sum hM
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

def downVariation (K : ℕ) (w : ℕ → ℝ) : ℝ :=
  w (K - 1) + ∑ i ∈ range (K - 1), max 0 (w i - w (i + 1))

def upVariation (K : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (K - 1), max 0 (w (i + 1) - w i)

/-- Signed partial summation. Upward jumps of the load use the lower prefix bound. -/
theorem abel_signed_budget (K : ℕ) (w f : ℕ → ℝ) (U L : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hP : ∀ j ≤ K, -L ≤ prefixSum f j ∧ prefixSum f j ≤ U) :
    (∑ i ∈ range K, w i * f i) ≤ U * downVariation K w + L * upVariation K w := by
  have hAbel : (∑ i ∈ range K, w i * f i) =
      w (K - 1) * prefixSum f K +
        ∑ i ∈ range (K - 1), (w i - w (i + 1)) * prefixSum f (i + 1) := by
    calc
      _ = w (K - 1) * prefixSum f K -
          ∑ i ∈ range (K - 1), (w (i + 1) - w i) * prefixSum f (i + 1) := by
        simpa only [smul_eq_mul, prefixSum] using sum_range_by_parts w f K
      _ = _ := by
        rw [sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        apply sum_congr rfl
        intro i _
        ring
  have hTerm (i : ℕ) (hi : i ∈ range (K - 1)) :
      (w i - w (i + 1)) * prefixSum f (i + 1) ≤
        U * max 0 (w i - w (i + 1)) + L * max 0 (w (i + 1) - w i) := by
    have hil := mem_range.mp hi
    have hiK : i + 1 ≤ K := by omega
    by_cases h : w i ≤ w (i + 1)
    · have hneg := sub_nonpos.mpr h
      have hpos := sub_nonneg.mpr h
      rw [max_eq_left hneg, max_eq_right hpos, mul_zero, zero_add]
      calc
        _ = -((w (i + 1) - w i) * prefixSum f (i + 1)) := by ring
        _ ≤ -((w (i + 1) - w i) * (-L)) :=
          neg_le_neg (mul_le_mul_of_nonneg_left (hP _ hiK).1 hpos)
        _ = _ := by ring
    · have h' := le_of_not_ge h
      have hpos := sub_nonneg.mpr h'
      have hneg := sub_nonpos.mpr h'
      rw [max_eq_right hpos, max_eq_left hneg, mul_zero, add_zero, mul_comm U]
      exact mul_le_mul_of_nonneg_left (hP _ hiK).2 hpos
  rw [hAbel]
  calc
    _ ≤ w (K - 1) * U +
        ∑ i ∈ range (K - 1),
          (U * max 0 (w i - w (i + 1)) + L * max 0 (w (i + 1) - w i)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hP K le_rfl).2 (hw _)) (sum_le_sum hTerm)
    _ = _ := by simp only [downVariation, upVariation, sum_add_distrib, ← mul_sum]; ring

private theorem load_nonneg (X : ℕ) (γ : ℝ) (B : Finset ℕ) (i : ℕ) :
    0 ≤ apLoad X γ B i := by
  unfold apLoad
  apply sum_nonneg
  intro n _
  split_ifs <;> norm_num

private theorem failed_mass_zero {X n : ℕ} {γ : ℝ} (h : ¬ HasRepresentation n) :
    Chen39FiveAdjustedWeight.mass X n γ = 0 := by
  refine le_antisymm (le_of_not_gt (fun hp => h (Chen39FiveAdjustedWeight.positive_mass_witness hp))) ?_
  exact sum_nonneg fun q _ => Chen39FiveAdjustedWeight.weight_nonneg q

/-- On each genuine failure, the entire positive reference price must be paid by
the two one-dimensional prefix deficits against the true load. -/
theorem failure_prefix_budget {X : ℕ} {γ price low U L : ℝ} {B : Finset ℕ}
    (hz : 7 ≤ powerFloor X γ) (hB : B ⊆ targetSlice X) (hprice : 0 ≤ price)
    (hLow : ∀ n ∈ B, low ≤ ((squarefreeFixedPowerRight X n γ).card : ℝ))
    (hF : ∀ n ∈ B, ¬ HasRepresentation n)
    (hP : ∀ j ≤ apLength X, -L ≤ prefixSum (apResidual X γ price) j ∧
      prefixSum (apResidual X γ price) j ≤ U) :
    (B.card : ℝ) * price * low ≤
      U * downVariation (apLength X) (apLoad X γ B) +
        L * upVariation (apLength X) (apLoad X γ B) := by
  calc
    (B.card : ℝ) * price * low = ∑ _n ∈ B, price * low := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ n ∈ B, price * ((squarefreeFixedPowerRight X n γ).card : ℝ) :=
      sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hLow n hn) hprice)
    _ = ∑ n ∈ B, ∑ q ∈ squarefreeFixedPowerRight X n γ,
        (price - Chen39FiveAdjustedWeight.weight q) := by
      apply sum_congr rfl
      intro n hn
      rw [sum_sub_distrib]
      change _ = (∑ _q ∈ squarefreeFixedPowerRight X n γ, price) -
        Chen39FiveAdjustedWeight.mass X n γ
      rw [failed_mass_zero (hF n hn), sub_zero, sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ range (apLength X), apLoad X γ B i * apResidual X γ price i :=
      indexed_dual_residual_eq hz hB
    _ ≤ _ := abel_signed_budget _ _ _ U L (load_nonneg X γ B) hP

private theorem target_slice_card_lower {X : ℕ} (hX : 1680 ≤ X) :
    (X : ℝ) / 1680 ≤ (targetSlice X).card := by
  have hNat : X / 840 ≤ (targetSlice X).card := by
    let f (i : ℕ) := 210 * ((X + X / 2) / 210 + 1 + i) + 16
    rw [← card_range (X / 840)]
    apply card_le_card_of_injOn f
    · intro i hi
      have hIR := mem_range.mp hi
      apply mem_filter.mpr
      dsimp only [f]
      exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl (by omega)⟩
    · intro i _ j _ hij
      dsimp only [f] at hij
      omega
  have hCast : (X : ℝ) ≤ 1680 * ((X / 840 : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 1680 * (X / 840) by omega)
  exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 1680)).mpr
    (by linarith only [hCast])).trans (Nat.cast_le.mpr hNat)

/-- The true six-form reference already supplies the expected rough inventory on
this one progression. A small terminal Mangoldt deficit would have to convert it. -/
theorem reference_projection_supply :
    ∃ γ c : ℝ, 0 < γ ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 4 ≤ (projectionIndices X γ).card := by
  obtain ⟨c, γ, ρ, _, hc, hγ, hρ, _, hCount⟩ := fixed_power_joint_squarefree_count
  obtain ⟨C, hC, hUpper⟩ := Chen39RightProjection.left_upper hγ
  let natGrowth := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrowth := ((tendsto_rpow_atTop hρ).comp natGrowth).eventually_ge_atTop (3360 * 1050 ^ 2)
  have hFloor := ((tendsto_rpow_atTop hγ).comp natGrowth).eventually_ge_atTop 7
  refine ⟨γ, c / (6720 * C), hγ, by positivity, ?_⟩
  filter_upwards [hCount, hUpper, hGrowth, hFloor, eventually_ge_atTop (1680 : ℕ)]
    with X hCount hUpper hGrowth hFloor hX
  obtain ⟨E, hE, hGood⟩ := hCount
  let G := targetSlice X \ E
  let L := 1 + Real.log (X : ℝ)
  have hLX : 0 < L := by dsimp only [L]; linarith only [Real.log_natCast_nonneg X]
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz : 7 ≤ powerFloor X γ := Nat.le_floor hFloor
  have hGE : (E.card : ℝ) ≤ (X : ℝ) / 3360 := by
    have hp := (div_le_one (Real.rpow_pos_of_pos hx ρ)).mpr hGrowth
    calc
      _ ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) := hE
      _ = (X : ℝ) / 3360 * ((3360 * 1050 ^ 2) / (X : ℝ) ^ ρ) := by
        rw [Real.rpow_sub hx, Real.rpow_one]
        ring
      _ ≤ (X : ℝ) / 3360 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := mul_one _
  have hSplit : ((targetSlice X).card : ℝ) ≤ (G.card : ℝ) + (E.card : ℝ) := by
    have hSub : targetSlice X ⊆ G ∪ E := by
      intro n hn
      by_cases he : n ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, he⟩)
    exact_mod_cast (card_le_card hSub).trans (card_union_le _ _)
  have hG : (X : ℝ) / 3360 ≤ (G.card : ℝ) := by
    linarith only [target_slice_card_lower hX, hGE, hSplit]
  have hRef (n : ℕ) (hn : n ∈ G) :
      (c / 2) * (X : ℝ) / L ^ 6 ≤ ((squarefreeFixedPowerRight X n γ).card : ℝ) := by
    obtain ⟨hnS, he⟩ := mem_sdiff.mp hn
    obtain ⟨hI, hSlot⟩ := mem_filter.mp hnS
    obtain ⟨hL, hU⟩ := mem_Icc.mp hI
    exact (hGood n (by omega) hU (by omega) he).2.1
  have hPool : ((Chen39RightProjection.leftPool X γ).card : ℝ) ≤ C * (X : ℝ) / L ^ 2 :=
    (le_div_iff₀ (pow_pos hLX 2)).mpr hUpper
  have hComp :
      (X : ℝ) / 3360 * ((c / 2) * (X : ℝ) / L ^ 6) ≤
        (C * (X : ℝ) / L ^ 2) * ((projectionIndices X γ).card : ℝ) := by
    calc
      _ ≤ (G.card : ℝ) * ((c / 2) * (X : ℝ) / L ^ 6) :=
        mul_le_mul_of_nonneg_right hG (by positivity)
      _ = ∑ _n ∈ G, (c / 2) * (X : ℝ) / L ^ 6 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ G, ((squarefreeFixedPowerRight X n γ).card : ℝ) := sum_le_sum hRef
      _ ≤ ((Chen39RightProjection.leftPool X γ).card : ℝ) *
          ((projectionIndices X γ).card : ℝ) := ap_reference_capacity hz sdiff_subset
      _ ≤ _ := mul_le_mul_of_nonneg_right hPool (Nat.cast_nonneg _)
  have hPow := mul_le_mul_of_nonneg_right hComp (pow_nonneg hLX.le 6)
  have hLHS : (X : ℝ) / 3360 * ((c / 2) * (X : ℝ) / L ^ 6) * L ^ 6 =
      c * (X : ℝ) ^ 2 / 6720 := by
    field_simp [hLX.ne']
    ring
  have hRHS : (C * (X : ℝ) / L ^ 2) * ((projectionIndices X γ).card : ℝ) * L ^ 6 =
      (C * (X : ℝ)) * (((projectionIndices X γ).card : ℝ) * L ^ 4) := by
    field_simp [hLX.ne']
  rw [hLHS, hRHS] at hPow
  apply (div_le_iff₀ (pow_pos hLX 4)).mpr
  apply (mul_le_mul_iff_of_pos_left (mul_pos hC hx)).mp
  rw [show C * (X : ℝ) * (c / (6720 * C) * (X : ℝ)) = c * (X : ℝ) ^ 2 / 6720 by
    field_simp [hC.ne']]
  exact hPow

#print axioms squarefree_reference_on_ap
#print axioms reference_left_slot
#print axioms adjusted_weight_in_ap
#print axioms indexed_dual_residual_eq
#print axioms projected_positive_weight_has_three_primes
#print axioms ap_reference_capacity
#print axioms terminal_bound_forces_right_stock
#print axioms failure_prefix_budget
#print axioms reference_projection_supply

end

end Chen39FixedFiveAPDual
