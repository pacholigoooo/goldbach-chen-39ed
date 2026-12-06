import Chen39ReverseFareyBrun
import Chen39P2JointOmegaSwitch

/-! Power support for the shorter marked window and the dyadic low blocks. -/

set_option autoImplicit false

namespace Chen39P2JointOmegaLow

open Finset FareyBrun ErdosStraus.BrunHooley
open scoped Classical

private theorem geom_budget (m : ℕ) : (∑ j ∈ range m, 1 / (2 : ℝ)^j) ≤ 2 := by
  have hSum : ∀ n : ℕ, (∑ j ∈ range n, 1 / (2 : ℝ)^j) + 2 / (2 : ℝ)^n = 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      have hPiece : 1 / (2 : ℝ)^n + 2 / ((2 : ℝ)^n * 2) = 2 / (2 : ℝ)^n := by ring
      linarith only [ih, hPiece]
  have hNonneg : 0 ≤ 2 / (2 : ℝ)^m := by positivity
  linarith only [hSum m, hNonneg]

/-- Use the actual linear rank in each block of dyadically shrinking log width. -/
theorem sharp_farey_support {m : ℕ} (K : ℕ) (P : Fin m → Finset ℕ)
    (hDisj : Pairwise (fun j k => Disjoint (P j) (P k))) {z : ℝ} (hz : 1 ≤ z)
    (hBound : ∀ j p, p ∈ P j → (p : ℝ) ≤ edge z j.val)
    (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * rank K j.val + 1)
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ z ^ (4 * K + 10) := by
  have hPos (j : Fin m) : 1 ≤ edge z j.val := Real.one_le_exp (by
    exact div_nonneg (Real.log_nonneg hz) (by positivity))
  apply (selectedProduct_le_block_budget P hDisj k (fun j => edge z j.val) hPos hBound hf).trans
  have hRank (j : Fin m) : (k j : ℝ) ≤ (2 * (K : ℝ) + 1) + 2 * ((j.val : ℝ) + 1) := by
    have h := hk j
    unfold rank at h
    have h' : k j ≤ (2 * K + 1) + 2 * (j.val + 1) := by omega
    exact_mod_cast h'
  have hPrime : (∑ j : Fin m, (k j : ℝ) / (2 : ℝ)^j.val) ≤ 4 * (K : ℝ) + 10 := by
    calc
      _ ≤ ∑ j : Fin m, ((2 * (K : ℝ) + 1) + 2 * ((j.val : ℝ) + 1)) / (2 : ℝ)^j.val :=
        sum_le_sum fun j _ => div_le_div_of_nonneg_right (hRank j) (by positivity)
      _ = (2 * (K : ℝ) + 1) * (∑ j ∈ range m, 1 / (2 : ℝ)^j) +
          ∑ j ∈ range m, 2 * ((j : ℝ) + 1) / (2 : ℝ)^j := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j : ℕ => ((2 * (K : ℝ) + 1) + 2 * ((j : ℝ) + 1)) / (2 : ℝ)^j)]
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        have hGeom := mul_le_mul_of_nonneg_left (geom_budget m) (show 0 ≤ 2 * (K : ℝ) + 1 by positivity)
        linarith only [hGeom, weighted_geometric_budget m]
  have hEdge (j : Fin m) : edge z j.val ^ k j =
      Real.exp (Real.log z * ((k j : ℝ) / (2 : ℝ)^j.val)) := by
    rw [edge, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hEdge]
  rw [← Real.exp_sum, ← mul_sum, ← Real.exp_log (zero_lt_one.trans_le hz), ← Real.exp_nat_mul,
    Real.log_exp]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hPrime (Real.log_nonneg hz)]

theorem short_cut_product {X : ℕ} (hX : 1 ≤ X) :
    let Z := ⌈(X : ℝ) ^ (189 / 2000 : ℝ)⌉₊
    let Y := ⌈(X : ℝ) ^ (1811 / 6000 : ℝ)⌉₊
    1 ≤ Z ∧ Z ≤ Y ∧ X ≤ Z * Y ^ 3 := by
  intro Z Y
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hPow : 1 ≤ (X : ℝ) ^ (189 / 2000 : ℝ) := Real.one_le_rpow hX₁ (by norm_num)
  have hZa : (X : ℝ) ^ (189 / 2000 : ℝ) ≤ Z := Nat.le_ceil _
  have hYL : (X : ℝ) ^ (1811 / 6000 : ℝ) ≤ Y := Nat.le_ceil _
  refine ⟨by exact_mod_cast hPow.trans hZa,
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)), ?_⟩
  have hXPower : (X : ℝ) =
      (X : ℝ) ^ (189 / 2000 : ℝ) * ((X : ℝ) ^ (1811 / 6000 : ℝ))^3 := by
    rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
    norm_num
  have hBound : (X : ℝ) ≤ (Z : ℝ) * (Y : ℝ)^3 := by
    nth_rw 1 [hXPower]
    exact mul_le_mul hZa (pow_le_pow_left₀ (by positivity) hYL 3) (by positivity) (by positivity)
  exact_mod_cast hBound

theorem rank_eight_constants :
    (498 / 1000 : ℝ) + 42 / 21100 < 499999 / 1000000 ∧
      (499 / 1000 : ℝ) + 42 / 42500 < 499999 / 1000000 ∧
      (499999 / 1000000 : ℝ) < 1 / 2 ∧
    (2 : ℝ)^7 * (7 / 2)^19 / (19 : ℕ).factorial / (1 - (7 / 2 : ℝ) / 20) <
      28 / 1000000 := by
  norm_num [Nat.factorial]

theorem rank_ten_constants :
    (4999 / 10000 : ℝ) + 50 / 1000000 < 499999 / 1000000 ∧
      (499999 / 1000000 : ℝ) < 1 / 2 ∧
    (2 : ℝ)^7 * (7 / 2)^23 / (23 : ℕ).factorial / (1 - (7 / 2 : ℝ) / 24) <
      19 / 1000000000 := by
  norm_num [Nat.factorial]

theorem short_joint_indicator {X Q t v q : ℕ} (hX : 1 ≤ X) (ht : t < X)
    (hSq : Squarefree t)
    (hRough : ∀ r ∈ t.primeFactors, ⌈(X : ℝ) ^ (189 / 2000 : ℝ)⌉₊ ≤ r) :
    let Y := ⌈(X : ℝ) ^ (1811 / 6000 : ℝ)⌉₊
    Chen39TripleSwitch.chenDebit Y t -
      Chen39P2ElevenSwitch.companionDebit Y 11 t v -
      Chen39P2ElevenSwitch.companionDebit Y Q t q ≤
      if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 11 ∧
        q.primeFactorsList.length ≤ Q then 1 else 0 := by
  obtain ⟨hZ, hZY, hCap⟩ := short_cut_product hX
  exact Chen39P2JointOmegaSwitch.joint_three_weight_le_indicator
    hZ hZY (ht.trans_le hCap) hSq hRough

#print axioms sharp_farey_support
#print axioms short_cut_product
#print axioms rank_eight_constants
#print axioms rank_ten_constants
#print axioms short_joint_indicator

end Chen39P2JointOmegaLow
