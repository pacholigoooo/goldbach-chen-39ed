import Chen39ExplicitFareyGap140
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Sharpened Farey support and the fixed large shells of the five-root sieve. -/

namespace Chen39FareyMertensAudit

open Filter Finset FareyBrun ErdosStraus.BrunHooley
open scoped Classical Topology

noncomputable section

private theorem geometric_weight_le_two (m : ℕ) :
    (∑ j : Fin m, 1 / (2 : ℝ) ^ j.val) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / (2 : ℝ) ^ j) m]
  simpa only [one_div, inv_pow] using sum_geometric_two_le m

private theorem weighted_rank_sum (m K : ℕ) :
    (∑ j : Fin m, (2 * rank K j.val : ℝ) / (2 : ℝ) ^ j.val) ≤ 4 * K + 8 := by
  have hWeighted := weighted_geometric_budget m
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => 2 * (j + 1 : ℝ) / 2 ^ j) m] at hWeighted
  have hBase := mul_le_mul_of_nonneg_left (geometric_weight_le_two m) (show 0 ≤ 2 * (K : ℝ) by positivity)
  have hEq :
      (∑ j : Fin m, (2 * rank K j.val : ℝ) / (2 : ℝ) ^ j.val) =
        (∑ j : Fin m, 2 * (j.val + 1 : ℝ) / 2 ^ j.val) +
          2 * K * (∑ j : Fin m, 1 / (2 : ℝ) ^ j.val) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [rank, Nat.cast_add, Nat.cast_one]
    ring
  rw [hEq]
  linarith only [hWeighted, hBase]

private theorem rank_support_of_budget {m d : ℕ} (P : Fin m → Finset ℕ)
    (hDisjoint : Pairwise (fun j k => Disjoint (P j) (P k))) {w : ℝ} (hw : 1 ≤ w)
    (hBound : ∀ j p, p ∈ P j → (p : ℝ) ≤ edge w j.val)
    (k : Fin m → ℕ) (hDegree : (∑ j : Fin m, (k j : ℝ) / 2 ^ j.val) ≤ (d : ℝ))
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ w ^ d := by
  have hEdge (j : Fin m) : 1 ≤ edge w j.val :=
    Real.one_le_exp (div_nonneg (Real.log_nonneg hw) (by positivity))
  apply (selectedProduct_le_block_budget P hDisjoint k (fun j => edge w j.val) hEdge hBound hf).trans
  have hPow (j : Fin m) : edge w j.val ^ k j =
      Real.exp (Real.log w * ((k j : ℝ) / 2 ^ j.val)) := by
    rw [edge, ← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [hPow]
  rw [← Real.exp_sum, ← mul_sum, ← Real.exp_log (zero_lt_one.trans_le hw),
    ← Real.exp_nat_mul, Real.log_exp]
  exact Real.exp_le_exp.mpr (by
    rw [mul_comm (d : ℝ)]
    exact mul_le_mul_of_nonneg_left hDegree (Real.log_nonneg hw))

/-- The sharper support applies even when every block uses its odd rank. -/
theorem rank_support_all_odd {m : ℕ} (K : ℕ) (P : Fin m → Finset ℕ)
    (hDisjoint : Pairwise (fun j k => Disjoint (P j) (P k))) {w : ℝ} (hw : 1 ≤ w)
    (hBound : ∀ j p, p ∈ P j → (p : ℝ) ≤ edge w j.val)
    (k : Fin m → ℕ) (hRank : ∀ j, k j ≤ 2 * rank K j.val + 1)
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ w ^ (4 * K + 10) := by
  apply rank_support_of_budget P hDisjoint hw hBound k _ hf
  have hDegree : (∑ j : Fin m, (k j : ℝ) / 2 ^ j.val) ≤
      (∑ j : Fin m, (2 * rank K j.val : ℝ) / 2 ^ j.val) +
        (∑ j : Fin m, 1 / (2 : ℝ) ^ j.val) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hRank j) (by positivity)
  push_cast
  linarith only [hDegree, weighted_rank_sum m K, geometric_weight_le_two m]

/-- A single odd correction raises the even support by at most one power of the cutoff. -/
theorem rank_support_one_odd {m : ℕ} (K : ℕ) (P : Fin m → Finset ℕ)
    (hDisjoint : Pairwise (fun j k => Disjoint (P j) (P k))) {w : ℝ} (hw : 1 ≤ w)
    (hBound : ∀ j p, p ∈ P j → (p : ℝ) ≤ edge w j.val)
    (k : Fin m → ℕ) (j₀ : Fin m)
    (hRank : ∀ j, k j ≤ 2 * rank K j.val + (if j = j₀ then 1 else 0))
    {f : Fin m → Finset ℕ} (hf : f ∈ choices P k) :
    (selectedProduct f : ℝ) ≤ w ^ (4 * K + 9) := by
  apply rank_support_of_budget P hDisjoint hw hBound k _ hf
  have hDegree : (∑ j : Fin m, (k j : ℝ) / 2 ^ j.val) ≤
      (∑ j : Fin m, (2 * rank K j.val : ℝ) / 2 ^ j.val) +
        (∑ j : Fin m, if j = j₀ then 1 / (2 : ℝ) ^ j.val else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases h : j = j₀
    · rw [ite_eq_left h, ← add_div]
      exact div_le_div_of_nonneg_right (by simpa only [ite_eq_left h, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr (hRank j))
        (by positivity)
    · rw [ite_eq_right h, add_zero]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by simpa [h] using hRank j)) (by positivity)
  have hOne : (∑ j : Fin m, if j = j₀ then 1 / (2 : ℝ) ^ j.val else 0) ≤ 1 := by
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  push_cast
  linarith only [hDegree, weighted_rank_sum m K, hOne]

/-- For a fixed Farey block the five-root bound is a consequence of prime reciprocal Mertens.
The conclusion is uniform over all local densities below the same prime-wise majorant. -/
theorem eventually_five_root_head_mass (j : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ g : ℕ → ℝ,
      (∀ p ∈ FareyBrun.blocks 210 w j, g p ≤ 5 / ((p : ℝ) - 1)) →
      (∑ p ∈ FareyBrun.blocks 210 w j, g p) ≤ 7 / 2 := by
  let a := 1 / (2 : ℝ) ^ (j + 1)
  let b := 1 / (2 : ℝ) ^ j
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hab₂ : b / a = 2 := by
    dsimp only [a, b]
    rw [pow_succ]
    field_simp
  have hLimit := Chen39SwitchedPrimeBands.reciprocal_limit ha hab
  rw [hab₂] at hLimit
  have hMass := hLimit.eventually_lt_const (show Real.log 2 < 7 / 2 / (501 / 100 : ℝ) by
    linarith only [Real.log_two_lt_d9])
  have hLarge := ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (501 : ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hMass, hLarge] with w hw hMass hLarge g hg
  have hw₀ : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : edge (w : ℝ) (j + 1) = (w : ℝ) ^ a := by
    rw [edge, Real.rpow_def_of_pos hw₀]
    dsimp only [a]
    congr 1
    ring
  have hR : edge (w : ℝ) j = (w : ℝ) ^ b := by
    rw [edge, Real.rpow_def_of_pos hw₀]
    dsimp only [b]
    congr 1
    ring
  have hSub : FareyBrun.blocks 210 w j ⊆ Chen39SwitchedPrimeBands.band w a b := by
    intro p hp
    obtain ⟨hGood, hpL, hpR⟩ := mem_filter.mp hp
    exact Chen39SwitchedPrimeBands.mem_band.mpr
      ⟨(mem_filter.mp (mem_filter.mp hGood).1).2, hL ▸ hpL, hR ▸ hpR⟩
  calc
    _ ≤ ∑ p ∈ FareyBrun.blocks 210 w j, (501 / 100 : ℝ) * (1 / p) := by
      apply sum_le_sum
      intro p hp
      have hpL := (Chen39SwitchedPrimeBands.mem_band.mp (hSub hp)).2.1
      change (501 : ℝ) ≤ (w : ℝ) ^ a at hLarge
      have hp₀ : (501 : ℝ) < p := hLarge.trans_lt hpL
      apply (hg p hp).trans
      rw [mul_one_div, div_le_div_iff₀]
      · linarith only [hp₀]
      · linarith only [hp₀]
      · linarith only [hp₀]
    _ ≤ (501 / 100 : ℝ) * ∑ p ∈ Chen39SwitchedPrimeBands.band w a b, 1 / (p : ℝ) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)) (by positivity)
    _ ≤ 7 / 2 := by
      change (∑ p ∈ Chen39SwitchedPrimeBands.band w a b, 1 / (p : ℝ)) < 7 / 2 / (501 / 100 : ℝ) at hMass
      have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 501 / 100)).mp hMass
      linarith only [h]

private theorem log_one_sub_ge_chord {g : ℝ} (h₀ : 0 ≤ g) (h₁ : g ≤ 1 / 2) :
    -2 * Real.log 2 * g ≤ Real.log (1 - g) := by
  have h : (1 - 2 * g) • Real.log 1 + (2 * g) • Real.log (1 / 2) ≤
      Real.log ((1 - 2 * g) • (1 : ℝ) + (2 * g) • (1 / 2 : ℝ)) :=
    strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show 0 ≤ 1 - 2 * g by linarith only [h₁])
      (show 0 ≤ 2 * g by positivity)
      (show (1 - 2 * g) + (2 * g) = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  rw [show (1 - 2 * g) * 1 + 2 * g * (1 / 2) = 1 - g by ring,
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at h
  calc
    _ = 2 * g * -Real.log 2 := by ring
    _ ≤ _ := h

/-- Finite Euler product bound from the chord on the whole interval `[0,1/2]`. -/
theorem euler_product_from_five_root_mass {P : Finset ℕ} {g : ℕ → ℝ} {M : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1 / 2) (hM : ∑ p ∈ P, g p ≤ M) :
    Real.exp (-2 * Real.log 2 * M) ≤ ∏ p ∈ P, (1 - g p) := by
  have hn : 0 ≤ 2 * Real.log 2 := by positivity
  calc
    _ ≤ Real.exp (-2 * Real.log 2 * ∑ p ∈ P, g p) := Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left hM hn])
    _ = ∏ p ∈ P, Real.exp (-2 * Real.log 2 * g p) := by rw [mul_sum, Real.exp_sum]
    _ ≤ _ := fareyProdLe (fun _ _ => Real.exp_nonneg _) fun p hp => by
      have hPos : 0 < 1 - g p := by linarith only [(hg p hp).2]
      exact (Real.exp_le_exp.mpr (log_one_sub_ge_chord (hg p hp).1 (hg p hp).2)).trans_eq
        (Real.exp_log hPos)

theorem eventually_five_root_head_product (j : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ g : ℕ → ℝ,
      (∀ p ∈ FareyBrun.blocks 210 w j, 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ 5 / ((p : ℝ) - 1)) →
      (1 / (128 : ℝ)) ≤ ∏ p ∈ FareyBrun.blocks 210 w j, (1 - g p) := by
  filter_upwards [eventually_five_root_head_mass j] with w hMass g hg
  have hM := hMass g (fun p hp => (hg p hp).2.2)
  have h := euler_product_from_five_root_mass
    (fun p hp => ⟨(hg p hp).1, (hg p hp).2.1⟩) hM
  rw [show -2 * Real.log 2 * (7 / 2) = -(7 * Real.log 2) by ring,
    Real.exp_neg, ← Nat.cast_ofNat (R := ℝ) (n := 7), Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  simpa only [one_div, show (2 : ℝ) ^ (7 : ℕ) = 128 by norm_num] using h

/-- The conservative geometric bound on the rank-eight head. -/
theorem rank_eight_geometric_cap :
    (2 : ℚ) ^ (7 : ℕ) * (7 / 2) ^ (19 : ℕ) / (19 : ℕ).factorial /
      (1 - (7 / 2) / 20) < 28 / 1000000 := by
  norm_num [Nat.factorial]

#print axioms rank_support_all_odd
#print axioms rank_support_one_odd
#print axioms eventually_five_root_head_mass
#print axioms euler_product_from_five_root_mass
#print axioms eventually_five_root_head_product
#print axioms rank_eight_geometric_cap

end
end Chen39FareyMertensAudit
