import Chen39CofactorP4Hybrid

/-! A uniform Farey--Brun low-block error and its comparison with the
positive large-prime band density. -/

namespace Chen39CofactorP4Rank

open Finset Filter FareyBrun ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open Chen39CofactorP4Hybrid
open scoped Classical Topology

open private ChenSquareSample.RoughModel.euler_from_mass from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

noncomputable section

def lowRankError (K : ℕ) : ℝ := Real.exp 168 / (2 : ℝ) ^ (2 * K)

/-- All block tails are covered by the same geometric loss, uniformly
in the number of blocks and in the actual local densities. -/
theorem farey_rank_tail {m : ℕ} (K : ℕ) (P : Fin m → Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ j p, p ∈ P j → 0 ≤ g p ∧ g p ≤ 4 / 5)
    (hm : ∀ j, (∑ p ∈ P j, g p) ≤ 24) :
    (∑ j : Fin m, ((∑ p ∈ P j, g p) ^ (2 * FareyBrun.rank K j.val + 1) /
      ((2 * FareyBrun.rank K j.val + 1).factorial : ℝ)) /
      (∏ p ∈ P j, (1 - g p))) ≤ lowRankError K := by
  let d (j : ℕ) := 2 * FareyBrun.rank K j + 1
  let t (i : ℕ) := (48 : ℝ) ^ i / i.factorial
  have hRow (j : Fin m) : ((∑ p ∈ P j, g p) ^ (d j.val) /
      ((d j.val).factorial : ℝ)) / (∏ p ∈ P j, (1 - g p)) ≤
      (Real.exp 120 / 2 ^ (2 * K)) * t (d j.val) := by
    have hV : Real.exp (-120) ≤ ∏ p ∈ P j, (1 - g p) :=
      (Real.exp_le_exp.mpr (by linarith only [hm j])).trans
        (ChenSquareSample.RoughModel.euler_from_mass _ _ (hg j))
    have hS := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => (hg j p hp).1)) (hm j) (d j.val))
      (by positivity : (0 : ℝ) ≤ (d j.val).factorial)
    apply (div_le_div₀ (by positivity : (0 : ℝ) ≤ 24 ^ (d j.val) / ((d j.val).factorial : ℝ))
      hS (Real.exp_pos (-120)) hV).trans
    have hd : 2 * K ≤ d j.val := by dsimp [d, FareyBrun.rank]; omega
    have hPower : (2 : ℝ) ^ (2 * K) ≤ 2 ^ (d j.val) := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [t]
    rw [show (48 : ℝ) = 2 * 24 by norm_num, mul_pow, Real.exp_neg, div_inv_eq_mul]
    have hf : (0 : ℝ) < (d j.val).factorial := by positivity
    have hc : (0 : ℝ) < 2 ^ (2 * K) := by positivity
    field_simp [hf.ne', hc.ne']
    exact hPower
  have hSum : ∑ j : Fin m, t (d j.val) ≤ Real.exp 48 := by
    let f (i : ℕ) := t (2 * i + 3)
    have hTotal := factorial_odd_tail_sum_le_exp (K + m) 48 (by norm_num)
    change ∑ j : Fin (K + m), f j.val ≤ Real.exp 48 at hTotal
    rw [Fin.sum_univ_eq_sum_range f (K + m), sum_range_add] at hTotal
    have hNonneg : 0 ≤ ∑ i ∈ range K, f i :=
      sum_nonneg fun i _ => by dsimp only [f, t]; positivity
    have he (j : ℕ) : t (d j) = f (K + j) := by rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (K + j)) m]
    linarith only [hNonneg, hTotal]
  apply (sum_le_sum (s := univ) (fun j _ => hRow j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ Real.exp 120 / 2 ^ (2 * K))).trans_eq
  unfold lowRankError
  rw [show (168 : ℝ) = 120 + 48 by norm_num, Real.exp_add]
  ring

/-- At fixed large rank the relative Farey--Brun loss is smaller than
any specified multiple of the low-cutoff exponent. -/
theorem eventually_rank_gap_le_lowExponent {c : ℝ} (hc : 0 < c) :
    ∀ᶠ K : ℕ in atTop,
      let e := lowRankError K
      e ≤ 1 ∧ Real.exp e - 1 + e * Real.exp e ≤ c * lowExponent K := by
  let d := 2 * Real.log 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have heExp (K : ℕ) : lowRankError K = Real.exp 168 * Real.exp (-d * (K : ℝ)) := by
    unfold lowRankError d
    rw [show (2 : ℝ) ^ (2 * K) = Real.exp (((2 * K : ℕ) : ℝ) * Real.log 2) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    push_cast
    ring
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.exp 168)
  rw [mul_zero] at hLim
  have hT : Tendsto (fun K : ℕ => (K : ℝ) * lowRankError K) atTop (𝓝 0) :=
    hLim.congr fun K => by simp only [Function.comp_apply, Real.rpow_one, heExp]; ring
  let C := 6 * Real.exp 1 * (400 * 8)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSmall := hT.eventually (gt_mem_nhds (lt_min one_pos (div_pos hc hC)))
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with K hSmall hK e
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have he₀ : 0 ≤ e := by dsimp only [e, lowRankError]; positivity
  change (K : ℝ) * e < min 1 (c / C) at hSmall
  have heOne : e ≤ 1 := calc
    _ = (1 : ℝ) * e := (one_mul e).symm
    _ ≤ (K : ℝ) * e := mul_le_mul_of_nonneg_right hk he₀
    _ ≤ _ := hSmall.le.trans (min_le_left ..)
  refine ⟨heOne, ?_⟩
  have hExp : Real.exp e - 1 ≤ e * Real.exp e := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith only [h]
  have hGap : Real.exp e - 1 + e * Real.exp e ≤ 2 * e * Real.exp 1 := calc
    _ ≤ 2 * e * Real.exp e := by linarith only [hExp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr heOne) (by positivity)
  unfold lowExponent
  rw [mul_one_div]
  apply (le_div_iff₀ (by positivity : 0 < 400 * (8 * ((K : ℝ) + 2)))).mpr
  calc
    _ ≤ (2 * e * Real.exp 1) * (400 * (8 * ((K : ℝ) + 2))) :=
      mul_le_mul_of_nonneg_right hGap (by positivity)
    _ ≤ (2 * e * Real.exp 1) * (400 * (8 * (3 * (K : ℝ)))) := by
      gcongr
      linarith only [hk]
    _ = C * ((K : ℝ) * e) := by unfold C; ring
    _ ≤ c := by
      rw [mul_comm C]
      exact (le_div_iff₀ hC).mp (hSmall.le.trans (min_le_right ..))

#print axioms farey_rank_tail
#print axioms eventually_rank_gap_le_lowExponent

end

end Chen39CofactorP4Rank
