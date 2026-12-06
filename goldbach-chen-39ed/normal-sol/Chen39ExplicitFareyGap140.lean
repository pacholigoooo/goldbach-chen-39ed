import Chen39ReverseFareyBrun
import Chen39SwitchedPrimeBands

/-! An explicit rank for the small-prime comparison in the fixed-five branch. -/

namespace Chen39ExplicitFareyGap140

open Filter Finset GoldbachRoughFifth
open Chen39LinearSieveAudit Chen39CofactorP4Hybrid Chen39CofactorP4Rank Chen39ReverseFareyBrun
open scoped Topology

private theorem exp_neg_prime_tail_le {p : ℝ} (hp : 2 < p) :
    Real.exp (-(1 / (p - 2))) ≤ 1 - 1 / (p - 1) := by
  let c := 1 - 1 / (p - 1)
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < p - 2 := by linarith
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hp₁).mpr (by linarith))
  have hFraction : c = (p - 2) / (p - 1) := by
    dsimp [c]
    field_simp [hp₁.ne']
    ring
  have hC : c⁻¹ - 1 = 1 / (p - 2) := by
    rw [hFraction, inv_div]
    field_simp [hp₂.ne']
    ring
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hc)
  rw [Real.log_inv, hC] at h
  exact (Real.exp_le_exp.mpr (by linarith only [h])).trans_eq (Real.exp_log hc)

theorem bandDensity_ge_exp_tail {w Z : ℕ} (hw : 4 ≤ w) :
    Real.exp (-(1 + 4 / (w : ℝ)) * (∑ p ∈ bandPrimes w Z, 1 / (p : ℝ))) ≤ bandDensity w Z := by
  rw [bandDensity, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    exact (Real.exp_pos _).le
  · intro p hp
    obtain ⟨hpP, hpw, _⟩ := mem_bandPrimes.mp hp
    have hw₄ : (4 : ℝ) ≤ w := by exact_mod_cast hw
    have hpw' : (w : ℝ) < p := by exact_mod_cast (le_max_right 2 w).trans_lt hpw
    have hw₀ : 0 < (w : ℝ) := by linarith
    have hp₀ : 0 < (p : ℝ) := hw₀.trans hpw'
    have hp₂ : 0 < (p : ℝ) - 2 := by linarith
    have h₂ : (2 : ℝ) / ((p : ℝ) - 2) ≤ 4 / (w : ℝ) := by
      exact (div_le_div_iff₀ hp₂ hw₀).mpr (by linarith)
    have hRec : 1 / ((p : ℝ) - 2) ≤ (1 + 4 / (w : ℝ)) * (1 / (p : ℝ)) := by
      rw [mul_one_div]
      apply (le_div_iff₀ hp₀).mpr
      calc
        _ = 1 + 2 / ((p : ℝ) - 2) := by field_simp [hp₂.ne']; ring
        _ ≤ _ := add_le_add le_rfl h₂
    rw [progressionDensity_prime hpP]
    refine (Real.exp_le_exp.mpr ?_).trans (exp_neg_prime_tail_le (by linarith))
    rw [neg_mul]
    exact neg_le_neg hRec

/-- A factor of two pays the small discrepancy between the reciprocal
prime limit and the literal Euler product with density `1/(p-1)`. -/
theorem eventually_bandDensity_ge_half {β a : ℝ} (hβ : 0 < β) (hba : β ≤ a) :
    ∀ᶠ X : ℕ in atTop,
      β / (2 * a) ≤ bandDensity ⌊(X : ℝ) ^ β⌋₊ ⌈(X : ℝ) ^ a⌉₊ := by
  have ha : 0 < a := hβ.trans_le hba
  let w (X : ℕ) : ℕ := ⌊(X : ℝ) ^ β⌋₊
  have hW : Tendsto w atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hInv : Tendsto (fun X : ℕ => 1 / (w X : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    change Tendsto ((fun x : ℝ => x⁻¹) ∘ ((fun n : ℕ => (n : ℝ)) ∘ w)) atTop (𝓝 0)
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hW)
  have hScale : Tendsto (fun X : ℕ => 1 + 4 / (w X : ℝ)) atTop (𝓝 1) := by
    simpa only [mul_one_div, mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hInv.const_mul 4)
  let P (X : ℕ) := Chen39SwitchedPrimeBands.band X β a
  let model (X : ℕ) := Real.exp (-(1 + 4 / (w X : ℝ)) * ∑ p ∈ P X, 1 / (p : ℝ))
  have hModel : Tendsto model atTop (𝓝 (β / a)) := by
    have h := ((hScale.mul (Chen39SwitchedPrimeBands.reciprocal_limit hβ hba)).neg).rexp
    simpa only [model, neg_mul, one_mul, Real.exp_neg, Real.exp_log (div_pos ha hβ), inv_div] using h
  have hHalf : β / (2 * a) < β / a :=
    div_lt_div_of_pos_left hβ ha (by linarith)
  filter_upwards [hModel.eventually (lt_mem_nhds hHalf), hW.eventually_ge_atTop 4] with X hTail hW₀
  let Z := ⌈(X : ℝ) ^ a⌉₊
  have hSub : bandPrimes (w X) Z ⊆ P X := by
    intro p hp
    obtain ⟨hpP, hpLo, hpHi⟩ := mem_bandPrimes.mp hp
    have hLower : (X : ℝ) ^ β < p := lt_of_not_ge (fun h =>
      ((le_max_right 2 (w X)).trans_lt hpLo).not_ge (Nat.le_floor h))
    exact Chen39SwitchedPrimeBands.mem_band.mpr ⟨hpP, hLower, (Nat.lt_ceil.mp hpHi).le⟩
  have hSum : (∑ p ∈ bandPrimes (w X) Z, 1 / (p : ℝ)) ≤ ∑ p ∈ P X, 1 / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
  have hExp : model X ≤ Real.exp (-(1 + 4 / (w X : ℝ)) * (∑ p ∈ bandPrimes (w X) Z, 1 / (p : ℝ))) := by
    unfold model
    rw [neg_mul, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hSum (by positivity)))
  exact hTail.le.trans (hExp.trans (bandDensity_ge_exp_tail hW₀))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem rank_error_140_lt : lowRankError 140 < 1 / 200000000000 := by
  have hExp₁ : Real.exp 1 ≤ 87 / 32 := by linarith only [Real.exp_one_lt_d9]
  have hExp₁₆₈ : Real.exp 168 ≤ (87 / 32 : ℝ) ^ (168 : ℕ) := by
    calc
      _ = (Real.exp 1) ^ (168 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExp₁ _
  have hSmall : (87 / 32 : ℝ) ^ (21 : ℕ) / (2 : ℝ) ^ (35 : ℕ) ≤ 193 / 5000 := by norm_num
  calc
    _ ≤ (87 / 32 : ℝ) ^ (168 : ℕ) / (2 : ℝ) ^ (280 : ℕ) :=
      div_le_div_of_nonneg_right hExp₁₆₈ (by positivity)
    _ = ((87 / 32 : ℝ) ^ (21 : ℕ) / (2 : ℝ) ^ (35 : ℕ)) ^ (8 : ℕ) := by
      rw [div_pow ((87 / 32 : ℝ) ^ (21 : ℕ)) ((2 : ℝ) ^ (35 : ℕ)) (8 : ℕ), ← pow_mul, ← pow_mul]
    _ ≤ (193 / 5000 : ℝ) ^ (8 : ℕ) := pow_le_pow_left₀ (by positivity) hSmall _
    _ < _ := by norm_num

set_option maxRecDepth 4096 in
theorem rank_140_gap_half_density :
    let e := lowRankError 140
    Real.exp e - 1 + e * Real.exp e ≤
      (1 / 100000 : ℝ) * ((lowExponent 140 / 5) / (2 * (91 / 1000))) := by
  intro e
  have he : e < 1 / 200000000000 := rank_error_140_lt
  have hExp₁ : Real.exp 1 ≤ 87 / 32 := by linarith only [Real.exp_one_lt_d9]
  have he₀ : 0 ≤ e := by dsimp [e, lowRankError]; positivity
  have hExpHalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ (2 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith only [hsq, hExp₁, Real.exp_pos (1 / 2 : ℝ)]
  have hExp : Real.exp e ≤ 2 := (Real.exp_le_exp.mpr (by linarith only [he])).trans hExpHalf
  have hTangent := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_pos e).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos e).ne'] at hTangent
  have hProd := mul_le_mul_of_nonneg_left hExp he₀
  calc
    Real.exp e - 1 + e * Real.exp e ≤ 4 * e := by nlinarith only [hTangent, hProd]
    _ ≤ 4 / 200000000000 := by linarith only [he]
    _ ≤ _ := by norm_num [lowExponent]

theorem eventually_rank_140_relative_gap :
    ∀ᶠ X : ℕ in atTop,
      let w := sharedCut 140 X
      let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
      let e := lowRankError 140
      Real.exp e - 1 + e * Real.exp e ≤ (1 / 100000 : ℝ) * bandDensity w Z := by
  have hβ : 0 < lowExponent 140 / 5 := div_pos (lowExponent_pos 140) (by norm_num)
  have hba : lowExponent 140 / 5 ≤ (91 / 1000 : ℝ) := by norm_num [lowExponent]
  filter_upwards [eventually_bandDensity_ge_half hβ hba] with X hX
  exact rank_140_gap_half_density.trans (mul_le_mul_of_nonneg_left hX (by norm_num))

#print axioms bandDensity_ge_exp_tail
#print axioms eventually_bandDensity_ge_half
#print axioms rank_error_140_lt
#print axioms rank_140_gap_half_density
#print axioms eventually_rank_140_relative_gap

end Chen39ExplicitFareyGap140
