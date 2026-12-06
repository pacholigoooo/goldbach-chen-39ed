import Chen39FiveNormalized

/-! The eight-root local data and a two-sided Fourier-mask debit. -/
namespace Chen39FiveNormalizedRoots

open Finset ChenSquareSample.RoughModel Chen39FiveNormalized
open scoped Classical

private def rootList (s ell : ℕ) : List (ZMod ell) :=
  let ci : ZMod ell := (5 : ZMod ell)⁻¹
  [0, -2, 2*ci, (s : ZMod ell), (s : ZMod ell) + 2,
    (s : ZMod ell) - 2*ci, (s : ZMod ell) + 4*ci,
    (s : ZMod ell) + 6*ci]

noncomputable def rawRoots (s ell : ℕ) : Finset (ZMod ell) := (rootList s ell).toFinset

noncomputable def roots (s ell : ℕ) : Finset (ZMod ell) :=
  if 7 < ell then rawRoots s ell else ∅

theorem raw_roots_card (s ell : ℕ) : (rawRoots s ell).card ≤ 8 := by
  simpa only [rawRoots,rootList,List.length_cons,List.length_nil] using List.toFinset_card_le (rootList s ell)

private theorem prime_ge_eleven {ell : ℕ} (hp : ell.Prime) (h7 : 7 < ell) : 11 ≤ ell := by
  by_contra! h
  interval_cases ell
  · exact (by decide : ¬ Nat.Prime 8) hp
  · exact (by decide : ¬ Nat.Prime 9) hp
  · exact (by decide : ¬ Nat.Prime 10) hp

theorem roots_local (s ell : ℕ) (hPrime : ell.Prime) :
    (roots s ell).card ≤ 8 ∧ localMass (roots s) ell ≤ 4/5 := by
  by_cases h7 : 7 < ell
  · have hCard : (roots s ell).card ≤ 8 := by simpa only [roots, ite_eq_left h7] using raw_roots_card s ell
    have h11 := prime_ge_eleven hPrime h7
    have h11R : (11 : ℝ) ≤ ell := by exact_mod_cast h11
    have hCardR : ((roots s ell).card : ℝ) ≤ 8 := by exact_mod_cast hCard
    refine ⟨hCard,?_⟩
    rw [localMass, div_le_iff₀ (Nat.cast_pos.mpr hPrime.pos)]
    linarith only [h11R,hCardR]
  · norm_num [roots,localMass,h7]

set_option maxHeartbeats 2500000 in
/-- All eight roots refer to the same reflected integer. -/
theorem avoid_roots_iff {s ell : ℕ} (hp : ell.Prime) (h7 : 7 < ell) (x : ZMod ell) :
    let u := (s : ZMod ell) - x
    x ∉ roots s ell ↔ x ≠ 0 ∧ x+2 ≠ 0 ∧ 5*x-2 ≠ 0 ∧
      u ≠ 0 ∧ u+2 ≠ 0 ∧ 5*u-2 ≠ 0 ∧ 5*u+4 ≠ 0 ∧ 5*u+6 ≠ 0 := by
  let _ : Fact ell.Prime := ⟨hp⟩
  have hFive : (5 : ZMod ell) ≠ 0 := by
    intro h
    have hd : ell ∣ 5 := (ZMod.natCast_eq_zero_iff 5 ell).mp h
    exact (not_le_of_gt (by omega : 5 < ell)) (Nat.le_of_dvd (by decide) hd)
  let u := (s : ZMod ell) - x
  change x ∉ roots s ell ↔ x ≠ 0 ∧ x+2 ≠ 0 ∧ 5*x-2 ≠ 0 ∧
      u ≠ 0 ∧ u+2 ≠ 0 ∧ 5*u-2 ≠ 0 ∧ 5*u+4 ≠ 0 ∧ 5*u+6 ≠ 0
  have e₂ : x = -2 ↔ x+2 = 0 := by constructor <;> intro h <;> linear_combination h
  have e₃ : x = (2 : ZMod ell)/(5 : ZMod ell) ↔ 5*x-2 = 0 := by
    rw [eq_div_iff hFive, sub_eq_zero, mul_comm x 5]
  have e₄ : x = (s : ZMod ell) ↔ u = 0 := by
    unfold u
    constructor <;> intro h <;> linear_combination -h
  have e₅ : x = (s : ZMod ell)+2 ↔ u+2 = 0 := by
    unfold u
    constructor <;> intro h <;> linear_combination -h
  have e₆ : x = (s : ZMod ell)-(2 : ZMod ell)/(5 : ZMod ell) ↔ 5*u-2 = 0 := by
    have he : x = (s : ZMod ell)-(2 : ZMod ell)/(5 : ZMod ell) ↔ u = (2 : ZMod ell)/(5 : ZMod ell) := by
      unfold u
      constructor <;> intro h <;> linear_combination -h
    rw [he,eq_div_iff hFive,sub_eq_zero,mul_comm u 5]
  have e₇ : x = (s : ZMod ell)+(4 : ZMod ell)/(5 : ZMod ell) ↔ 5*u+4 = 0 := by
    have he : x = (s : ZMod ell)+(4 : ZMod ell)/(5 : ZMod ell) ↔ u = -(4 : ZMod ell)/(5 : ZMod ell) := by
      rw [neg_div]
      unfold u
      constructor <;> intro h <;> linear_combination -h
    rw [he,eq_div_iff hFive,mul_comm u 5]
    constructor <;> intro h <;> linear_combination h
  have e₈ : x = (s : ZMod ell)+(6 : ZMod ell)/(5 : ZMod ell) ↔ 5*u+6 = 0 := by
    have he : x = (s : ZMod ell)+(6 : ZMod ell)/(5 : ZMod ell) ↔ u = -(6 : ZMod ell)/(5 : ZMod ell) := by
      rw [neg_div]
      unfold u
      constructor <;> intro h <;> linear_combination -h
    rw [he,eq_div_iff hFive,mul_comm u 5]
    constructor <;> intro h <;> linear_combination h
  simp only [div_eq_mul_inv] at e₃ e₆ e₇ e₈
  simp only [roots, ite_eq_left h7,rawRoots,rootList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
    or_false,e₂,e₃,e₄,e₅,e₆,e₇,e₈]
  tauto

/-- The true left and right masks can be different. Both signed residuals
    have a separate upper-mask charge on the same physical pair. -/
theorem two_mask_pointwise
    {νL νR mL mR eL eR dL dR fL fR UL UR : ℝ}
    (hνR : 0 ≤ νR) (hmL : 0 ≤ mL) (hfL : 0 ≤ fL) (hfR : 0 ≤ fR)
    (heL : mL+eL-dL ≤ νL) (heR : mR+eR-dR ≤ νR) (hUL : fL ≤ UL) (hUR : fR ≤ UR) :
    (mL*fL)*(mR*fR) + (eL*UL)*(νR*fR)+(mL*fL)*(eR*UR) -
      (dL*fL)*(νR*fR)-(mL*fL)*(dR*fR) -
      (|eL| * (UL-fL))*(νR*fR)-(mL*fL)*(|eR| * (UR-fR))
      ≤ (νL*fL)*(νR*fR) := by
  have hNL := mul_nonneg hfL (mul_nonneg hνR hfR)
  have hNR := mul_nonneg (mul_nonneg hmL hfL) hfR
  have hL := mul_le_mul_of_nonneg_right heL hNL
  have hR := mul_le_mul_of_nonneg_right heR hNR
  have hU_L := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self eL) (sub_nonneg.mpr hUL)) (mul_nonneg hνR hfR)
  have hU_R := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self eR) (sub_nonneg.mpr hUR)) (mul_nonneg hmL hfL)
  linarith only [hL,hR,hU_L,hU_R]

#print axioms roots_local
#print axioms avoid_roots_iff
#print axioms two_mask_pointwise

end Chen39FiveNormalizedRoots
