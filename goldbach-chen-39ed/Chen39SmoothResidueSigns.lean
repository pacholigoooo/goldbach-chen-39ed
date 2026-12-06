import Mathlib

namespace Chen39SmoothResidueSigns

/-- Removing a positive shift from each reciprocal reverses the sign of the
two-endpoint difference after the first inclusion–exclusion step. -/
theorem one_forced_factor {a lo hi : ℝ} (ha : 0 < a) (hl : a < lo) (hh : lo < hi) :
    0 < (1 / hi - 1 / lo) - (1 / (hi - a) - 1 / (lo - a)) := by
  have hLo : 0 < lo := ha.trans hl
  have hHi : 0 < hi := hLo.trans hh
  have hL : 0 < lo - a := sub_pos.mpr hl
  have hH : 0 < hi - a := sub_pos.mpr (hl.trans hh)
  have hden : lo * (lo-a) < hi * (hi-a) :=
    (mul_lt_mul_of_pos_right hh hL).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hh a) hHi)
  have hratio : a / (hi*(hi-a)) < a / (lo*(lo-a)) :=
    div_lt_div_of_pos_left ha (mul_pos hLo hL) hden
  have heq : (1 / hi - 1 / lo) - (1 / (hi-a) - 1 / (lo-a)) =
      a / (lo*(lo-a)) - a / (hi*(hi-a)) := by
    field_simp [hLo.ne', hHi.ne', hL.ne', hH.ne']
    ring
  rw [heq]
  exact sub_pos.mpr hratio

/-- Exactly two distinct residues are omitted in the local multiplier. -/
theorem surviving_residues {q : ℕ} (a b : Fin q) (hab : a ≠ b) :
    (Finset.univ \ {a,b}).card = q - 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [hab]

theorem shell_coefficients :
    1 / (0.45 : ℚ) - 1 / 0.4 = -5 / 18 ∧
    1 / (0.4 : ℚ)^2 - 1 / 0.45^2 = 425 / 324 := by norm_num

/-- The alternating divisor sum, after Laplace transformation, has a bound
independent of the number of forced factors. A distinguished small factor
supplies its own logarithmic saving. -/
theorem exponential_factors {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) {a : ℝ} (ha : 0 ≤ a) :
    (∏ i ∈ s, (Real.exp (x i) - 1)) ≤ Real.exp (∑ i ∈ s, x i) ∧
    (Real.exp a - 1) * (∏ i ∈ s, (Real.exp (x i) - 1)) ≤
      a * Real.exp (a + ∑ i ∈ s, x i) := by
  have hnon : ∀ i ∈ s, 0 ≤ Real.exp (x i) - 1 :=
    fun i hi => sub_nonneg.mpr (Real.one_le_exp (hx i hi))
  have hprod : (∏ i ∈ s, (Real.exp (x i) - 1)) ≤ Real.exp (∑ i ∈ s, x i) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ hnon (fun i _ => by linarith)
  have hsmall : Real.exp a - 1 ≤ a * Real.exp a := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  refine ⟨hprod, ?_⟩
  calc
    _ ≤ (a * Real.exp a) * Real.exp (∑ i ∈ s, x i) :=
      mul_le_mul hsmall hprod (Finset.prod_nonneg hnon) (mul_nonneg ha (Real.exp_pos _).le)
    _ = _ := by rw [Real.exp_add, mul_assoc]

#print axioms one_forced_factor
#print axioms surviving_residues
#print axioms shell_coefficients
#print axioms exponential_factors

end Chen39SmoothResidueSigns
