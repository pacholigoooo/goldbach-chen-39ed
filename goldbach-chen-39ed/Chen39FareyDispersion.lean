import Conjectures.Goldbach.RoughFifthMass

namespace Chen39FareyDispersion

open Finset OAI.LargePrimeGaps
open scoped Classical
noncomputable section

def sieveBound (N D : ℕ) : ℝ := (N:ℝ)+(D:ℝ)^2*(harmonic (D^2):ℝ)

private theorem sieveBound_nonneg (N D : ℕ) : 0 ≤ sieveBound N D := by
  have hH : (0:ℝ)≤(harmonic (D^2):ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  unfold sieveBound
  positivity

def reduced (F : Finset ℚ) (D : ℕ) : Prop :=
  ∀ r ∈ F, 0≤r ∧ r<1 ∧ r.den≤D

theorem dual {D : ℕ} (hD : 0<D) {F : Finset ℚ} (hF : reduced F D)
    (N : ℕ) (v : ℚ → ℂ) :
    (∑ n : Fin N, ‖∑ r ∈ F, v r*bvExp (-((n:ℕ):ℝ)*(r:ℝ))‖^2) ≤
      sieveBound N D * ∑ r ∈ F, ‖v r‖^2 := by
  let V := fun r : ℚ => bvExponentialVector N (r:ℝ)
  have hsep (r : ℚ) (hr : r∈F) (t : ℚ) (ht : t∈F) (hrt : r≠t) (m : ℤ) :
      1/((D^2:ℕ):ℝ) ≤ |-(r:ℝ) - -(t:ℝ) - m| := by
    rw [show -(r:ℝ) - -(t:ℝ) - (m:ℝ) = (t:ℝ)-(r:ℝ)-m by ring]
    exact rational_frequency_separation ⟨(hF t ht).1,(hF t ht).2.1⟩
      ⟨(hF r hr).1,(hF r hr).2.1⟩ hrt.symm (hF t ht).2.2 (hF r hr).2.2 m
  have rows (r : ℚ) (hr : r∈F) : (∑ t ∈ F, ‖inner ℂ (V r) (V t)‖) ≤ sieveBound N D := by
    have h := exponential_kernel_row_bound F (fun t : ℚ => -(t:ℝ)) (pow_pos hD 2) hsep N hr
    simp only [V,inner_bvExponentialVector,sieveBound]
    simpa only [sub_neg_eq_add,neg_add_eq_sub,Nat.cast_pow] using h
  have h := norm_sum_smul_sq_le_gram F V v
  have H := h.trans (sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (rows r hr) (sq_nonneg _)))
  rw [← sum_mul,mul_comm _ (sieveBound N D),EuclideanSpace.norm_sq_eq] at H
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,V,bvExponentialVector,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,WithLp.ofLp_toLp] using H

def transform {M : ℕ} (B : Fin M → ℂ) (r : ℚ) : ℂ :=
  ∑ q : Fin M, B q*bvExp (((q:ℕ):ℝ)*(r:ℝ))

def contribution {M : ℕ} (F : Finset ℚ) (c : ℚ → ℂ) (B : Fin M → ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ F, (c r*transform B r)*bvExp (-(n:ℝ)*(r:ℝ))

/-- Finite dispersion on the actual right coefficients. The two sieve
bounds act on the target and right lengths separately. -/
theorem mean_square {D N M : ℕ} (hD : 0<D) {F : Finset ℚ} (hF : reduced F D)
    (c : ℚ → ℂ) (B : Fin M → ℂ) {L : ℝ} (hc : ∀ r ∈ F, ‖c r‖≤L) :
    (∑ n : Fin N, ‖contribution F c B n‖^2) ≤
      (sieveBound N D*sieveBound M D*L^2)*(∑ q : Fin M, ‖B q‖^2) := by
  have h₁ := dual hD hF N (fun r => c r*transform B r)
  have h₂ := rational_additive_large_sieve F hD hF M B
  change (∑ r ∈ F, ‖transform B r‖^2) ≤ sieveBound M D*_ at h₂
  have hpoint (r : ℚ) (hr : r∈F) :
      ‖c r*transform B r‖^2 ≤ L^2*‖transform B r‖^2 := by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc r hr) 2) (sq_nonneg _)
  have hs := sum_le_sum hpoint
  rw [← mul_sum] at hs
  calc _ ≤ _ := h₁
    _ ≤ sieveBound N D*(L^2*(∑ r ∈ F, ‖transform B r‖^2)) :=
      mul_le_mul_of_nonneg_left hs (sieveBound_nonneg N D)
    _ ≤ sieveBound N D*(L^2*(sieveBound M D*(∑ q : Fin M, ‖B q‖^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)) (sieveBound_nonneg N D)
    _ = _ := by ring

#print axioms dual
#print axioms mean_square

end
end Chen39FareyDispersion
