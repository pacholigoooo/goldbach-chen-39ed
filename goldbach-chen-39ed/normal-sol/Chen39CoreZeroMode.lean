import Mathlib

/-! Exact residue-grid and truncated-residual identities for the 39ed shared core. -/

set_option autoImplicit false

namespace Chen39CoreZeroMode

open Finset
open scoped Classical

def gridCorrelation (I : Finset ℕ) (f g : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD d] then f i * g j else 0

def simultaneousGrid (I : Finset ℕ) (f g : ℕ → ℝ) (s t : ℕ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if i ≡ j [MOD s] ∧ i ≡ j [MOD t] then f i * g j else 0

theorem simultaneous_grid_eq_lcm (I : Finset ℕ) (f g : ℕ → ℝ) (s t : ℕ) :
    simultaneousGrid I f g s t = gridCorrelation I f g (Nat.lcm s t) := by
  simp only [simultaneousGrid, gridCorrelation, Nat.modEq_and_modEq_iff_modEq_lcm]

theorem wide_grid_recovers_zero (M H d : ℕ) (f g : ℕ → ℝ) (hWidth : H ≤ d) :
    gridCorrelation (Ico M (M + H)) f g d = ∑ i ∈ Ico M (M + H), f i * g i := by
  unfold gridCorrelation
  apply sum_congr rfl
  intro i hi
  have hEq (j : ℕ) (hj : j ∈ Ico M (M + H)) : i ≡ j [MOD d] ↔ j = i := by
    refine ⟨fun h => ?_, fun h => by simpa only [h] using (Nat.ModEq.refl i : i ≡ i [MOD d])⟩
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
    have hShift : i - M ≡ j - M [MOD d] := by
      apply Nat.ModEq.add_left_cancel' M
      rwa [Nat.add_sub_of_le hi₁, Nat.add_sub_of_le hj₁]
    have hSmall := hShift.eq_of_lt_of_lt (by omega) (by omega)
    omega
  calc
    _ = ∑ j ∈ Ico M (M + H), if j = i then f i * g j else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [if_congr (hEq j hj) rfl rfl]
    _ = _ := by simp [hi]

theorem crt_grid_recovers_zero (M H s t : ℕ) (f g : ℕ → ℝ) (hWidth : H ≤ Nat.lcm s t) :
    simultaneousGrid (Ico M (M + H)) f g s t = ∑ i ∈ Ico M (M + H), f i * g i := by
  rw [simultaneous_grid_eq_lcm, wide_grid_recovers_zero M H (Nat.lcm s t) f g hWidth]

/-- A normalized linear combination of the two congruence tests keeps the first common lag. -/
theorem normalized_two_grids_at_common_lag (M s t : ℕ) (a b : ℝ) (hMass : a + b = 1) :
    (if M ≡ M + Nat.lcm s t [MOD s] then a else 0) +
      (if M ≡ M + Nat.lcm s t [MOD t] then b else 0) = 1 := by
  have hs : M ≡ M + Nat.lcm s t [MOD s] := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact Nat.dvd_lcm_left s t
  have ht : M ≡ M + Nat.lcm s t [MOD t] := by
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact Nat.dvd_lcm_right s t
  simpa only [ite_eq_left hs, ite_eq_left ht] using hMass

theorem residual_budget_identity (I : Finset ℕ) (f g a b : ℕ → ℝ) :
    (∑ i ∈ I, f i * g i) + (∑ i ∈ I, a i * b i) =
      (∑ i ∈ I, f i * b i) + (∑ i ∈ I, a i * g i) +
        (∑ i ∈ I, (f i - a i) * (g i - b i)) := by
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- A predictor constant on both tested sets has a variance cost on one of them. -/
theorem variance_lower_of_flat_model {I P Q : Finset ℕ} {f a : ℕ → ℝ} {c M : ℝ}
    (hM : 0 ≤ M) (hPI : P ⊆ I) (hQI : Q ⊆ I)
    (hfP : ∀ i ∈ P, M ≤ f i) (hfQ : ∀ i ∈ Q, f i = 0)
    (haP : ∀ i ∈ P, a i = c) (haQ : ∀ i ∈ Q, a i = c) :
    (min P.card Q.card : ℝ) * (M / 2) ^ 2 ≤ ∑ i ∈ I, (f i - a i) ^ 2 := by
  by_cases hc : c < M / 2
  · calc
      _ ≤ (P.card : ℝ) * (M / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left P.card Q.card) (sq_nonneg _)
      _ = ∑ _i ∈ P, (M / 2) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ P, (f i - a i) ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [haP i hi]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hfP i hi, hc]) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hPI (fun _ _ _ => sq_nonneg _)
  · calc
      _ ≤ (Q.card : ℝ) * (M / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right P.card Q.card) (sq_nonneg _)
      _ = ∑ _i ∈ Q, (M / 2) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ Q, (f i - a i) ^ 2 := by
        apply sum_le_sum
        intro i hi
        rw [hfQ i hi, haQ i hi, zero_sub, neg_sq]
        exact pow_le_pow_left₀ (by positivity) (le_of_not_gt hc) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hQI (fun _ _ _ => sq_nonneg _)

#print axioms simultaneous_grid_eq_lcm
#print axioms crt_grid_recovers_zero
#print axioms normalized_two_grids_at_common_lag
#print axioms residual_budget_identity
#print axioms variance_lower_of_flat_model

end Chen39CoreZeroMode
