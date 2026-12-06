import Mathlib

/-! Pay the near diagonal after aggregating the right coefficients, in the
second moment over targets. The distant term is left signed. -/

namespace Chen39TargetDispersion

open Finset
open scoped Classical

noncomputable def response (Q : Finset ℕ) (A : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Q, A n q * f q

noncomputable def kernel (W : Finset ℕ) (A : ℕ → ℕ → ℝ) (q r : ℕ) : ℝ :=
  ∑ n ∈ W, A n q * A n r

def near (Y q r : ℕ) : Prop := r ≤ q + Y ∧ q ≤ r + Y

private theorem near_symm (Y q r : ℕ) : near Y q r ↔ near Y r q := and_comm

private theorem near_card (Q : Finset ℕ) (Y q : ℕ) : (Q.filter (near Y q)).card ≤ 2 * Y + 1 := by
  have hS : Q.filter (near Y q) ⊆ Icc (q - Y) (q + Y) := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hr).2
    exact mem_Icc.mpr ⟨by omega, h₁⟩
  exact (card_le_card hS).trans (by rw [Nat.card_Icc]; omega)

theorem energy_eq (W Q : Finset ℕ) (A : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ n ∈ W, (response Q A f n) ^ 2) =
      ∑ q ∈ Q, ∑ r ∈ Q, f q * f r * kernel W A q r := by
  unfold response kernel
  simp only [pow_two, sum_mul_sum]
  calc
    _ = ∑ n ∈ W, ∑ q ∈ Q, ∑ r ∈ Q, (f q * f r) * (A n q * A n r) := by
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_sum]

theorem energy_split (W Q : Finset ℕ) (A : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (Y : ℕ) :
    (∑ n ∈ W, (response Q A f n) ^ 2) =
      (∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), f q * f r * kernel W A q r) +
      ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬near Y q r), f q * f r * kernel W A q r := by
  rw [energy_eq, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  exact (sum_filter_add_sum_filter_not (s := Q) (p := near Y q)
    (f := fun r => f q * f r * kernel W A q r)).symm

private theorem kernel_abs_le {W Q : Finset ℕ} {A : ℕ → ℕ → ℝ}
    (h : ∀ n ∈ W, ∀ q ∈ Q, |A n q| ≤ 1) {q r : ℕ} (hq : q ∈ Q) (hr : r ∈ Q) :
    |kernel W A q r| ≤ (W.card : ℝ) := by
  calc
    _ ≤ ∑ n ∈ W, |A n q * A n r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ W, (1 : ℝ) := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (h n hn q hq) (h n hn r hr) (abs_nonneg _) zero_le_one
    _ = _ := by simp

theorem near_energy_abs_le {W Q : Finset ℕ} {A : ℕ → ℕ → ℝ}
    (h : ∀ n ∈ W, ∀ q ∈ Q, |A n q| ≤ 1) (f : ℕ → ℝ) (Y : ℕ) :
    |∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), f q * f r * kernel W A q r| ≤
      W.card * (2 * (Y : ℝ) + 1) * ∑ q ∈ Q, f q ^ 2 := by
  have hSym :
      (∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), f r ^ 2) =
        ∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), f q ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro r _
    simp only [near_symm Y r q]
  have hCount : (∑ q ∈ Q, ∑ _ ∈ Q.filter (near Y q), f q ^ 2) ≤
      (2 * (Y : ℝ) + 1) * ∑ q ∈ Q, f q ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card Q Y q) (sq_nonneg _)
  have hTwo : (∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), |f q * f r|) ≤
      (2 * (Y : ℝ) + 1) * ∑ q ∈ Q, f q ^ 2 := by
    calc
      _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), (f q ^ 2 + f r ^ 2) / 2 := by
        apply sum_le_sum
        intro q _
        apply sum_le_sum
        intro r _
        rw [abs_mul]
        nlinarith only [sq_nonneg (|f q| - |f r|), sq_abs (f q), sq_abs (f r)]
      _ = ∑ q ∈ Q, ∑ _ ∈ Q.filter (near Y q), f q ^ 2 := by
        simp only [← sum_div, sum_add_distrib]
        rw [hSym]
        ring
      _ ≤ _ := hCount
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), |f q * f r * kernel W A q r| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), (W.card : ℝ) * |f q * f r| := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      rw [abs_mul, mul_comm (W.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (kernel_abs_le h hq (mem_filter.mp hr).1) (abs_nonneg _)
    _ ≤ _ := by
      simp only [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left hTwo (Nat.cast_nonneg _)

/-- A one-sided exceptional-set bound from the signed distant correlation.
The diagonal and all shifts of size at most Y are already paid. -/
theorem low_set_le_near_add_far {W Q S : Finset ℕ} {A : ℕ → ℕ → ℝ}
    (hA : ∀ n ∈ W, ∀ q ∈ Q, |A n q| ≤ 1) (hS : S ⊆ W)
    (f : ℕ → ℝ) (Y : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hLow : ∀ n ∈ S, response Q A f n ≤ -t) :
    (S.card : ℝ) * t ^ 2 ≤
      W.card * (2 * (Y : ℝ) + 1) * (∑ q ∈ Q, f q ^ 2) +
      ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬near Y q r), f q * f r * kernel W A q r := by
  calc
    _ = ∑ _ ∈ S, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, (response Q A f n) ^ 2 := by
      apply sum_le_sum
      intro n hn
      have hf : t ≤ -response Q A f n := by linarith only [hLow n hn]
      simpa using pow_le_pow_left₀ ht hf 2
    _ ≤ ∑ n ∈ W, (response Q A f n) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [energy_split W Q A f Y]
      exact add_le_add ((le_abs_self _).trans (near_energy_abs_le hA f Y)) le_rfl

#print axioms energy_eq
#print axioms near_energy_abs_le
#print axioms low_set_le_near_add_far

end Chen39TargetDispersion
