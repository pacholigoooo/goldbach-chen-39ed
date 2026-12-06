import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# A summed Fourier bound for all Chen sieve rows

The arithmetic progression masks are accounted for together. Their squared
Fourier magnitudes sum to the mean squared magnitude at rational translates.
-/

namespace ChenJointResidueEnergy

open Finset ChenSquareSample ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open ChenSquareSample.IntervalFourier
open scoped Classical ComplexConjugate

open private ChenSquareSample.SieveFourier.char_orthog from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem char_conj (d : ℕ) [NeZero d] (t : ZMod d) :
    conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have hmul : ZMod.stdAddChar t * ZMod.stdAddChar (-t) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hmul' : ZMod.stdAddChar t * conj (ZMod.stdAddChar t) = 1 := by
    rw [Complex.mul_conj', ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hz : ZMod.stdAddChar t ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hz (hmul'.trans hmul.symm)

/-- The unnormalized DFT on ZMod has squared L2 norm factor d. -/
theorem dft_sq_norm_sum (d : ℕ) [NeZero d] (f : ZMod d → ℂ) :
    (∑ r : ZMod d, ‖ZMod.dft f r‖ ^ 2) = (d : ℝ) * ∑ j : ZMod d, ‖f j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj']
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, sum_mul, mul_sum]
  calc
    _ = ∑ r : ZMod d, ∑ i : ZMod d, ∑ j : ZMod d,
          (f j * conj (f i)) * ZMod.stdAddChar ((i - j) * r) := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [char_conj, neg_neg, sub_mul, sub_eq_neg_add, AddChar.map_add_eq_mul, ← mul_comm r i]
      ring
    _ = ∑ i : ZMod d, ∑ j : ZMod d,
          (f j * conj (f i)) * ∑ r : ZMod d, ZMod.stdAddChar ((i - j) * r) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [← mul_sum]
    _ = _ := by
      simp_rw [ChenSquareSample.SieveFourier.char_orthog, sub_eq_zero, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, ite_true]
      apply sum_congr rfl
      intro i _
      ring

noncomputable def residueMask {d : ℕ} (f : ℕ → ℝ) (r : ZMod d) (n : ℕ) : ℝ :=
  if (n : ZMod d) = r then f n else 0

theorem sum_sq_masked_fourier_le (S : Finset ℕ) (f : ℕ → ℝ) (d : ℕ)
    [NeZero d] {M : ℝ} (hf : FourierBound S f M) (x : ℝ) :
    (∑ r : ZMod d, ‖primeSum S (residueMask f r) x‖ ^ 2) ≤ M ^ 2 := by
  let F (j : ZMod d) := primeSum S f (x - (j.val : ℝ) / d)
  have hDFT (r : ZMod d) : (d : ℂ) * primeSum S (residueMask f r) x = ZMod.dft F r := by
    unfold residueMask
    rw [ChenSquareSample.SieveFourier.progression_transform S f d r x, ZMod.dft_apply]
    exact sum_congr rfl fun j _ => by
      change ZMod.stdAddChar (-r * j) * F j = ZMod.stdAddChar (-(j * r)) * F j
      rw [neg_mul, mul_comm j r]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  calc
    _ = ∑ r : ZMod d, ‖(d : ℂ) * primeSum S (residueMask f r) x‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_natCast, mul_pow, mul_sum]
    _ = (d : ℝ) * ∑ j : ZMod d, ‖F j‖ ^ 2 := by simp_rw [hDFT]; exact dft_sq_norm_sum d F
    _ ≤ (d : ℝ) * ∑ _j : ZMod d, M ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hd.le
      exact pow_le_pow_left₀ (norm_nonneg _) (hf _) 2
    _ = _ := by simp [ZMod.card, nsmul_eq_mul]; ring

theorem sum_sq_mask (S : Finset ℕ) (f : ℕ → ℝ) (d : ℕ) [NeZero d] :
    (∑ r : ZMod d, ∑ n ∈ S, (residueMask f r n) ^ 2) = ∑ n ∈ S, (f n) ^ 2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  simp [residueMask, apply_ite (· ^ (2 : ℕ))]

#print axioms dft_sq_norm_sum
#print axioms sum_sq_masked_fourier_le
#print axioms sum_sq_mask

end ChenJointResidueEnergy
