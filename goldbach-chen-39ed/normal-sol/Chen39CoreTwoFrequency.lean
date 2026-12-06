import Conjectures.Cuts.Task83b0918ec06adfbe3b67046d
import Mathlib.Analysis.Fourier.ZMod

/-! The two-frequency normalization of a fixed residue row in the shared core. -/

set_option autoImplicit false

namespace Chen39CoreTwoFrequency

open Finset
open ProgressionCharacterAbel (phase phase_add)
open scoped Classical ComplexConjugate

noncomputable section

variable {m : ℕ} [NeZero m]

def residueSum (I : Finset ℕ) (f : ℕ → ℂ) (r : ZMod m) : ℂ :=
  ∑ u ∈ I.filter (fun u : ℕ => (u : ZMod m) = r), f u

def twistedSum (I : Finset ℕ) (f : ℕ → ℂ) (j : ZMod m) : ℂ :=
  ∑ u ∈ I, f u * ZMod.stdAddChar (j * (u : ZMod m))

private theorem sum_char (x : ZMod m) :
    ∑ j : ZMod m, ZMod.stdAddChar (j * x) = if x = 0 then (m : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar m)

theorem residue_sum_projection (I : Finset ℕ) (f : ℕ → ℂ) (r : ZMod m) :
    (m : ℂ) * residueSum I f r =
      ∑ j : ZMod m, ZMod.stdAddChar (-(j * r)) * twistedSum I f j := by
  symm
  simp only [twistedSum, mul_sum]
  rw [sum_comm]
  simp only [residueSum, sum_filter, mul_sum, mul_ite, mul_zero]
  apply sum_congr rfl
  intro u _
  calc
    _ = (∑ j : ZMod m, ZMod.stdAddChar (j * ((u : ZMod m) - r))) * f u := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [show j * ((u : ZMod m) - r) = -(j * r) + j * (u : ZMod m) by ring,
        AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [sum_char]
      simp only [sub_eq_zero]
      split_ifs <;> simp

theorem fixed_residue_two_frequency (I : Finset ℕ) (f g : ℕ → ℂ) (r : ZMod m) :
    (m : ℂ)^2 * (residueSum I f r * conj (residueSum I g r)) =
      ∑ j : ZMod m, ∑ l : ZMod m,
        ZMod.stdAddChar ((l - j) * r) * (twistedSum I f j * conj (twistedSum I g l)) := by
  calc
    _ = ((m : ℂ) * residueSum I f r) * conj ((m : ℂ) * residueSum I g r) := by
      rw [map_mul, map_natCast]
      ring
    _ = _ := by
      rw [residue_sum_projection, residue_sum_projection, map_sum, sum_mul_sum]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro l _
      rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg,
        show (l - j) * r = -(j * r) + l * r by ring, AddChar.map_add_eq_mul]
      ring

private theorem sum_mixed_kernel (F G : ZMod m → ℂ) :
    (∑ r : ZMod m, ∑ j : ZMod m, ∑ l : ZMod m,
      ZMod.stdAddChar ((l - j) * r) * (F j * conj (G l))) =
        (m : ℂ) * ∑ j : ZMod m, F j * conj (G j) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  have hSum (l : ZMod m) :
      ∑ r : ZMod m, ZMod.stdAddChar ((l - j) * r) * (F j * conj (G l)) =
        if l = j then (m : ℂ) * (F j * conj (G j)) else 0 := by
    rw [← sum_mul]
    simp_rw [mul_comm (l - j)]
    rw [sum_char]
    simp only [sub_eq_zero]
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [hSum]
  simp

/-- Off-diagonal terms cancel when every residue is given exactly the same weight. -/
theorem all_residue_diagonal (I : Finset ℕ) (f g : ℕ → ℂ) :
    (m : ℂ) * (∑ r : ZMod m, residueSum I f r * conj (residueSum I g r)) =
      ∑ j : ZMod m, twistedSum I f j * conj (twistedSum I g j) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ hm
  rw [← mul_assoc, ← pow_two, mul_sum]
  simp_rw [fixed_residue_two_frequency]
  exact sum_mixed_kernel (twistedSum I f) (twistedSum I g)

private theorem nat_character_phase (j : ZMod m) (u : ℕ) :
    ZMod.stdAddChar (j * (u : ZMod m)) = phase (((j.val : ℝ) * u) / m) := by
  have h := ProgressionPrimeSum.eNat_eq_phase m (j.val * u)
  unfold ProgressionRationalPhase.eNat at h
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using h

theorem twisted_real_frequency (I : Finset ℕ) (f : ℕ → ℂ) (j : ZMod m) (t : ℝ) :
    twistedSum I (fun u => f u * phase (((u : ℝ) * t) / m)) j =
      ∑ u ∈ I, f u * phase ((u : ℝ) * ((t + j.val) / m)) := by
  unfold twistedSum
  apply sum_congr rfl
  intro u _
  rw [nat_character_phase, mul_assoc, ← phase_add]
  congr 2
  ring

def commonIndexSum (I : Finset ℕ) (f : ℕ → ℂ) (r : ZMod m) (t : ℝ) : ℂ :=
  ∑ u ∈ I.filter (fun u : ℕ => (u : ZMod m) = r), f u * phase (((u / m : ℕ) : ℝ) * t)

theorem physical_row_phase (I : Finset ℕ) (f : ℕ → ℂ) (r : ZMod m) (t : ℝ) :
    residueSum I (fun u => f u * phase (((u : ℝ) * t) / m)) r =
      phase (((r.val : ℝ) * t) / m) * commonIndexSum I f r t := by
  unfold residueSum commonIndexSum
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  have hMod : u % m = r.val := by
    rw [← ZMod.val_natCast, (mem_filter.mp hu).2]
  have hN : r.val + m * (u / m) = u := by
    rw [← hMod]
    exact Nat.mod_add_div u m
  have hReal : (r.val : ℝ) + (m : ℝ) * ((u / m : ℕ) : ℝ) = u := by exact_mod_cast hN
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hPhase : ((u : ℝ) * t) / m = ((r.val : ℝ) * t) / m + ((u / m : ℕ) : ℝ) * t := by
    rw [← hReal]
    field_simp
  change f u * phase (((u : ℝ) * t) / m) = _
  rw [hPhase, phase_add]
  ring

def physicalSum (I : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ u ∈ I, f u * phase ((u : ℝ) * t)

/-- The two endpoint sums use the same row phase, which cancels against its conjugate. -/
theorem common_index_two_frequency (I : Finset ℕ) (f g : ℕ → ℂ) (r : ZMod m) (t : ℝ) :
    (m : ℂ)^2 * (commonIndexSum I f r t * conj (commonIndexSum I g r t)) =
      ∑ j : ZMod m, ∑ l : ZMod m,
        ZMod.stdAddChar ((l - j) * r) *
          (physicalSum I f ((t + j.val) / m) * conj (physicalSum I g ((t + l.val) / m))) := by
  have hUnit : phase (((r.val : ℝ) * t) / m) * conj (phase (((r.val : ℝ) * t) / m)) = 1 := by
    rw [Complex.mul_conj', ProgressionPrimeSum.phase_norm]
    simp
  calc
    _ = (m : ℂ)^2 *
        (residueSum I (fun u => f u * phase (((u : ℝ) * t) / m)) r *
          conj (residueSum I (fun u => g u * phase (((u : ℝ) * t) / m)) r)) := by
      rw [physical_row_phase, physical_row_phase, map_mul]
      rw [show ∀ a b c d : ℂ, (a * b) * (c * d) = (a * c) * (b * d) by
            intro a b c d
            ring,
        hUnit, one_mul]
    _ = _ := by
      rw [fixed_residue_two_frequency]
      simp only [twisted_real_frequency, physicalSum]

/-- Restricting or weighting the residues replaces the diagonal projector by this Fourier sum. -/
theorem weighted_residue_two_frequency (I : Finset ℕ) (f g : ℕ → ℂ) (w : ZMod m → ℂ) :
    (m : ℂ)^2 * (∑ r : ZMod m, w r * (residueSum I f r * conj (residueSum I g r))) =
      ∑ j : ZMod m, ∑ l : ZMod m,
        (∑ r : ZMod m, w r * ZMod.stdAddChar ((l - j) * r)) *
          (twistedSum I f j * conj (twistedSum I g l)) := by
  calc
    _ = ∑ r : ZMod m, w r * ((m : ℂ)^2 * (residueSum I f r * conj (residueSum I g r))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp only [fixed_residue_two_frequency, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      rw [mul_assoc]

#print axioms fixed_residue_two_frequency
#print axioms all_residue_diagonal
#print axioms twisted_real_frequency
#print axioms physical_row_phase
#print axioms common_index_two_frequency
#print axioms weighted_residue_two_frequency

end
end Chen39CoreTwoFrequency
