import Chen39DoubleParityMoment
import Chen39P11QuotientOmega

/-! The first parity step on a P11 row. Its right endpoint is already
genuinely Chen, so only the six-shift sign and its odd composite tail enter. -/

namespace Chen39GapSixParityRows

open Finset Chen39CofactorParity Chen39DoubleParity
open Chen39CofactorChenCore Chen39P11QuotientOmega Chen39TrueChenShiftTransfer
open scoped Classical
noncomputable section

def gapSixRight (a X Z : ℕ) : Finset ℕ :=
  (cappedP11Rights a 127 X Z).filter (fun q => (q + 6).Prime)

def signSum (A : Finset ℕ) : ℝ := ∑ q ∈ A, paritySign (q + 6)

def oddSum (A : Finset ℕ) : ℝ := ∑ q ∈ A, oddComposite (q + 6)

theorem row_card_identity (a X n Z : ℕ) :
    let A := roughFiber X n Z (cappedP11Rights a 127 X Z)
    2 * ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) =
      (A.card : ℝ) - signSum A - 2 * oddSum A := by
  intro A
  have he : roughFiber X n Z (gapSixRight a X Z) = A.filter (fun q => (q + 6).Prime) := by
    ext q
    simp only [A, gapSixRight, roughFiber, mem_filter]
    tauto
  rw [he, signSum, oddSum, card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_sum, mul_sum]
  rw [show (A.card : ℝ) = ∑ _q ∈ A, (1 : ℝ) by simp, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  have hh := prime_eq_parity_sub_odd (t := q + 6) (by omega)
  simpa only [primeSelection, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one] using
    (show 2 * primeSelection (q + 6) = 1 - paritySign (q + 6) - 2 * oddComposite (q + 6) by
      linarith only [hh])

def excessEnergy (A : Finset ℕ) (α d : ℝ) : ℝ :=
  (max 0 (signSum A - α * A.card)) ^ 2 + 4 * (max 0 (oddSum A - d * A.card)) ^ 2

private theorem energy_of_small_gap_six {a X n Z : ℕ} {α d Δ : ℝ}
    (hSlack : Δ = 1 - α - 2 * d) (hΔ : 0 < Δ)
    (hBad : ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) <
      Δ * ((roughFiber X n Z (cappedP11Rights a 127 X Z)).card : ℝ) / 4) :
    let A := roughFiber X n Z (cappedP11Rights a 127 X Z)
    (Δ * (A.card : ℝ)) ^ 2 / 8 ≤ excessEnergy A α d := by
  intro A
  let e₁ := max 0 (signSum A - α * A.card)
  let e₂ := max 0 (oddSum A - d * A.card)
  have h₁ : signSum A - α * A.card ≤ e₁ := le_max_right _ _
  have h₂ : oddSum A - d * A.card ≤ e₂ := le_max_right _ _
  have hS : Δ * (A.card : ℝ) = (1 - α - 2 * d) * A.card := congrArg (· * (A.card : ℝ)) hSlack
  have hId := row_card_identity a X n Z
  change 2 * ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) =
    (A.card : ℝ) - signSum A - 2 * oddSum A at hId
  change ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) < Δ * (A.card : ℝ) / 4 at hBad
  have hL : Δ * (A.card : ℝ) / 2 ≤ e₁ + 2 * e₂ :=
    by linarith only [hId, hSlack, hS, h₁, h₂, hBad]
  have hSq : (Δ * (A.card : ℝ) / 2) ^ 2 ≤ (e₁ + 2 * e₂) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hL _
  have hUp : (e₁ + 2 * e₂) ^ 2 ≤ 2 * (e₁ ^ 2 + 4 * e₂ ^ 2) :=
    by nlinarith only [sq_nonneg (e₁ - 2 * e₂)]
  calc
    _ = (Δ * (A.card : ℝ) / 2) ^ 2 / 2 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num)).mpr ((hSq.trans hUp).trans_eq (mul_comm _ _))

theorem first_stage_exceptional_rows_le (targets : Finset ℕ) (a X Z : ℕ)
    {α d Δ m B : ℝ} (hSlack : Δ = 1 - α - 2 * d) (hΔ : 0 < Δ) (hm : 0 < m)
    (hMass : ∀ n ∈ targets, m ≤ ((roughFiber X n Z (cappedP11Rights a 127 X Z)).card : ℝ))
    (hEnergy : (∑ n ∈ targets, excessEnergy (roughFiber X n Z (cappedP11Rights a 127 X Z)) α d) ≤ B) :
    ((targets.filter (fun n => ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) <
      Δ * ((roughFiber X n Z (cappedP11Rights a 127 X Z)).card : ℝ) / 4)).card : ℝ) ≤
      8 * B / (Δ * m) ^ 2 := by
  let E := targets.filter (fun n => ((roughFiber X n Z (gapSixRight a X Z)).card : ℝ) <
    Δ * ((roughFiber X n Z (cappedP11Rights a 127 X Z)).card : ℝ) / 4)
  let Q (n : ℕ) := excessEnergy (roughFiber X n Z (cappedP11Rights a 127 X Z)) α d
  have hRow (n : ℕ) (hn : n ∈ E) : (Δ * m) ^ 2 / 8 ≤ Q n := by
    obtain ⟨hT, hBad⟩ := mem_filter.mp hn
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ Δ * m)
      (mul_le_mul_of_nonneg_left (hMass n hT) hΔ.le) 2
    exact (div_le_div_of_nonneg_right hP (by norm_num)).trans
      (energy_of_small_gap_six hSlack hΔ hBad)
  have hTotal : (E.card : ℝ) * ((Δ * m) ^ 2 / 8) ≤ B := calc
    _ = ∑ _n ∈ E, (Δ * m) ^ 2 / 8 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, Q n := sum_le_sum hRow
    _ ≤ ∑ n ∈ targets, Q n := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun n _ _ => by dsimp [Q, excessEnergy]; positivity)
    _ ≤ _ := hEnergy
  apply (le_div_iff₀ (by positivity : 0 < (Δ * m) ^ 2)).mpr
  linarith only [hTotal]

#print axioms row_card_identity
#print axioms first_stage_exceptional_rows_le

end
end Chen39GapSixParityRows
