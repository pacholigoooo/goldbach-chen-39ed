import Chen39CofactorP3Absorption
import Chen39CofactorP3Weights

/-! Deleting the high square tail from the actual signed Richert sum. -/

namespace Chen39CofactorP3SquareDebit

open Finset GoldbachRoughFifth
open Chen39CofactorP3Radii Chen39CofactorP3Weights Chen39CofactorP3Absorption
open scoped Classical
noncomputable section

/-- The square deletion loses at most the uncharged prime weight of the
deleted points. This also allows negative signed summands on those points. -/
theorem charged_mass_after_high_squares {X B Z : ℕ} (A : Finset ℕ)
    (hSize : ∀ u ∈ A, 0 < 5*u-2 ∧ 5*u-2 ≤ X)
    (hRough : ∀ u ∈ A, ∀ r : ℕ, r.Prime → r ∣ 5*u-2 → Z ≤ r) :
    chargedMass B A - highSquareDebit X Z ≤
      chargedMass B (A.filter (fun u => Squarefree (5*u-2))) := by
  let w (u : ℕ) : ℝ := bvPrimeWeight u * (1-blockCost B (5*u-2))
  let good := A.filter (fun u => Squarefree (5*u-2))
  let bad := A.filter (fun u => ¬Squarefree (5*u-2))
  have hSplit : (∑ u ∈ good, w u) + (∑ u ∈ bad, w u) = ∑ u ∈ A, w u :=
    sum_filter_add_sum_filter_not A (fun u => Squarefree (5*u-2)) w
  have hBound : (∑ u ∈ bad, w u) ≤ highSquareDebit X Z :=
    (sum_le_sum (fun u _ => by
      have hNonneg : 0 ≤ bvPrimeWeight u := by unfold bvPrimeWeight; split_ifs <;> positivity
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (blockCost_nonneg B (5*u-2))) hNonneg).trans_eq
        (mul_one _))).trans (weighted_high_square_le A hSize hRough)
  simp only [chargedMass_eq]
  change (∑ u ∈ A, w u) - highSquareDebit X Z ≤ ∑ u ∈ good, w u
  linarith only [hSplit,hBound]

/-- A strict mass margin after the square debit produces a prime cofactor
and a squarefree shift with at most three prime divisors at the same point. -/
theorem p3_witness_of_square_debit {X B : ℕ} (A : Finset ℕ)
    (hB : 2 ≤ B) (hBX : X ≤ B^108)
    (hSize : ∀ u ∈ A, 0 < 5*u-2 ∧ 5*u-2 ≤ X)
    (hRough : ∀ u ∈ A, ∀ r : ℕ, r.Prime → r ∣ 5*u-2 → lowerCut B ≤ r)
    (hMass : highSquareDebit X (lowerCut B) < chargedMass B A) :
    ∃ u ∈ A, u.Prime ∧ Squarefree (5*u-2) ∧ (5*u-2).primeFactorsList.length ≤ 3 := by
  let good := A.filter (fun u => Squarefree (5*u-2))
  let w (u : ℕ) : ℝ := bvPrimeWeight u * (1-blockCost B (5*u-2))
  have hGood : 0 < ∑ u ∈ good, w u := by
    have h := (sub_pos.mpr hMass).trans_le (charged_mass_after_high_squares A hSize hRough)
    rwa [chargedMass_eq] at h
  have hOne : ∃ u ∈ good, 0 < w u := by
    by_contra! h
    exact hGood.not_ge (sum_nonpos h)
  obtain ⟨u,hu,hPos⟩ := hOne
  obtain ⟨huA,huSF⟩ := mem_filter.mp hu
  have hp : u.Prime := by
    by_contra h
    simp [w,bvPrimeWeight,h] at hPos
  have hRichert : 0 < 1-blockCost B (5*u-2) :=
    pos_of_mul_pos_right hPos (by
      rw [bvPrimeWeight,ite_eq_left hp]
      exact Real.log_natCast_nonneg u)
  refine ⟨u,huA,hp,huSF,omega_le_three_of_block_pos hB ((hSize u huA).2.trans hBX) huSF ?_ hRichert⟩
  intro r hr
  obtain ⟨hP,hDiv,_⟩ := Nat.mem_primeFactors.mp hr
  exact hRough u huA r hP hDiv

#print axioms charged_mass_after_high_squares
#print axioms p3_witness_of_square_debit

end
end Chen39CofactorP3SquareDebit
