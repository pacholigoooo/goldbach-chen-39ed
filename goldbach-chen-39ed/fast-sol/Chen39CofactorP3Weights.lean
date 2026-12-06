import Chen39CofactorP3Radii
import Chen39NonuniformCofactor

namespace Chen39CofactorP3Weights

open Finset Chen39CofactorP3Radii Chen39NonuniformCofactor GoldbachRoughFifth
open scoped Classical
noncomputable section

def blockCost (B t : ℕ) : ℝ :=
  ∑ i : Fin 5, blockWeight i * ∑ r ∈ marks B i, if r ∣ t then (1 : ℝ) else 0

def markedMass (A : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2), w u

def chargedMass (B : ℕ) (A : Finset ℕ) : ℝ :=
  (∑ u ∈ A, bvPrimeWeight u) -
    ∑ i : Fin 5, blockWeight i * ∑ r ∈ marks B i, markedMass A bvPrimeWeight r

theorem blockCost_nonneg (B t : ℕ) : 0 ≤ blockCost B t := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (block_weight_bounds i).1 (sum_nonneg (fun r _ => by split_ifs <;> norm_num))

theorem chargedMass_eq (B : ℕ) (A : Finset ℕ) :
    chargedMass B A = ∑ u ∈ A, bvPrimeWeight u * (1 - blockCost B (5 * u - 2)) := by
  unfold chargedMass markedMass blockCost
  simp_rw [mul_sub, mul_one, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm (s := A)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  split_ifs <;> ring

/-- The five constant block weights dominate the exact Richert charge.
Ceiling the base ensures that the exact top cutoff is the cube root of
the size used in the certificate, without an endpoint loss. -/
theorem richertCost_le_blockCost {B t : ℕ} (hB : 2 ≤ B) (ht : 0 < t)
    (hSmall : ∀ r ∈ t.primeFactors, lowerCut B ≤ r) :
    richertCost (B ^ 108) (1 / 3) t ≤ blockCost B t := by
  let L := Real.log (B : ℝ)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hDen : 0 < 36 * L := by positivity
  have hLog (j : ℕ) : Real.log ((B ^ j : ℕ) : ℝ) = (j : ℝ) * L := by
    rw [Nat.cast_pow, Real.log_pow]
  have hEq : (1 / 3 : ℝ) * Real.log ((B ^ 108 : ℕ) : ℝ) = 36 * L := by rw [hLog]; push_cast; ring
  unfold richertCost
  rw [hEq]
  have hOne (r : ℕ) (hr : r ∈ t.primeFactors) :
      max 0 (1 - Real.log (r : ℝ) / (36 * L)) ≤
        ∑ i : Fin 5, if r ∈ marks B i then blockWeight i else 0 := by
    have hrP := Nat.prime_of_mem_primeFactors hr
    have hr₀ : 0 < (r : ℝ) := Nat.cast_pos.mpr hrP.pos
    have hN (i : Fin 5) : 0 ≤ if r ∈ marks B i then blockWeight i else 0 := by
      split_ifs
      · exact (block_weight_bounds i).1
      · exact le_rfl
    by_cases hh : r < B ^ 36
    · have hR : r ∈ markedBand B := mem_filter.mpr ⟨mem_Ico.mpr ⟨hSmall r hr, hh⟩, hrP⟩
      rw [← marked_cover B hB] at hR
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hR
      have hLo := (mem_marks.mp hi).2.1
      have hLogLo := Real.log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by omega : 0 < B))) (Nat.cast_le.mpr hLo)
      rw [hLog] at hLogLo
      have hCut : (loExp i : ℝ) / 36 ≤ Real.log (r : ℝ) / (36 * L) := by
        apply (le_div_iff₀ hDen).mpr
        convert hLogLo using 1; ring
      apply (max_le (block_weight_bounds i).1 (sub_le_sub_left hCut 1)).trans
      have hterm := single_le_sum (s := univ) (f := fun j : Fin 5 => if r ∈ marks B j then blockWeight j else 0)
        (fun j _ => hN j) (mem_univ i)
      simpa only [ite_eq_left hi] using hterm
    · have hLogHi := Real.log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by omega : 0 < B)))
        (Nat.cast_le.mpr (le_of_not_gt hh))
      rw [hLog] at hLogHi
      have hz : 1 - Real.log (r : ℝ) / (36 * L) ≤ 0 := by
        apply sub_nonpos.mpr
        apply (le_div_iff₀ hDen).mpr
        simpa only [one_mul, Nat.cast_ofNat] using hLogHi
      rw [max_eq_left hz]
      exact sum_nonneg fun i _ => hN i
  apply (sum_le_sum hOne).trans
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  let P := t.primeFactors.filter (fun r => r ∈ marks B i)
  have hP : P = (marks B i).filter (fun r => r ∣ t) := by
    ext r
    simp only [P, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2, h.1.2.1⟩,
      fun h => ⟨⟨(mem_marks.mp h.1).1, h.2, ht.ne'⟩, h.1⟩⟩
  rw [← sum_filter, show t.primeFactors.filter (fun r => r ∈ marks B i) = P from rfl,
    hP, mul_sum, sum_filter]
  exact sum_congr rfl (fun _ _ => by split_ifs <;> ring)

theorem omega_le_three_of_block_pos {B t : ℕ} (hB : 2 ≤ B) (ht : t ≤ B ^ 108) (hSF : Squarefree t)
    (hRough : ∀ r ∈ t.primeFactors, lowerCut B ≤ r) (hPos : 0 < 1 - blockCost B t) :
    t.primeFactorsList.length ≤ 3 := by
  have hLarge : 1 < B ^ 108 := one_lt_pow₀ (by omega) (by decide)
  apply omega_le_three_of_richert_pos hLarge (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1)
    (by norm_num) ht hSF
  have h := richertCost_le_blockCost hB (Nat.pos_of_ne_zero hSF.ne_zero) hRough
  unfold richertWeight
  rw [div_one]
  linarith only [h, hPos]

/-- A positive signed mass gives a count after a specified square tail is
removed. The same index supplies the prime cofactor and the shift. -/
theorem chargedMass_le_count {X B : ℕ} (hB : 2 ≤ B) (hBX : X ≤ B ^ 108)
    (A good bad : Finset ℕ)
    (hSize : ∀ u ∈ A, u ≤ X ∧ 5 * u - 2 ≤ X)
    (hRough : ∀ u ∈ A, ∀ r ∈ (5 * u - 2).primeFactors, lowerCut B ≤ r)
    (hSq : ∀ u ∈ A, u.Prime → u ∉ bad → Squarefree (5 * u - 2))
    (hGood : ∀ u ∈ A, u.Prime → u ∉ bad → (5 * u - 2).primeFactorsList.length ≤ 3 → u ∈ good) :
    chargedMass B A ≤ Real.log (X : ℝ) * ((good.card : ℝ) + (bad.card : ℝ)) := by
  rw [chargedMass_eq]
  have hL : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ u ∈ A, ((if u ∈ good then Real.log (X : ℝ) else 0) +
        (if u ∈ bad then Real.log (X : ℝ) else 0)) := by
      apply sum_le_sum
      intro u hu
      have hC : 0 ≤ blockCost B (5 * u - 2) := blockCost_nonneg ..
      by_cases hP : u.Prime
      · have hLog := Real.log_le_log (Nat.cast_pos.mpr hP.pos) (Nat.cast_le.mpr (hSize u hu).1)
        have hCap : Real.log (u : ℝ) * (1 - blockCost B (5 * u - 2)) ≤ Real.log (X : ℝ) :=
          (mul_le_mul_of_nonneg_left (sub_le_self _ hC) (Real.log_natCast_nonneg u)).trans_eq (mul_one _) |>.trans hLog
        rw [bvPrimeWeight, ite_eq_left hP]
        by_cases hBad : u ∈ bad
        · rw [ite_eq_left hBad]
          exact hCap.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
        · rw [ite_eq_right hBad, add_zero]
          by_cases hG : u ∈ good
          · rw [ite_eq_left hG]
            exact hCap
          · rw [ite_eq_right hG]
            apply mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg u)
            by_contra! hPos
            exact hG (hGood u hu hP hBad (omega_le_three_of_block_pos hB ((hSize u hu).2.trans hBX)
              (hSq u hu hP hBad) (hRough u hu) hPos))
      · rw [bvPrimeWeight, ite_eq_right hP, zero_mul]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    _ = (((A.filter (· ∈ good)).card : ℝ) + ((A.filter (· ∈ bad)).card : ℝ)) * Real.log (X : ℝ) := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, add_mul]
    _ ≤ _ := by
      rw [mul_comm (Real.log (X : ℝ))]
      apply mul_le_mul_of_nonneg_right _ hL
      exact add_le_add (Nat.cast_le.mpr (card_le_card (fun u hu => (mem_filter.mp hu).2)))
        (Nat.cast_le.mpr (card_le_card (fun u hu => (mem_filter.mp hu).2)))

#print axioms richertCost_le_blockCost
#print axioms chargedMass_le_count

end
end Chen39CofactorP3Weights
