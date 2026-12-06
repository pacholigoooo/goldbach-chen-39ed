import ChenSixLocalDensity

/-! The six-root Euler-product lower bound, with a natural-number
version for the product of the permitted residue counts. -/

namespace ChenSixRootDensity

open Finset
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel

open private ChenSixLocalDensity.normalized_subset_lower from ChenSixLocalDensity

def largePrimes (z : ℕ) : Finset ℕ := z.primesLE.filter (fun p => 7 ≤ p)

private theorem normalized_product_lower (z : ℕ) :
    (720 / 46656 : ℝ) ≤
      (∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ))) * primeProduct (largePrimes z) ^ 6 := by
  have hSub : largePrimes z ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    obtain ⟨hPrime, hSeven⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨by omega, (Nat.mem_primesLE.mp hPrime).1.trans (le_max_right _ _)⟩
  have h := ChenSixLocalDensity.normalized_subset_lower z (largePrimes z) hSub
  change (720 / 46656 : ℝ) ≤ ∏ p ∈ largePrimes z,
    (1 - 6 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 6 at h
  rw [prod_mul_distrib, prod_pow] at h
  exact h

private theorem normalized_product_mono (z : ℕ) :
    primeProduct (largePrimes z) ≤ primeProduct z.primesLE := by
  unfold primeProduct
  apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
  · intro p hp
    have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
  · intro p hp _
    have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
    linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]

/-- The lower bound holds at every cutoff, including those below seven. -/
theorem six_root_density :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      C / Real.log ((z : ℝ) + 2) ^ 6 ≤ ∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ)) := by
  obtain ⟨K, hK, hMertens⟩ := prime_product_band
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 1 + (Real.log 2)⁻¹
  have hA : 0 < A := add_pos one_pos (inv_pos.mpr hLogTwo)
  let C : ℝ := (720 / 46656) / (K * A) ^ 6
  refine ⟨C, div_pos (by norm_num) (pow_pos (mul_pos hKPos hA) 6), ?_⟩
  intro z
  let L := Real.log ((z : ℝ) + 2)
  have hLTwo : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hL : 0 < L := hLogTwo.trans_le hLTwo
  have hLog : Real.log ((z : ℝ) + 1) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hOne : 1 ≤ (Real.log 2)⁻¹ * L := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hLogTwo).mpr (by simpa using hLTwo)
  have hScale : 1 + Real.log ((z : ℝ) + 1) ≤ A * L := by
    dsimp only [A]
    rw [add_mul, one_mul]
    linarith only [hLog, hOne]
  have hProd : primeProduct (largePrimes z) ≤ (K * A) * L := by
    calc
      _ ≤ primeProduct z.primesLE := normalized_product_mono z
      _ ≤ K * (1 + Real.log ((z : ℝ) + 1)) := by
        simpa using hMertens z 0 (Nat.zero_le z)
      _ ≤ K * (A * L) := mul_le_mul_of_nonneg_left hScale hKPos.le
      _ = _ := (mul_assoc K A L).symm
  have hProdNonneg : 0 ≤ primeProduct (largePrimes z) :=
    zero_le_one.trans (product_one_le _ (fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  have hDensityNonneg : 0 ≤ ∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hSeven : (7 : ℝ) ≤ p := Nat.cast_le.mpr (mem_filter.mp hp).2
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr (by linarith))
  change C / L ^ 6 ≤ _
  calc
    _ = (720 / 46656 : ℝ) / ((K * A) * L) ^ 6 := by dsimp only [C]; rw [div_div, ← mul_pow]
    _ ≤ _ := (div_le_iff₀ (pow_pos (mul_pos (mul_pos hKPos hA) hL) 6)).mpr
      ((normalized_product_lower z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hProdNonneg hProd 6) hDensityNonneg))

/-- The same inequality after clearing the product of the prime moduli. -/
theorem six_root_nat_product_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      C * ((∏ p ∈ largePrimes z, p : ℕ) : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 ≤
        ((∏ p ∈ largePrimes z, (p - 6) : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := six_root_density
  refine ⟨C, hC, fun z => ?_⟩
  let S := largePrimes z
  have hIdentity : (∏ p ∈ S, (1 - 6 / (p : ℝ))) * ((∏ p ∈ S, p : ℕ) : ℝ) =
      ((∏ p ∈ S, (p - 6) : ℕ) : ℝ) := by
    rw [Nat.cast_prod (fun p : ℕ => p) S, Nat.cast_prod (fun p : ℕ => p - 6) S,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hSeven := (mem_filter.mp hp).2
    have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp₀, Nat.cast_sub (by omega : 6 ≤ p), Nat.cast_ofNat]
  calc
    _ = (C / Real.log ((z : ℝ) + 2) ^ 6) * ((∏ p ∈ S, p : ℕ) : ℝ) := by ring
    _ ≤ (∏ p ∈ S, (1 - 6 / (p : ℝ))) * ((∏ p ∈ S, p : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (h z) (Nat.cast_nonneg _)
    _ = _ := hIdentity

#print axioms six_root_density
#print axioms six_root_nat_product_lower

end ChenSixRootDensity
