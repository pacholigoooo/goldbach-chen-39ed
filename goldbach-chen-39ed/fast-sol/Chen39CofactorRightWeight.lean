import Chen39NonuniformCofactor
import QuantRowsToJoint39Auxiliary

namespace Chen39CofactorRightWeight

open Finset Chen39CofactorPrimeSieve
open ChenSquareSample.BrunCut (Clean)
open QuantRowsToJoint39Auxiliary (RightClean)
open scoped Classical

def rightProduct (q : ℕ) : ℕ := q * (q + 2) * (q + 6) * (q + 8)

/-- The right family is fixed before a target is specified. -/
noncomputable def primeCofactorP3 (X : ℕ) (κ a : ℝ) : Finset ℕ :=
  (cofactorWindow X).filter fun u =>
    let q := rightOf u
    u.Prime ∧ u % 30 = 11 ∧
      Clean ⌊(X : ℝ) ^ κ⌋₊ q ∧ Clean ⌊(X : ℝ) ^ κ⌋₊ (q + 2) ∧
      Clean ⌊(X : ℝ) ^ a⌋₊ (q + 6) ∧ (q + 6).primeFactorsList.length ≤ 3 ∧
      Squarefree (rightProduct q)

noncomputable def rightIndicator (X : ℕ) (κ a : ℝ) (q : ℕ) : ℝ :=
  if q ∈ (primeCofactorP3 X κ a).image rightOf then 1 else 0

theorem right_indicator_bounds (X : ℕ) (κ a : ℝ) (q : ℕ) :
    0 ≤ rightIndicator X κ a q ∧ rightIndicator X κ a q ≤ 1 := by
  unfold rightIndicator
  split_ifs <;> norm_num

theorem mem_prime_cofactor_of_nonzero {X q : ℕ} {κ a : ℝ}
    (hq : rightIndicator X κ a q ≠ 0) :
    ∃ u ∈ primeCofactorP3 X κ a, rightOf u = q := by
  by_cases h : q ∈ (primeCofactorP3 X κ a).image rightOf
  · exact mem_image.mp h
  · exact (hq (ite_eq_right h)).elim

theorem right_indicator_support {X q : ℕ} {κ a : ℝ}
    (hX : 480 ≤ X) (hq : rightIndicator X κ a q ≠ 0) :
    q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
      (q + 6).primeFactorsList.length ≤ 3 ∧
      ((q + 8) / 5).Prime ∧ (q + 8).primeFactorsList.length = 2 ∧
      Squarefree (rightProduct q) := by
  obtain ⟨u, hu, rfl⟩ := mem_prime_cofactor_of_nonzero hq
  obtain ⟨hU, hPrime, _, _, _, _, hP3, hSquare⟩ := mem_filter.mp hu
  have hQ : rightOf u + 8 = 5 * u := (Chen39NonuniformCofactor.cofactor_shift_geometry hX hU).2.1
  have hRight : rightOf u ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) := by
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hU
    apply mem_Ioc.mpr
    dsimp only [rightOf]
    omega
  refine ⟨hRight, hP3, ?_, ?_, hSquare⟩
  · rw [hQ, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
    exact hPrime
  · rw [hQ]
    exact ((by decide : Nat.Prime 5).mul_isAlmostPrime_two hPrime).2

/-- The actual prime cofactor is beyond the entire left sieve cutoff.
The fixed factor five lies outside the six-root sieve. -/
theorem right_indicator_clean {X q w : ℕ} {κ a : ℝ}
    (hX : 480 ≤ X) (hW : w ≤ X / 6)
    (hκ : w ≤ ⌊(X : ℝ) ^ κ⌋₊) (ha : w ≤ ⌊(X : ℝ) ^ a⌋₊)
    (hq : rightIndicator X κ a q ≠ 0) : RightClean w q := by
  obtain ⟨u, hu, rfl⟩ := mem_prime_cofactor_of_nonzero hq
  obtain ⟨hU, hPrime, _, hQ, hQ₂, hQ₆, _, _⟩ := mem_filter.mp hu
  have hEight : rightOf u + 8 = 5 * u :=
    (Chen39NonuniformCofactor.cofactor_shift_geometry hX hU).2.1
  have hUgt : w < u := hW.trans_lt (mem_Ioc.mp hU).1
  intro ℓ hℓ h7
  obtain ⟨hℓw, hPrimeℓ⟩ := Nat.mem_primesLE.mp hℓ
  have hℓκ := Nat.mem_primesLE.mpr ⟨hℓw.trans hκ, hPrimeℓ⟩
  have hℓa := Nat.mem_primesLE.mpr ⟨hℓw.trans ha, hPrimeℓ⟩
  refine ⟨hQ ℓ hℓκ, hQ₂ ℓ hℓκ, hQ₆ ℓ hℓa, ?_⟩
  rw [hEight, hPrimeℓ.dvd_mul, not_or]
  exact ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    fun h => hUgt.not_ge (((Nat.dvd_prime hPrime).mp h).resolve_left hPrimeℓ.ne_one ▸ hℓw)⟩

#print axioms right_indicator_bounds
#print axioms right_indicator_support
#print axioms right_indicator_clean

end Chen39CofactorRightWeight
