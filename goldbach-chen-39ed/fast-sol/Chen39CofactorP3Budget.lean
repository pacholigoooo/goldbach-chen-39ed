import Chen39CofactorP3Weights

namespace Chen39CofactorP3Budget

open Finset Chen39CofactorP3Radii Chen39CofactorP3Weights Chen39CofactorP4Hybrid
open Chen39LinearSieveAudit GoldbachRoughFifth
open scoped Classical
noncomputable section

def upperObserved (y B : ℕ) (i : Fin 5) (A : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2),
    if Nat.Coprime (bandProduct y (upperCut B i)) (5 * u - 2) then w u else 0

def markedMain (y B : ℕ) : ℝ :=
  ∑ i : Fin 5, blockWeight i * bandDensity y (upperCut B i) * ∑ r ∈ marks B i, progressionDensity r

theorem prime_weight_nonneg (u : ℕ) : 0 ≤ bvPrimeWeight u := by
  unfold bvPrimeWeight
  split_ifs <;> positivity

theorem bandProduct_mono {y z z' : ℕ} (hZ : z ≤ z') : bandProduct y z ∣ bandProduct y z' := by
  unfold bandProduct
  apply Finset.prod_dvd_prod_of_subset _ _ id
  intro p hp
  obtain ⟨hpP, hpY, hpZ⟩ := mem_bandPrimes.mp hp
  exact mem_bandPrimes.mpr ⟨hpP, hpY, hpZ.trans_le hZ⟩

/-- The marked upper sieve only removes tests from the original high
band and replaces the exact low indicator by its nonnegative upper weight. -/
theorem marked_mass_le_relaxed_upper {y B : ℕ} (hB : 2 ≤ B) (i : Fin 5) (A : Finset ℕ)
    (upper : ℕ → ℝ) (small : ℕ → Prop) (hUpper : ∀ u, smallIndicator small u ≤ upper u) (r : ℕ) :
    markedMass (survivors y (lowerCut B) A small) bvPrimeWeight r ≤
      upperObserved y B i A (fun u => bvPrimeWeight u * upper u) r := by
  let S := (survivors y (lowerCut B) A small).filter (fun u => r ∣ 5 * u - 2)
  let T := (A.filter (fun u => r ∣ 5 * u - 2)).filter
    (fun u => Nat.Coprime (bandProduct y (upperCut B i)) (5 * u - 2))
  have hSub : S ⊆ T := by
    intro u hu
    obtain ⟨huS, huR⟩ := mem_filter.mp hu
    obtain ⟨huA, _, huG⟩ := mem_filter.mp huS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨huA, huR⟩,
      huG.coprime_dvd_left (bandProduct_mono (smaller_upper_cut hB i).le)⟩
  change (∑ u ∈ S, bvPrimeWeight u) ≤ _
  calc
    _ ≤ ∑ u ∈ S, bvPrimeWeight u * upper u := by
      apply sum_le_sum
      intro u hu
      have hs : small u := (mem_filter.mp (mem_filter.mp hu).1).2.1
      have h : 1 ≤ upper u := by simpa only [smallIndicator, ite_eq_left hs] using hUpper u
      exact le_mul_of_one_le_right (prime_weight_nonneg u) h
    _ ≤ ∑ u ∈ T, bvPrimeWeight u * upper u := by
      apply sum_le_sum_of_subset_of_nonneg hSub
      intro u _ _
      have h0 : 0 ≤ smallIndicator small u := by unfold smallIndicator; split_ifs <;> norm_num
      exact mul_nonneg (prime_weight_nonneg u) (h0.trans (hUpper u))
    _ = _ := by rw [upperObserved, ← sum_filter]

set_option maxHeartbeats 2500000 in
/-- Combine the real baseline lower sum, the five marked upper sums,
and the measured excess of the low Brun upper weight. -/
theorem finite_charged_budget {y B : ℕ} (hB : 2 ≤ B) (A : Finset ℕ)
    (upper : ℕ → ℝ) (small : ℕ → Prop) (hUpper : ∀ u, smallIndicator small u ≤ upper u)
    {M J Lc Uc : ℝ} (hJ : 0 ≤ J) (E : Fin 5 → ℕ → ℝ)
    (hLow : Lc * M * bandDensity y (lowerCut B) - J ≤
      ∑ u ∈ A, if Nat.Coprime (bandProduct y (lowerCut B)) (5 * u - 2)
        then bvPrimeWeight u * upper u else 0)
    (hRow : ∀ i r, r ∈ marks B i → upperObserved y B i A (fun u => bvPrimeWeight u * upper u) r ≤
      Uc * M * progressionDensity r * bandDensity y (upperCut B i) + E i r)
    (hRowError : ∀ i, (∑ r ∈ marks B i, E i r) ≤ J) :
    Lc * M * bandDensity y (lowerCut B) - Uc * M * markedMain y B -
      smallGap A bvPrimeWeight upper small - 6 * J ≤
      chargedMass B (survivors y (lowerCut B) A small) := by
  let S := survivors y (lowerCut B) A small
  have hBaseline := hLow.trans (sifted_upper_le_survivors_add_gap y (lowerCut B) A bvPrimeWeight upper small
    (fun u _ => prime_weight_nonneg u) (fun u _ => hUpper u))
  have hMark (i : Fin 5) : (∑ r ∈ marks B i, markedMass S bvPrimeWeight r) ≤
      Uc * M * bandDensity y (upperCut B i) * (∑ r ∈ marks B i, progressionDensity r) + J := by
    calc
      _ ≤ ∑ r ∈ marks B i, (Uc * M * progressionDensity r * bandDensity y (upperCut B i) + E i r) :=
        sum_le_sum fun r hr => (marked_mass_le_relaxed_upper hB i A upper small hUpper r).trans (hRow i r hr)
      _ = Uc * M * bandDensity y (upperCut B i) * (∑ r ∈ marks B i, progressionDensity r) +
          ∑ r ∈ marks B i, E i r := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := add_le_add (le_refl _) (hRowError i)
  have hDebit : (∑ i : Fin 5, blockWeight i * ∑ r ∈ marks B i, markedMass S bvPrimeWeight r) ≤
      Uc * M * markedMain y B + 5 * J := by
    calc
      _ ≤ ∑ i : Fin 5, blockWeight i *
          (Uc * M * bandDensity y (upperCut B i) * (∑ r ∈ marks B i, progressionDensity r) + J) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hMark i) (block_weight_bounds i).1)
      _ ≤ ∑ i : Fin 5, ((Uc * M) * (blockWeight i * bandDensity y (upperCut B i) *
          (∑ r ∈ marks B i, progressionDensity r)) + J) := by
        apply sum_le_sum
        intro i _
        rw [mul_add]
        apply add_le_add
        · exact le_of_eq (by ring)
        · exact mul_le_of_le_one_left hJ (block_weight_bounds i).2
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [markedMain, nsmul_eq_mul]
  change Lc * M * bandDensity y (lowerCut B) - Uc * M * markedMain y B -
    smallGap A bvPrimeWeight upper small - 6 * J ≤ chargedMass B S
  unfold chargedMass
  linarith only [hBaseline, hDebit]

#print axioms finite_charged_budget

end
end Chen39CofactorP3Budget
