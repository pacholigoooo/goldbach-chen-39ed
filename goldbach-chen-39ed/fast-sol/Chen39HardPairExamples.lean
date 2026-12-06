import Chen39HardPairLocal

namespace Chen39HardPairExamples

open Finset Sol39Chen Chen39HardPairLocal

def rightWindow (X : ℕ) : Finset ℕ := Ioc (5 * X / 6) (7 * X / 8)

def witnesses (X n : ℕ) : Finset ℕ :=
  (rightWindow X).filter fun q => q ≤ n ∧ ChenPrime (n - q) ∧ ChenPrime q ∧ ChenPrime (q + 6)

/-- The unique representation in this auxiliary window uses the forced five
on the left. -/
theorem third_branch_only :
    184 ∈ ChenPowerRows.window 120 ∧ witnesses 120 184 = {101} ∧
      101 % 5 = 1 ∧ 184 - 101 + 2 = 5 * 17 ∧ Nat.Prime 17 := by
  decide +kernel

/-- Both local disjunctions can pass with the exact common primes and exact
left Chen primes, even when each whole branch is ruled out. -/
theorem crossed_small_primes :
    let X := 207147
    let n := 310834
    let u := 36251
    n ∈ ChenPowerRows.window X ∧ n % 5 = 4 ∧ u % 210 = 131 ∧
      qA u ∈ rightWindow X ∧ qB u ∈ rightWindow X ∧
      goodSeven n (qA u) ∧ goodSeven n (qB u) ∧
      u.Prime ∧ (qB u).Prime ∧ ChenPrime (n - qA u) ∧ ChenPrime (n - qB u) ∧
      (qA u + 2).primeFactorsList.length ≤ 2 ∧ (qB u + 8).primeFactorsList.length ≤ 2 ∧
      (∀ p ∈ ({11,13} : Finset ℕ),
        (5 : ZMod p) * (u : ZMod p) ∉ rootsA n p ∨ (5 : ZMod p) * (u : ZMod p) ∉ rootsB n p) ∧
      ¬ (∀ p ∈ ({11,13} : Finset ℕ), (5 : ZMod p) * (u : ZMod p) ∉ rootsA n p) ∧
      ¬ (∀ p ∈ ({11,13} : Finset ℕ), (5 : ZMod p) * (u : ZMod p) ∉ rootsB n p) ∧
      ¬ (qA u).Prime ∧ ¬ (qB u + 6).Prime := by
  dsimp only
  have hA₁₁ : (5 : ZMod 11) * (36251 : ZMod 11) ∈ rootsA 310834 11 := by decide
  have hB₁₁ : (5 : ZMod 11) * (36251 : ZMod 11) ∉ rootsB 310834 11 := by decide
  have hA₁₃ : (5 : ZMod 13) * (36251 : ZMod 13) ∉ rootsA 310834 13 := by decide
  have hB₁₃ : (5 : ZMod 13) * (36251 : ZMod 13) ∈ rootsB 310834 13 := by decide
  have hU : Nat.Prime 36251 := by norm_num
  have hQ : (qB 36251).Prime := by norm_num [qB]
  have hA : ChenPrime (310834 - qA 36251) := by
    change Nat.Prime 129587 ∧ (129589 : ℕ).primeFactorsList.length ≤ 2
    have h : Nat.Prime 129589 := by norm_num
    exact ⟨by norm_num,by rw [Nat.primeFactorsList_prime h]; decide⟩
  have hB : ChenPrime (310834 - qB 36251) := by
    change Nat.Prime 129581 ∧ (101 * 1283 : ℕ).primeFactorsList.length ≤ 2
    have h₁ : Nat.Prime 101 := by norm_num
    have h₂ : Nat.Prime 1283 := by norm_num
    exact ⟨by norm_num,(h₁.mul_isAlmostPrime_two h₂).2.le⟩
  have hPA : (qA 36251 + 2).primeFactorsList.length ≤ 2 := by
    change (211 * 859 : ℕ).primeFactorsList.length ≤ 2
    have h₁ : Nat.Prime 211 := by norm_num
    have h₂ : Nat.Prime 859 := by norm_num
    exact (h₁.mul_isAlmostPrime_two h₂).2.le
  have hPB : (qB 36251 + 8).primeFactorsList.length ≤ 2 := by
    change (41 * 4421 : ℕ).primeFactorsList.length ≤ 2
    have h₁ : Nat.Prime 41 := by norm_num
    have h₂ : Nat.Prime 4421 := by norm_num
    exact (h₁.mul_isAlmostPrime_two h₂).2.le
  have hN : 310834 ∈ ChenPowerRows.window 207147 := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by decide⟩,by decide⟩
  have hWinA : qA 36251 ∈ rightWindow 207147 := by
    simp only [rightWindow,mem_Ioc,qA]
    norm_num
  have hWinB : qB 36251 ∈ rightWindow 207147 := by
    simp only [rightWindow,mem_Ioc,qB]
    norm_num
  have hSevenA : goodSeven 310834 (qA 36251) := by norm_num [goodSeven,qA]
  have hSevenB : goodSeven 310834 (qB 36251) := by norm_num [goodSeven,qB]
  refine ⟨hN,by decide,by decide,hWinA,hWinB,hSevenA,hSevenB,
    hU,hQ,hA,hB,hPA,hPB,?_,?_,?_,by norm_num [qA],by norm_num [qB]⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inr hB₁₁
    · exact Or.inl hA₁₃
  · intro h
    exact h 11 (by decide) hA₁₁
  · intro h
    exact h 13 (by decide) hB₁₃

#print axioms third_branch_only
#print axioms crossed_small_primes

end Chen39HardPairExamples
