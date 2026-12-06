import Chen39ShortSemiprimeFermat

namespace Chen39FiniteCenteredCoverage

open Chen39RoughWitnessCount Finset

/-- An original 39ed representation, with the additional six-form squarefreeness. -/
def strictRow (n q : ℕ) : Prop :=
  let p := n-q
  p ∈ representations n ∧ Squarefree (p*(p+2)*q*(q+2)*(q+6)*(q+8))

private theorem certify {p q n : ℕ} (factors : List ℕ) (hsum : p+q=n)
    (hp : chen p) (hq : chen q) (ht : chen (q+6))
    (heq : factors.prod = p*(p+2)*q*(q+2)*(q+6)*(q+8))
    (hpos : p*(p+2)*q*(q+2)*(q+6)*(q+8) ≠ 0)
    (hnodup : factors.Nodup) (hprimes : ∀ r ∈ factors, Nat.Prime r) : strictRow n q := by
  classical
  have hl : n-q=p := by omega
  have hr : n-p=q := by omega
  dsimp only [strictRow]
  rw [hl]
  refine ⟨?_, (Nat.squarefree_iff_nodup_primeFactorsList hpos).mpr
    ((Nat.primeFactorsList_unique heq hprimes).nodup_iff.mp hnodup)⟩
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (by omega), hp, hr.symm ▸ (show chen q ∧ chen (q+6) from ⟨hq, ht⟩)⟩

private theorem with_two {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : p+2=a*b) : chen p := by
  refine ⟨hp, ?_⟩
  rw [h, Chen39AffinePairTest.two_factors_iff ha.two_le hb.two_le]
  exact ⟨ha, hb⟩

private theorem with_one {p : ℕ} (hp : p.Prime) (h : (p+2).Prime) : chen p :=
  ⟨hp, by simp [Nat.primeFactorsList_prime h]⟩

attribute [local irreducible] strictRow

local macro "row_prime" : tactic => `(tactic| primality (cert := .witnesses [
    .lucas { root := 17, primeFactors := [2, 11, 182089] },
    .lucas { root := 2, primeFactors := [2, 17, 127, 859] },
    .lucas { root := 2, primeFactors := [2, 11, 84299] },
    .lucas { root := 2, primeFactors := [2, 17, 29, 37, 101] },
    .lucas { root := 3, primeFactors := [2, 3, 614113] },
    .lucas { root := 2, primeFactors := [2, 921169] },
    .lucas { root := 3, primeFactors := [2, 227407] },
    .lucas { root := 2, primeFactors := [2, 37, 49169] },
    .lucas { root := 2, primeFactors := [2, 895957] },
    .lucas { root := 2, primeFactors := [2, 31, 57059] },
    .lucas { root := 11, primeFactors := [2, 3, 6397] },
    .lucas { root := 2, primeFactors := [2, 3, 197, 379] },
    .lucas { root := 3, primeFactors := [2, 7, 13, 1019] },
    .lucas { root := 3, primeFactors := [2, 251, 367] },
    .lucas { root := 5, primeFactors := [2, 17, 1259] },
    .lucas { root := 5, primeFactors := [2, 3, 6397] },
    .lucas { root := 2, primeFactors := [2, 3, 67, 431] },
    .lucas { root := 3, primeFactors := [2, 3, 151, 251] },
    .lucas { root := 7, primeFactors := [2, 3, 281] },
    .lucas { root := 2, primeFactors := [2, 113, 373] },
    .lucas { root := 2, primeFactors := [2, 47, 607] },
    .lucas { root := 3, primeFactors := [2, 7, 439] },
    .lucas { root := 2, primeFactors := [2, 19, 523] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 751] },
    .lucas { root := 15, primeFactors := [2, 3, 7, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 41] },
    .lucas { root := 11, primeFactors := [2, 5, 13, 43] },
    .lucas { root := 2, primeFactors := [2, 17, 37] }
  ]))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem three_boundary_rows :
    strictRow 7222336 3638507 ∧ strictRow 7222336 3684677 ∧ strictRow 7715116 3709157 := by
  have h5 : Nat.Prime 5 := by row_prime
  have h7 : Nat.Prime 7 := by row_prime
  have h89 : Nat.Prime 89 := by row_prime
  have h127 : Nat.Prime 127 := by row_prime
  have h223 : Nat.Prime 223 := by row_prime
  have h641 : Nat.Prime 641 := by row_prime
  have h5591 : Nat.Prime 5591 := by row_prime
  have h16633 : Nat.Prime 16633 := by row_prime
  have h31543 : Nat.Prime 31543 := by row_prime
  have h39749 : Nat.Prime 39749 := by row_prime
  have h519787 : Nat.Prime 519787 := by row_prime
  have h727703 : Nat.Prime 727703 := by row_prime
  have h736937 : Nat.Prime 736937 := by row_prime
  have h741833 : Nat.Prime 741833 := by row_prime
  have h3537659 : Nat.Prime 3537659 := by row_prime
  have h3583829 : Nat.Prime 3583829 := by row_prime
  have h3638507 : Nat.Prime 3638507 := by row_prime
  have h3638513 : Nat.Prime 3638513 := by row_prime
  have h3684677 : Nat.Prime 3684677 := by row_prime
  have h3684679 : Nat.Prime 3684679 := by row_prime
  have h3684683 : Nat.Prime 3684683 := by row_prime
  have h3709157 : Nat.Prime 3709157 := by row_prime
  have h3709163 : Nat.Prime 3709163 := by row_prime
  have h4005959 : Nat.Prime 4005959 := by row_prime
  refine ⟨?_, ?_, ?_⟩
  · apply certify (p := 3583829) [3583829, 641, 5591, 3638507, 7, 519787, 3638513, 5, 727703] (by decide)
    · exact with_two h3583829 h641 h5591 (by decide)
    · exact with_two h3638507 h7 h519787 (by decide)
    · exact with_two h3638513 h5 h727703 (by decide)
    · decide
    · decide
    · decide
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
  · apply certify (p := 3537659) [3537659, 89, 39749, 3684677, 3684679, 3684683, 5, 736937] (by decide)
    · exact with_two h3537659 h89 h39749 (by decide)
    · exact with_one h3684677 h3684679
    · exact with_two h3684683 h5 h736937 (by decide)
    · decide
    · decide
    · decide
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
  · apply certify (p := 4005959) [4005959, 127, 31543, 3709157, 223, 16633, 3709163, 5, 741833] (by decide)
    · exact with_two h4005959 h127 h31543 (by decide)
    · exact with_two h3709157 h223 h16633 (by decide)
    · exact with_two h3709163 h5 h741833 (by decide)
    · decide
    · decide
    · decide
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption

#print axioms three_boundary_rows

end Chen39FiniteCenteredCoverage
