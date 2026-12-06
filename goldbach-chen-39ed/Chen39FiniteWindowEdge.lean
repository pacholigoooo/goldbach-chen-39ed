import Chen39PhysicalCoverWitness

namespace Chen39FiniteWindowEdge

open Sol39Chen
open private Chen39PhysicalCoverWitness.from_factors from Chen39PhysicalCoverWitness

local macro "edge_prime" : tactic => `(tactic| primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 11, 385039] },
    .lucas { root := 2, primeFactors := [2, 4162901] },
    .lucas { root := 2, primeFactors := [2, 73, 28513] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 19, 313] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 19, 313] },
    .lucas { root := 2, primeFactors := [2, 3, 23, 37, 79] },
    .lucas { root := 3, primeFactors := [2, 3, 21391] },
    .lucas { root := 5, primeFactors := [2, 3, 421] },
    .lucas { root := 5, primeFactors := [2, 3, 11] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 31] }
  ]))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- At scale 10^7 the right endpoint here lies below the optional analytic
    interval. The three original Chen conditions hold with multiplicity. -/
theorem unrestricted_witness :
    let X : ℕ := 10000000
    let n : ℕ := 16796656
    let p : ℕ := 8470859
    let q : ℕ := 8325797
    X + X/2 < n ∧ n ≤ 2*X ∧ n%6 = 4 ∧ p+q = n ∧ q < 5*X/6 ∧
      ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧ HasRepresentation n := by
  intro X n p q
  have hp : ChenPrime 8470859 := Chen39PhysicalCoverWitness.from_factors (a := 7) (b := 1210123)
    (by edge_prime) (by edge_prime) (by edge_prime) (by decide)
  have hq : ChenPrime 8325797 := Chen39PhysicalCoverWitness.from_factors (a := 103) (b := 80833)
    (by edge_prime) (by edge_prime) (by edge_prime) (by decide)
  have ht : ChenPrime 8325803 := Chen39PhysicalCoverWitness.from_factors (a := 5) (b := 1665161)
    (by edge_prime) (by edge_prime) (by edge_prime) (by decide)
  have ht' : ChenPrime (q+6) := by
    rw [show q+6 = 8325803 by decide]
    exact ht
  have rep : HasRepresentation n := by
    refine ⟨p, Finset.mem_range.mpr (by decide), hp, ?_⟩
    rw [show n-p = q by decide]
    exact ⟨hq, ht'⟩
  exact ⟨by decide, by decide, by decide, by decide, by decide, hp, hq, ht', rep⟩

#print axioms unrestricted_witness

end Chen39FiniteWindowEdge
