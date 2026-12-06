import Mathlib

namespace Chen39FirstLargeRight

local macro "check_prime" : tactic => `(tactic| primality (cert := .witnesses [
  .lucas {root := 13, primeFactors := [2, 50109144869446319]},
  .lucas {root := 13, primeFactors := [2, 17, 149, 273253, 36198191]},
  .lucas {root := 3, primeFactors := [2, 3, 5, 613, 175793804029]},
  .lucas {root := 10, primeFactors := [2, 3, 4363, 1119221]},
  .lucas {root := 7, primeFactors := [2, 5, 7, 181, 2857]},
  .lucas {root := 2, primeFactors := [2, 5, 107, 523]},
  .lucas {root := 3, primeFactors := [2, 13, 5333]},
  .lucas {root := 2, primeFactors := [2, 67, 4139]},
  .lucas {root := 11, primeFactors := [2, 3, 7, 3253]},
  .lucas {root := 10, primeFactors := [2, 37, 1499]},
  .lucas {root := 7, primeFactors := [2, 3, 5, 7, 139]},
  .lucas {root := 2, primeFactors := [2, 31, 43]},
  .lucas {root := 2, primeFactors := [2, 3, 727]},
  .lucas {root := 2, primeFactors := [2, 2069]},
  .lucas {root := 2, primeFactors := [2, 3, 271]},
  .lucas {root := 11, primeFactors := [2, 3, 7, 17]},
  .lucas {root := 2, primeFactors := [2, 11, 47]},
  .lucas {root := 2, primeFactors := [2, 7, 107]}]))

private def chen (p : ℕ) := p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

private theorem chen_of_two {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (h : p + 2 = a * b) : chen p := by
  refine ⟨hp, ?_⟩
  rw [h, (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq]
  simp [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
theorem genuine_representation :
    100218289738892639 + 554627 = (100218289739447266 : ℕ) ∧
    100218289739447266 % 1050 = (16 : ℕ) ∧
    chen 100218289738892639 ∧ chen 554627 ∧ chen (554627 + 6) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · exact chen_of_two (a := 31) (b := 3232848056093311)
      (by check_prime) (by check_prime) (by check_prime) (by decide)
  · exact chen_of_two (a := 19) (b := 29191)
      (by check_prime) (by check_prime) (by check_prime) (by decide)
  · exact chen_of_two (a := 5) (b := 110927)
      (by check_prime) (by check_prime) (by check_prime) (by decide)

#print axioms genuine_representation

end Chen39FirstLargeRight
