import Mathlib

namespace Chen39ThreeRoughCoordinates

/-- The three-dimensional cutoff from the actual-size sample leaves room
    both below the modulus level and above the requested roughness. -/
theorem franze_cutoff : (3 / 40 : ℚ) * (6520 / 1000) < 492 / 1000 ∧
    (494 / 1000 : ℚ) + 1 / 1000 < 496 / 1000 ∧
    (1 : ℚ) < 14 * (3 / 40) := by
  norm_num

theorem central_band_budget :
    5 * (2 : ℚ) ^ 39 * (1 / 10 ^ 7) ^ 2 < 1 / 32 := by
  norm_num

/-- Two axes of rank at most five and a third of rank at most six leave
    at most half a middle antichain on either side of the square root. -/
theorem sixteen_factor_band_budget :
    5 * (Nat.choose 16 8 : ℚ) / (2 * 1024 ^ 2) < 1 / 32 := by
  have h : Nat.choose 16 8 = 12870 := by norm_num [Nat.choose]
  rw [h]
  norm_num

theorem three_tail_budget :
    (576 / 100000 : ℚ) < 132055041 / 1000000000 -
      (3 / 2) * (14 / 10) * (55419 / 1000000 + 4719 / 1000000) := by
  norm_num

theorem marked_rank_caps (s : ℝ) (hs : s < 11 / 2) :
    s + 100 / 41 < 8 ∧ s + 200 / 41 < 11 ∧ s + 300 / 41 < 13 := by
  constructor
  · linarith
  constructor <;> linarith

theorem marked_rank_net :
    (2056 / 100000 : ℚ) <
      990668039 / 1000000000 - (5335571813 / 1000000000) / (11 / 2) := by
  norm_num

/-- In a one-prime universe, including a shared prime in the auxiliary
    divisor sum adds this extra square to the conditional second moment. -/
theorem one_prime_overlap (g r : ℝ) (hg : g ≠ 1) :
    g * (((1 + g * r) - (-(1 - g) * r)) ^ 2 +
      g / (1 - g) * (-(1 - g) * r) ^ 2) - g * (1 + r) ^ 2 =
      g ^ 2 * (1 - g) * r ^ 2 := by
  have hn : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
  field_simp [hn]
  ring

theorem physical_eleven_overlap :
    (3 / 8 : ℚ) ^ 2 * (1 - 3 / 8) * (-1) ^ 2 = 45 / 512 := by
  norm_num

end Chen39ThreeRoughCoordinates

#print axioms Chen39ThreeRoughCoordinates.franze_cutoff
#print axioms Chen39ThreeRoughCoordinates.central_band_budget
#print axioms Chen39ThreeRoughCoordinates.sixteen_factor_band_budget
#print axioms Chen39ThreeRoughCoordinates.three_tail_budget
#print axioms Chen39ThreeRoughCoordinates.marked_rank_caps
#print axioms Chen39ThreeRoughCoordinates.marked_rank_net
#print axioms Chen39ThreeRoughCoordinates.one_prime_overlap
#print axioms Chen39ThreeRoughCoordinates.physical_eleven_overlap
