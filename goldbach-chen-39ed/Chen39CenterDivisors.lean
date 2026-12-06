import Mathlib

namespace Chen39CenterDivisors

private noncomputable def centerPoly (a b x : ℝ) : ℝ :=
  x ^ 2 + (2 * a * b / (a + b) ^ 2 - 1) * x

/-- Folding the tuned quadratic gives a unit leading term for either
    Möbius sign and a zero at the smaller true prime in the even case. -/
theorem folded_center_weights {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    let S := a + b
    let y := z / S
    S ^ 2 / (2 * a * b) * (centerPoly a b (1 - y) + centerPoly a b y) =
        (1 - z / a) * (1 - z / b) ∧
      S ^ 2 / (2 * a * b) * (centerPoly a b (1 - y) - centerPoly a b y) =
        1 - 2 * z / S := by
  have hS := (add_pos ha hb).ne'
  dsimp [centerPoly]
  constructor <;> field_simp [ha.ne', hb.ne', hS] <;> ring

/-- A divisor below the midpoint gives a second, usually much smaller,
    integer on which the four affine factors can be sieved. -/
theorem center_divisibility {q d h : ℤ} (hq : q = d + h - 3)
    (hd : d ∣ q * (q + 6)) : d ∣ h ^ 2 - 9 := by
  obtain ⟨k, hk⟩ := hd
  rw [hq] at hk
  refine ⟨k - (d + 2 * h), ?_⟩
  nlinarith only [hk]

theorem four_affine_factors {q d h k : ℤ} (hq : q = d + h - 3)
    (hk : k * d = h ^ 2 - 9) :
    k * q = (h - 3) * (h + 3 + k) ∧
      k * (q + 6) = (h + 3) * (h - 3 + k) := by
  rw [hq]
  constructor <;> nlinarith only [hk]

theorem empty_center_gap {d h : ℤ} (hh : 4 ≤ h) (hsize : h ^ 2 - 9 < d)
    (hd : d ∣ h ^ 2 - 9) : False := by
  have hpos : 0 < h ^ 2 - 9 := by nlinarith [sq_nonneg (h - 4)]
  exact (not_le_of_gt hsize) (Int.le_of_dvd hpos hd)

/-- An absolute error less than a quarter detects whether the true
    integer count is positive, including targets having count zero. -/
theorem quarter_threshold {r : ℕ} {x : ℝ} (h : |x - (r : ℝ)| < 1 / 4) :
    0 < r ↔ (1 / 2 : ℝ) < x := by
  rw [abs_lt] at h
  constructor
  · intro hr
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  · intro hx
    by_contra! hr
    have hz : r = 0 := by omega
    simp [hz] at h
    linarith

#print axioms folded_center_weights
#print axioms center_divisibility
#print axioms four_affine_factors
#print axioms empty_center_gap
#print axioms quarter_threshold

end Chen39CenterDivisors
