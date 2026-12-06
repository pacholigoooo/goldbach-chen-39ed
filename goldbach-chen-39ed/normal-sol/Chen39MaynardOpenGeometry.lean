import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Chen39MaynardOpenGeometry

/-- Strict inclusion of actual factor exponents `x,y,z` in a Maynard III box.
The separate restriction `0 < δ ∧ δ < 1/1000` is part of the analytic theorem. -/
def OpenBox (δ x y z : ℝ) : Prop :=
  ∃ b c : ℝ, 40 * δ < b ∧ b < 1 / 20 - 7 * δ ∧
    1 / 10 + 12 * δ - b < c ∧ c < 1 / 10 - 4 * δ - (3 / 5) * b ∧
    x < 1 / 2 + δ - b - c ∧ y < b ∧ z < c

theorem open_box_iff (δ x y z : ℝ) :
    OpenBox δ x y z ↔ x < 2 / 5 - 11 * δ ∧
      max y (40 * δ) < min (1 / 20 - 7 * δ)
        (min ((5 / 3) * (1 / 10 - 4 * δ - z)) (1 / 2 + δ - x - z)) := by
  constructor
  · rintro ⟨b, c, hbLower, hbUpper, hcLower, hcUpper, hx, hy, hz⟩
    exact ⟨by linarith, (max_lt hy hbLower).trans
      (lt_min hbUpper (lt_min (by linarith) (by linarith)))⟩
  · rintro ⟨hx, hGap⟩
    let lo := max y (40 * δ)
    let hi := min (1 / 20 - 7 * δ)
      (min ((5 / 3) * (1 / 10 - 4 * δ - z)) (1 / 2 + δ - x - z))
    let b := (lo + hi) / 2
    have hLo : lo < b := by dsimp only [b]; change lo < hi at hGap; linarith
    have hHi : b < hi := by dsimp only [b]; change lo < hi at hGap; linarith
    have hy : y < b := (le_max_left y (40 * δ)).trans_lt hLo
    have hbLower : 40 * δ < b := (le_max_right y (40 * δ)).trans_lt hLo
    have hbUpper : b < 1 / 20 - 7 * δ := (lt_min_iff.mp hHi).1
    obtain ⟨hbZ, hbXZ⟩ := lt_min_iff.mp (lt_min_iff.mp hHi).2
    let cLo := max z (1 / 10 + 12 * δ - b)
    let cHi := min (1 / 10 - 4 * δ - (3 / 5) * b) (1 / 2 + δ - x - b)
    have hC : cLo < cHi := by
      dsimp only [cLo, cHi]
      exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    let c := (cLo + cHi) / 2
    have hcLo : cLo < c := by dsimp only [c]; linarith
    have hcHi : c < cHi := by dsimp only [c]; linarith
    obtain ⟨hcUpper, hcX⟩ := lt_min_iff.mp hcHi
    exact ⟨b, c, hbLower, hbUpper,
      (le_max_right z (1 / 10 + 12 * δ - b)).trans_lt hcLo,
      hcUpper, by linarith, hy, (le_max_left z (1 / 10 + 12 * δ - b)).trans_lt hcLo⟩

/-- Above the square root, none of the three factor groups can be of small size.
The first group's exponent may include a fixed wheel modulus. -/
theorem groups_above_square_root {δ x y z : ℝ} (h : OpenBox δ x y z)
    (hTotal : 1 / 2 < x + y + z) :
    19 / 50 + (34 / 5) * δ < x ∧ 39 * δ < y ∧ 1 / 20 + 18 * δ < z := by
  obtain ⟨b, c, hbLower, hbUpper, hcLower, hcUpper, hx, hy, hz⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

theorem extremal_cell_maynard_parameters :
    (0 : ℝ) < 50 / 1000000 ∧ (50 : ℝ) / 1000000 < 1 / 1000 ∧
    (40 : ℝ) * (50 / 1000000) < 49550 / 1000000 ∧
    (49550 : ℝ) / 1000000 < 1 / 20 - 7 * (50 / 1000000) ∧
    (1 : ℝ) / 10 + 12 * (50 / 1000000) - 49550 / 1000000 < 57050 / 1000000 ∧
    (57050 : ℝ) / 1000000 < 1 / 10 - 4 * (50 / 1000000) - (3 / 5) * (49550 / 1000000) ∧
    (393450 : ℝ) / 1000000 = 1 / 2 + 50 / 1000000 - 49550 / 1000000 - 57050 / 1000000 := by
  norm_num

/-- Factor count in the extremal cell. All exponents are in millionths.
`k` counts the factors other than the chosen smallest and largest primes. -/
theorem extremal_cell_factor_count {s p l e : ℝ} {k : ℕ}
    (hsLower : 500007 ≤ s) (hsUpper : s ≤ 500014)
    (hpLower : 49537 ≤ p) (hpUpper : p ≤ 49543)
    (hlLower : 57037 ≤ l) (hlUpper : l ≤ 57043)
    (he : s = e + p + l) (hkLower : (k : ℝ) * p ≤ e) (hkUpper : e ≤ (k : ℝ) * l) :
    393421 ≤ e ∧ e ≤ 393440 ∧ k = 7 := by
  have heLower : 393421 ≤ e := by linarith
  have heUpper : e ≤ 393440 := by linarith
  refine ⟨heLower, heUpper, ?_⟩
  suffices h : 7 ≤ k ∧ k ≤ 7 by omega
  constructor
  · by_contra! hk
    have hK : k ≤ 6 := by omega
    have hK' : (k : ℝ) ≤ 6 := by exact_mod_cast hK
    have hProd : (k : ℝ) * l ≤ 6 * l := mul_le_mul_of_nonneg_right hK' (by linarith)
    linarith
  · by_contra! hk
    have hK : 8 ≤ k := by omega
    have hK' : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK
    have hProd : 8 * p ≤ (k : ℝ) * p := mul_le_mul_of_nonneg_right hK' (by linarith)
    linarith

#print axioms open_box_iff
#print axioms groups_above_square_root
#print axioms extremal_cell_maynard_parameters
#print axioms extremal_cell_factor_count

end Chen39MaynardOpenGeometry
