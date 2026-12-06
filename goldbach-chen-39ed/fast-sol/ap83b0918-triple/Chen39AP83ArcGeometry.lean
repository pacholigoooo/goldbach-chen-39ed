import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Chen39AP83ArcGeometry

/-- Integer numerators allow arbitrary lifts of the two torus centers. -/
theorem add_close_to_rationals {s t W : ℝ} {a b : ℤ} {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) (hs : |s - (a : ℝ) / (d : ℝ)| ≤ W)
    (ht : |t - (b : ℝ) / (e : ℝ)| ≤ W) :
    |s + t - ((a * (e : ℤ) + b * (d : ℤ) : ℤ) : ℝ) / (d * e : ℕ)| ≤ 2 * W := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have h : ((a * (e : ℤ) + b * (d : ℤ) : ℤ) : ℝ) / (d * e : ℕ) =
      (a : ℝ) / d + (b : ℝ) / e := by
    push_cast
    field_simp [hd', he']
  rw [h, show s + t - ((a : ℝ) / d + (b : ℝ) / e) =
      (s - (a : ℝ) / d) + (t - (b : ℝ) / e) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hs, ht])

theorem rational_gap {a b : ℤ} {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (hne : a * (e : ℤ) ≠ b * (d : ℤ)) :
    1 / ((d : ℝ) * (e : ℝ)) ≤ |(a : ℝ) / d - (b : ℝ) / e| := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hden : 0 < (d : ℝ) * (e : ℝ) := mul_pos hd' he'
  have hEq : (a : ℝ) / d - (b : ℝ) / e =
      ((a : ℝ) * (e : ℝ) - (b : ℝ) * (d : ℝ)) / ((d : ℝ) * (e : ℝ)) := by
    field_simp [hd'.ne', he'.ne']
  rw [hEq, abs_div, abs_of_pos hden]
  apply (div_le_div_iff_of_pos_right hden).2
  rcases lt_or_gt_of_ne hne with h | h
  · have hi : a * (e : ℤ) + 1 ≤ b * (d : ℤ) := by omega
    have hr : (a : ℝ) * (e : ℝ) + 1 ≤ (b : ℝ) * (d : ℝ) := by exact_mod_cast hi
    rw [abs_of_nonpos (by linarith only [hr])]
    linarith only [hr]
  · have hi : b * (d : ℤ) + 1 ≤ a * (e : ℤ) := by omega
    have hr : (b : ℝ) * (d : ℝ) + 1 ≤ (a : ℝ) * (e : ℝ) := by exact_mod_cast hi
    rw [abs_of_nonneg (by linarith only [hr])]
    linarith only [hr]

/-- The third phase cannot meet a different old arc when its lifted
rational center has denominator at most `P^2`. -/
theorem outside_other_arc {t W : ℝ} {a b : ℤ} {d e P : ℕ}
    (hd : 0 < d) (he : 0 < e) (hdP : d ≤ P^2) (heP : e ≤ P)
    (hne : a * (e : ℤ) ≠ b * (d : ℤ))
    (hsep : 3*W < 1 / (P : ℝ)^3) (hNear : |t - (a : ℝ) / d| ≤ 2*W) :
    W < |t - (b : ℝ) / e| := by
  have hden : 0 < (d : ℝ) * (e : ℝ) := by
    exact mul_pos (by exact_mod_cast hd) (by exact_mod_cast he)
  have hprod : (d : ℝ) * (e : ℝ) ≤ (P : ℝ)^3 := by
    have hdR : (d : ℝ) ≤ (P : ℝ)^2 := by exact_mod_cast hdP
    have heR : (e : ℝ) ≤ (P : ℝ) := by exact_mod_cast heP
    calc
      _ ≤ (P : ℝ)^2 * (P : ℝ) := mul_le_mul hdR heR (Nat.cast_nonneg e) (sq_nonneg _)
      _ = _ := by ring
  have hgap := (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hden hprod).trans
    (rational_gap hd he hne)
  by_contra! hOther
  rw [show (a : ℝ) / d - (b : ℝ) / e =
    - (t - (a : ℝ) / d) + (t - (b : ℝ) / e) by ring] at hgap
  have hsum := abs_add_le (-(t - (a : ℝ) / d)) (t - (b : ℝ) / e)
  rw [abs_neg] at hsum
  linarith only [hgap, hsum, hNear, hOther, hsep]

#print axioms add_close_to_rationals
#print axioms rational_gap
#print axioms outside_other_arc

end Chen39AP83ArcGeometry
