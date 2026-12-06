import ChenRightWindowLogTwo

/-!
The finite shift from left primes to actual target sums also allows the right
summand to grow with the modulus.
-/

namespace ChenGrowingShift

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open scoped Classical Topology
open private ChenRightWindowLogTwo.Fixed.card_le_hits_add_q from ChenRightWindowLogTwo

private theorem shift_margin (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) →
      2 * (d : ℝ) ≤ C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hC)] with X hX hsmall
  intro d hd hdx
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdCube : (d : ℝ) ^ 3 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hdR.le hdx _
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hsquare : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hx]; norm_num
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hdR) (sq_pos_of_pos (scale_log_pos X)))).mpr
  have hprod := mul_le_mul hdCube hsmall (sq_nonneg _) (Real.rpow_nonneg hx.le _)
  calc
    _ = 2 * ((d : ℝ) ^ 3 * scaleLog X ^ 2) := by ring
    _ ≤ 2 * ((X : ℝ) ^ (1 / 2 : ℝ) * (C / 2 * (X : ℝ) ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by rw [mul_left_comm ((X : ℝ) ^ (1 / 2 : ℝ)), hsquare]; ring

/-- All constants, including the lower scale, are uniform in the genuine right endpoint q. -/
theorem growing_right_hits :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → q ≤ d → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, K, ht, htCap, hK, X₁, hLeft⟩ := ChenRightWindowLogTwo.UniformLeft.right_chens_log_two_uniform
  refine ⟨θ, K / 2, ht, htCap, half_pos hK, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop 1, shift_margin K hK] with X hX hOne hmargin
  intro d a q hd h6d hdx ha ha6 hc hqd hq6 hq hq'
  have hOneR : 1 ≤ (X : ℝ) := by exact_mod_cast hOne
  have hm := hmargin d hd (hdx.trans (Real.rpow_le_rpow_of_exponent_le hOneR (by linarith : θ ≤ 1 / 6)))
  have hstart := hLeft X hX d a hd h6d hdx ha ha6 hc
  have htail : ((Progressions.rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenRightWindowLogTwo.Fixed.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hqR := (Nat.cast_le (α := ℝ)).mpr hqd
  rw [show (K / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) =
      (K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hm, hstart, htail, hqR]

end ChenGrowingShift
