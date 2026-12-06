import ChenLeastGrowing
import Chen39SparseLogBound
import Chen39SparseInversion

/-! The growing range for least genuine right endpoints after the four-root upper sieve. -/

namespace ChenLeastGrowing

open Filter ChenSquareSample ChenRightWindowLogTwo ChenLeastRightEndpoint ChenLeastSparse
open scoped Topology

noncomputable def fourRootRightLimit (c : ℝ) (X : ℕ) : ℝ :=
  c * Real.log (X : ℝ) * (Real.log (Real.log (X : ℝ))) ^ 3 /
    (1 + Real.log (Real.log (Real.log (X : ℝ)))) ^ 2

theorem sparse_modulus_fits_four_root_range (b : ℝ) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ,
      q % 6 = 5 → (q : ℝ) ≤ fourRootRightLimit c X → (sparseModulus q : ℝ) ≤ (X : ℝ) ^ b := by
  obtain ⟨K, hK, hCost⟩ := Chen39SparseLogBound.sparse_modulus_log_le
  obtain ⟨c, hc, T, hInverse⟩ := Chen39SparseInversion.sparse_inversion K b hK hb
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℕ)] with X hX hOne
  intro q hq hRange
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDpos : 0 < (sparseModulus q : ℝ) := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  have hLog := (hCost q hq).trans (hInverse X hX q hq hRange)
  apply (Real.log_le_log_iff hDpos (Real.rpow_pos_of_pos hXpos b)).mp
  rw [Real.log_rpow hXpos]
  exact hLog

/-- Each qualifying right endpoint in the four-root range is the least genuine right
    endpoint of at least `X^(1-ε)` targets in the original window. -/
theorem least_right_almost_linear_four_root (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ fourRootRightLimit c X → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      (X : ℝ) ^ (1 - ε) ≤ ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, A, hθ, _, hA, T, hCount⟩ := least_right_sparse
  let b := min θ (ε / 4)
  have hb : 0 < b := lt_min hθ (by positivity)
  have hbθ : b ≤ θ := min_le_left _ _
  have hGap : 0 < ε - 2 * b := by linarith only [min_le_right θ (ε / 4), hε]
  obtain ⟨c, hc, hFits⟩ := sparse_modulus_fits_four_root_range b hb
  refine ⟨c, hc, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (1 : ℕ), hFits,
    eventually_scale_log_pow_le 2 hGap hA] with X hX hOne hFit hLog
  intro q hRange hq hPrime hSix
  have hxOne : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hOne
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hxOne
  have hd : (sparseModulus q : ℝ) ≤ (X : ℝ) ^ b := hFit q hq hRange
  have hdθ := hd.trans (Real.rpow_le_rpow_of_exponent_le hxOne hbθ)
  have hdPos : 0 < (sparseModulus q : ℝ) := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  have hSq : (sparseModulus q : ℝ) ^ 2 ≤ (X : ℝ) ^ (b * 2) := by
    simpa using (pow_le_pow_left₀ hdPos.le hd 2).trans_eq (Real.rpow_mul_natCast hx.le b 2).symm
  refine le_trans ?_ (hCount X hX q hdθ hq hPrime hSix)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hdPos) (sq_pos_of_pos (scale_log_pos X)))).mpr
  calc
    (X : ℝ) ^ (1 - ε) * ((sparseModulus q : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        (X : ℝ) ^ (1 - ε) * ((X : ℝ) ^ (b * 2) * (A * (X : ℝ) ^ (ε - 2 * b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSq hLog (sq_nonneg _) (by positivity)) (by positivity)
    _ = A * ((X : ℝ) ^ (1 - ε) * (X : ℝ) ^ (b * 2) * (X : ℝ) ^ (ε - 2 * b)) := by ring
    _ = A * X := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf; simp

#print axioms sparse_modulus_fits_four_root_range
#print axioms least_right_almost_linear_four_root

end ChenLeastGrowing
