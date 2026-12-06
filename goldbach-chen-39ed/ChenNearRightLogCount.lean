import ChenNearRightUniformCut
import ChenLogQuantitativeBox39

/-! Count distinct genuine Chen summands after imposing the two additional
sieve conditions in the original 39ed right half-window. -/

namespace ChenNearRightLogCount

open Finset Filter ChenNearRightRows ChenNearRowCRT ChenQuantitativeBox39
open ChenLogQuantitativeBox39
open scoped Classical
open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.window_in_box
  ChenPowerRows.scale_tendsto ChenPowerRows.polynomial_rows_fit from ChenPowerRows
open private ChenNearRightAbundance.row_union_bound from ChenNearRightAbundance
open private ChenNearRightUniformCut.modulus_le ChenNearRightUniformCut.fiber_contains_witnesses
  from ChenNearRightUniformCut

private theorem scale_log_mono {M X : ℕ} (h : M ≤ X) :
    Chen39NextPositive.scaleLog M ≤ Chen39NextPositive.scaleLog X := by
  unfold Chen39NextPositive.scaleLog
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h)) 1

/-- Almost every target admits many distinct actual Chen pairs with both
additional sifted shifts. All constants and both logarithmic scales are uniform. -/
theorem near_pairs_logarithmic :
    ∃ c K δ : ℝ, 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let z := sieveCut c X
      (((ChenPowerRows.window X).filter fun n =>
        ((ChenNearRightAbundance.centralNear X z n).card : ℝ) <
          K * X / ((1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, C, hκ, hκ₁, hC, hBoxes⟩ := box_few_log_witnesses
  obtain ⟨A, hA, hFibers⟩ := ChenNearRowDensity.card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, A * C / 3, κ, hc, by positivity, hκ, by linarith, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit,
    ChenPowerRows.scale_tendsto.eventually hBoxes] with X hX hFitX hRaw
  dsimp only
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := C * (N : ℝ) / Chen39NextPositive.scaleLog N ^ 4
  let bad := fun a b : ℕ => logFewTargets N D a b C
  let E := (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2)
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast ChenNearRightUniformCut.modulus_le z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX (min_le_right ..) hdX
  have hNX : N ≤ X := by dsimp [N, ChenPowerRows.scale]; omega
  have hXN : (X : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show X ≤ 3 * N by dsimp [N, ChenPowerRows.scale]; omega)
  have hLogZ : 0 < Real.log ((z : ℝ) + 2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hPower := pow_le_pow_left₀ (Chen39NextPositive.scale_log_pos N).le (scale_log_mono hNX) 4
  have hT : C * (X : ℝ) / (3 * Chen39NextPositive.scaleLog X ^ 4) ≤ T := by
    have hNumer : C * X / 3 ≤ C * N := by linarith only [mul_le_mul_of_nonneg_left hXN hC.le]
    calc
      _ = (C * X / 3) / Chen39NextPositive.scaleLog X ^ 4 := by ring
      _ ≤ (C * N) / Chen39NextPositive.scaleLog N ^ 4 :=
        div_le_div₀ (mul_nonneg hC.le (Nat.cast_nonneg N)) hNumer
          (pow_pos (Chen39NextPositive.scale_log_pos N) 4) hPower
  have hGoal : (A * C / 3) * X / (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6) ≤
      A * T / Real.log ((z : ℝ) + 2) ^ 6 := by
    calc
      _ = A * (C * (X : ℝ) / (3 * Chen39NextPositive.scaleLog X ^ 4)) / Real.log ((z : ℝ) + 2) ^ 6 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hA.le) (pow_pos hLogZ 6).le
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((ChenNearRightAbundance.centralNear X z n).card : ℝ) <
        (A * C / 3) * X / (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)) ⊆ E := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    by_contra hOutside
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    have hInFiber (b : ℕ) (hb : b ∈ rightRows z n) : T / (D : ℝ) ≤
        ((ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b).card : ℝ) := by
      let a := (n + D - b) % D
      obtain ⟨⟨ha, hbD, hCompat, hSum⟩, _⟩ := rightRow_certificate hn₆ hb
      have hcop : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCompat
      have hNot : n ∉ bad b a := fun h => hOutside (mem_biUnion.mpr ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbD, mem_range.mpr ha⟩, hcop⟩, h⟩)
      have hCount : C * (N : ℝ) / ((D : ℝ) * Chen39NextPositive.scaleLog N ^ 4) ≤
          ((witnesses N n D b a).card : ℝ) := by
        by_contra! h
        exact hNot (mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a b) ▸ hSum, h⟩)
      have hSame : T / (D : ℝ) = C * (N : ℝ) / ((D : ℝ) * Chen39NextPositive.scaleLog N ^ 4) := by
        dsimp [T]; ring
      rw [hSame]
      exact hCount.trans (Nat.cast_le.mpr (card_le_card (ChenNearRightUniformCut.fiber_contains_witnesses
        (X := X) hn₆ hb)))
    exact (not_lt_of_ge (hGoal.trans (hFibers z n _ T (div_nonneg (mul_nonneg hC.le (Nat.cast_nonneg N))
      (pow_pos (Chen39NextPositive.scale_log_pos N) 4).le) hInFiber))) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ (min_le_left ..) hdX bad
      (fun a b ha hb hcop => hRaw D a b hD hdN ha hb hcop))

end ChenNearRightLogCount
