import ChenNearRightAbundance
import ChenNearRowDensity
import ChenRightWindowLogTwo

/-! A fixed logarithmic sieve cutoff for arbitrarily small losses in the
exponent counting actual Chen summands in the original 39ed window. -/

namespace ChenNearRightUniformCut

open Finset Filter ChenNearRightRows ChenNearRightMultiplicity ChenNearRowCRT
open ChenQuantitativeBox39
open scoped Classical
open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.window_in_box
  ChenPowerRows.scale_tendsto ChenPowerRows.polynomial_rows_fit from ChenPowerRows
open private ChenNearRightAbundance.scale_threshold ChenNearRightAbundance.row_union_bound
  from ChenNearRightAbundance

private theorem modulus_le (z : ℕ) : rowModulus z ≤ 150 * primorial z := by
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd (primorial_pos z)
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset (largePrimes z) z.primesLE id (filter_subset ..)

private theorem fiber_contains_witnesses {X z n b : ℕ} (hn : n % 6 = 4)
    (hb : b ∈ rightRows z n) :
    witnesses (ChenPowerRows.scale X) n (rowModulus z) b ((n + rowModulus z - b) % rowModulus z) ⊆
      ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b := by
  obtain ⟨_, hEnd⟩ := rightRow_certificate hn hb
  intro q hq
  obtain ⟨hR, hBlock, hpBlock, hqChen, hpChen, hqb, _⟩ := mem_filter.mp hq
  obtain ⟨hSix, hSixRough, hEightRough⟩ := hEnd q hqb
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hR, ⟨hpChen.1, hpChen.2⟩,
    ⟨hqChen.1, hqChen.2⟩, hSix, ?_⟩, hBlock, hpBlock⟩, hqb⟩
  intro ℓ hPrime hCut
  exact ⟨avoids_prime_cut hSixRough hPrime hCut, avoids_prime_cut hEightRough hPrime hCut⟩

/-- Both constants are independent of the requested exponent loss. -/
theorem fixed_cut_almost_linear :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (((ChenPowerRows.window X).filter fun n =>
          ((ChenNearRightAbundance.centralNear X (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
            16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ₁, hBoxes⟩ := box_few_witnesses
  obtain ⟨A, hA, hFibers⟩ := ChenNearRowDensity.card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, κ, hc, hκ, by linarith, ?_⟩
  intro ε hε
  let e := min (ε / 4) (1 / 4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1 := (min_le_right ..).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hεsplit : e + 0 ≤ ε / 2 / 2 := by linarith only [show e ≤ ε / 4 from min_le_left ..]
  have hLarge := ((tendsto_rpow_atTop (show 0 < ε / 2 / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 6
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit, hLarge,
    ChenRightWindowLogTwo.eventually_scale_log_pow_le 6 (half_pos hε) hA,
    ChenPowerRows.scale_tendsto.eventually (hBoxes e he)] with X hX hFitX hSix hLogX hRaw
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := (N : ℝ) ^ (1 - e) / 2
  let bad := fun a b : ℕ => fewTargets N D a b e
  let E := (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2)
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast modulus_le z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX (min_le_right ..) hdX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hZX : (z : ℝ) ≤ X := calc
    (z : ℝ) ≤ (primorial z : ℝ) := Nat.cast_le.mpr le_primorial_self
    _ ≤ 150 * (primorial z : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (primorial z)]
    _ ≤ (X : ℝ) ^ θ := hFitX
    _ ≤ X := (Real.rpow_le_rpow_of_exponent_le hx₁ ((min_le_right ..).trans
      (by norm_num : (1 / 64 : ℝ) ≤ 1))).trans_eq (Real.rpow_one _)
  have hLogPos : 0 < Real.log ((z : ℝ) + 2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hLog : Real.log ((z : ℝ) + 2) ≤ ChenRightWindowLogTwo.scaleLog X := by
    have hMul : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by norm_num
    have hUpper := Real.log_le_log (by positivity : 0 < (z : ℝ) + 2)
      (show (z : ℝ) + 2 ≤ ((3 * X : ℕ) : ℝ) + 1 by rw [hMul]; linarith only [hx₁, hZX])
    unfold ChenRightWindowLogTwo.scaleLog
    linarith only [hUpper]
  have hDen := (pow_le_pow_left₀ hLogPos.le hLog 6).trans hLogX
  have hT : (X : ℝ) ^ (1 - ε / 2) ≤ T := by
    have hOne : ((1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (0 : ℝ) := by simp
    simpa only [Nat.cast_one, mul_one] using
      ChenNearRightAbundance.scale_threshold hX (le_refl 1) he.le he₁ hεsplit hOne hSix
  have hFinal : (X : ℝ) ^ (1 - ε) ≤ A * T / (Real.log ((z : ℝ) + 2)) ^ 6 := by
    apply (le_div_iff₀ (pow_pos hLogPos 6)).mpr
    calc
      _ ≤ (X : ℝ) ^ (1 - ε) * (A * (X : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hDen (Real.rpow_nonneg hx.le _)
      _ = A * (X : ℝ) ^ (1 - ε / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hx]
        congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hA.le
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((ChenNearRightAbundance.centralNear X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) ⊆ E := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    by_contra hOutside
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    have hInFiber (b : ℕ) (hb : b ∈ rightRows z n) :
        T / (D : ℝ) ≤ ((ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b).card : ℝ) := by
      let a := (n + D - b) % D
      obtain ⟨⟨ha, hbD, hCompat, hSum⟩, _⟩ := rightRow_certificate hn₆ hb
      have hcop : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCompat
      have hNot : n ∉ bad b a := fun h => hOutside (mem_biUnion.mpr ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbD, mem_range.mpr ha⟩, hcop⟩, h⟩)
      have hCount : (N : ℝ) ^ (1 - e) / (2 * (D : ℝ)) ≤ ((witnesses N n D b a).card : ℝ) := by
        by_contra! h
        exact hNot (mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a b) ▸ hSum, h⟩)
      have hSame : T / (D : ℝ) = (N : ℝ) ^ (1 - e) / (2 * (D : ℝ)) := by dsimp [T]; ring
      rw [hSame]
      exact hCount.trans (Nat.cast_le.mpr (card_le_card (fiber_contains_witnesses (X := X) hn₆ hb)))
    exact (not_lt_of_ge (hFinal.trans (hFibers z n _ T (by dsimp [T]; positivity) hInFiber))) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ (min_le_left ..) hdX bad
      (fun a b ha hb hcop => hRaw D a b hD hdN ha hb hcop))

end ChenNearRightUniformCut
