import ChenNearRightLogCount
import ChenRoughQuantitativeBox39

/-!
The union over rows follows `ChenNearRightLogCount`. Each row uses the
rough genuine witnesses of `ChenRoughQuantitativeBox39` so the four
original forms retain the power cutoff on the same witness.
-/

namespace ChenNearRightRoughLogCount

open Finset Filter ChenNearRightRows ChenNearRowCRT
open ChenSquareSample.BrunCut ChenRoughQuantitativeBox39
open scoped Classical

open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.window_in_box
  ChenPowerRows.scale_tendsto ChenPowerRows.polynomial_rows_fit from ChenPowerRows
open private ChenNearRightAbundance.row_union_bound from ChenNearRightAbundance
open private ChenNearRightUniformCut.modulus_le ChenNearRightUniformCut.fiber_contains_witnesses
  from ChenNearRightUniformCut
open private ChenNearRightLogCount.scale_log_mono from ChenNearRightLogCount

/-- Right witnesses in the central box with all four anchor forms power-rough. -/
noncomputable def centralNearAnchored (X z n : ℕ) (β : ℝ) : Finset ℕ :=
  (ChenNearRightAbundance.centralNear X z n).filter (fun q =>
    Clean (roughCutoff (3 * X / 5) β) q ∧ Clean (roughCutoff (3 * X / 5) β) (q + 2) ∧
    Clean (roughCutoff (3 * X / 5) β) (n - q) ∧ Clean (roughCutoff (3 * X / 5) β) (n - q + 2))

/-- The four anchor exclusions at the unfloored real cutoff. -/
theorem anchor_prime_exclusions {X z n q ℓ : ℕ} {β : ℝ}
    (hq : q ∈ centralNearAnchored X z n β) (hℓ : ℓ.Prime)
    (hℓX : (ℓ : ℝ) ≤ ((3 * X / 5 : ℕ) : ℝ) ^ β) :
    ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2 := by
  have hcut : ℓ ∈ (roughCutoff (3 * X / 5) β).primesLE :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor hℓX, hℓ⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_filter.mp hq).2
  exact ⟨h₁ ℓ hcut, h₂ ℓ hcut, h₃ ℓ hcut, h₄ ℓ hcut⟩

/-- The logarithmic lower count and the square-tail bound can use the same outer scale. -/
theorem anchor_prime_exclusions_at_X {X z n q ℓ : ℕ} {β : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hq : q ∈ centralNearAnchored X z n β)
    (hℓ : ℓ.Prime) (hℓX : (ℓ : ℝ) ≤ (X : ℝ) ^ (β / 2)) :
    ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2 := by
  have hx₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hx₉ : (9 : ℝ) ≤ X := by exact_mod_cast (show 9 ≤ X by omega)
  have hSqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr hx₉)]
  have hN : (X : ℝ) ≤ 3 * ((3 * X / 5 : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 3 * (3 * X / 5) by omega)
  have hScale : Real.sqrt (X : ℝ) ≤ ((3 * X / 5 : ℕ) : ℝ) := by
    linarith only [hSqrt, hN]
  have hPower : (X : ℝ) ^ (β / 2) ≤ ((3 * X / 5 : ℕ) : ℝ) ^ β := by
    calc
      _ = (Real.sqrt (X : ℝ)) ^ β := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx₀]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow (Real.sqrt_nonneg _) hScale hβ.le
  exact anchor_prime_exclusions hq hℓ (hℓX.trans hPower)

/-- A common normalization for the lower count and a little-o square-tail estimate. -/
theorem logarithmic_denominator_comparison {X : ℕ} {c : ℝ} (hX : 120 ≤ X) (hc : 0 < c) :
    Chen39NextPositive.scaleLog X ^ 4 * Real.log ((sieveCut c X : ℝ) + 2) ^ 6 ≤
      (4 : ℝ) ^ 4 * (1 + Real.log (c + 2)) ^ 6 *
        (Real.log (X : ℝ) ^ 4 * (1 + Real.log (Real.log (X : ℝ))) ^ 6) := by
  let L := Real.log (X : ℝ)
  let G := 1 + Real.log L
  let A := 1 + Real.log (c + 2)
  have hx₃ : (3 : ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
  have hx : 0 < (X : ℝ) := by linarith only [hx₃]
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx).mpr (Real.exp_one_lt_three.le.trans hx₃)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hG : 1 ≤ G := by dsimp only [G]; linarith only [Real.log_nonneg hL]
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hc]))
  have hScale : Chen39NextPositive.scaleLog X ≤ 4 * L := by
    have hCast : ((3 * X : ℕ) : ℝ) + 1 ≤ 4 * (X : ℝ) := by
      push_cast
      linarith only [hx₃]
    have hlog := Real.log_le_log (show 0 < ((3 * X : ℕ) : ℝ) + 1 by positivity) hCast
    rw [Real.log_mul (by norm_num) hx.ne', Real.log_four_eq] at hlog
    unfold Chen39NextPositive.scaleLog
    linarith only [hlog, hL, Real.log_two_lt_d9]
  have hCut : (sieveCut c X : ℝ) ≤ c * L := Nat.floor_le (mul_nonneg hc.le hLpos.le)
  have hCutPos : 0 < (sieveCut c X : ℝ) + 2 := by positivity
  have hlogCut := Real.log_le_log hCutPos (show (sieveCut c X : ℝ) + 2 ≤ (c + 2) * L by
    linarith only [hCut, hL])
  rw [Real.log_mul (show c + 2 ≠ 0 by positivity) hLpos.ne'] at hlogCut
  have hLog : Real.log ((sieveCut c X : ℝ) + 2) ≤ A * G := by
    apply hlogCut.trans
    dsimp only [A, G]
    have h₁ := Real.log_nonneg (show 1 ≤ c + 2 by linarith only [hc])
    have h₂ := Real.log_nonneg hL
    nlinarith only [mul_nonneg h₁ h₂]
  have hLog₀ : 0 ≤ Real.log ((sieveCut c X : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (sieveCut c X)])
  have hs := pow_le_pow_left₀ (Chen39NextPositive.scale_log_pos X).le hScale 4
  have ht := pow_le_pow_left₀ hLog₀ hLog 6
  calc
    _ ≤ (4 * L) ^ 4 * (A * G) ^ 6 :=
      mul_le_mul hs ht (pow_nonneg hLog₀ _) (by positivity)
    _ = _ := by dsimp [L, A, G]; ring

private theorem fiber_contains_rough_witnesses {X z n b : ℕ} {β : ℝ} (hn : n % 6 = 4)
    (hb : b ∈ rightRows z n) :
    roughWitnesses (ChenPowerRows.scale X) n (rowModulus z) b
      ((n + rowModulus z - b) % rowModulus z) β ⊆
      ChenNearRowDensity.rowFiber (centralNearAnchored X z n β) z b := by
  intro q hq
  obtain ⟨hAnchor, hRough⟩ := mem_filter.mp hq
  have hOld := ChenNearRightUniformCut.fiber_contains_witnesses (X := X) hn hb hAnchor
  obtain ⟨hCentral, hRow⟩ := mem_filter.mp hOld
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hCentral, hRough⟩, hRow⟩

/-- Almost every target admits many distinct actual Chen pairs with both
additional sifted shifts and roughness of both adjacent Chen pairs. -/
theorem near_pairs_logarithmic_anchored :
    ∃ β c K δ : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let z := sieveCut c X
      (((ChenPowerRows.window X).filter fun n =>
        ((centralNearAnchored X z n β).card : ℝ) <
          K * X / ((1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨β, κ, C, hβ, hβsmall, hκ, hκ₁, hC, hBoxes⟩ := box_few_rough_log_witnesses
  obtain ⟨A, hA, hFibers⟩ := ChenNearRowDensity.card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨β, c, A * C / 3, κ, hβ, hβsmall, hc, by positivity, hκ, by linarith, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit,
    ChenPowerRows.scale_tendsto.eventually hBoxes] with X hX hFitX hRaw
  dsimp only
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := C * (N : ℝ) / Chen39NextPositive.scaleLog N ^ 4
  let bad := fun a b : ℕ => roughLogFewTargets N D a b β C
  let E := (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2)
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast ChenNearRightUniformCut.modulus_le z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX (min_le_right ..) hdX
  have hNX : N ≤ X := by dsimp [N, ChenPowerRows.scale]; omega
  have hXN : (X : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show X ≤ 3 * N by dsimp [N, ChenPowerRows.scale]; omega)
  have hLogZ : 0 < Real.log ((z : ℝ) + 2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hPower := pow_le_pow_left₀ (Chen39NextPositive.scale_log_pos N).le (ChenNearRightLogCount.scale_log_mono hNX) 4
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
      ((centralNearAnchored X z n β).card : ℝ) <
        (A * C / 3) * X / (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)) ⊆ E := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    by_contra hOutside
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    have hInFiber (b : ℕ) (hb : b ∈ rightRows z n) : T / (D : ℝ) ≤
        ((ChenNearRowDensity.rowFiber (centralNearAnchored X z n β) z b).card : ℝ) := by
      let a := (n + D - b) % D
      obtain ⟨⟨ha, hbD, hCompat, hSum⟩, _⟩ := rightRow_certificate hn₆ hb
      have hcop : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCompat
      have hNot : n ∉ bad b a := fun h => hOutside (mem_biUnion.mpr ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbD, mem_range.mpr ha⟩, hcop⟩, h⟩)
      have hCount : C * (N : ℝ) / ((D : ℝ) * Chen39NextPositive.scaleLog N ^ 4) ≤
          ((roughWitnesses N n D b a β).card : ℝ) := by
        by_contra! h
        exact hNot (mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a b) ▸ hSum, h⟩)
      have hSame : T / (D : ℝ) = C * (N : ℝ) / ((D : ℝ) * Chen39NextPositive.scaleLog N ^ 4) := by
        dsimp [T]; ring
      rw [hSame]
      exact hCount.trans (Nat.cast_le.mpr (card_le_card (fiber_contains_rough_witnesses
        (X := X) (β := β) hn₆ hb)))
    exact (not_lt_of_ge (hGoal.trans (hFibers z n _ T (div_nonneg (mul_nonneg hC.le (Nat.cast_nonneg N))
      (pow_pos (Chen39NextPositive.scale_log_pos N) 4).le) hInFiber))) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ (min_le_left ..) hdX bad
      (fun a b ha hb hcop => hRaw D a b hD hdN ha hb hcop))

#print axioms ChenNearRightRoughLogCount.near_pairs_logarithmic_anchored
#print axioms ChenNearRightRoughLogCount.anchor_prime_exclusions_at_X
#print axioms ChenNearRightRoughLogCount.logarithmic_denominator_comparison

end ChenNearRightRoughLogCount

