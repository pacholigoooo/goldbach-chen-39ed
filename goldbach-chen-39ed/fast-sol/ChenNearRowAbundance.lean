import ChenNearRowDensity
import ChenNearRightAbundance

namespace ChenNearRowAbundance

open Finset Filter ChenNearRightRows ChenNearRowCRT ChenNearRowDensity
open ChenNearRightAbundance ChenQuantitativeBox39
open scoped Classical

open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.window_in_box
  ChenPowerRows.scale_tendsto ChenPowerRows.polynomial_rows_fit from ChenPowerRows
open private ChenNearRightAbundance.row_union_bound ChenNearRightAbundance.witnesses_subset
  from ChenNearRightAbundance

private theorem target_to_box_power {X : ℕ} (hX : 120 ≤ X) {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) :
    (X : ℝ) ^ (1 - e) ≤ 3 * (ChenPowerRows.scale X : ℝ) ^ (1 - e) := by
  have hScale : (X : ℝ) ≤ 3 * (ChenPowerRows.scale X : ℝ) := by
    exact_mod_cast (show X ≤ 3 * ChenPowerRows.scale X by unfold ChenPowerRows.scale; omega)
  have hThree : (3 : ℝ) ^ (1 - e) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (show 1 - e ≤ 1 by linarith)
  calc
    _ ≤ (3 * (ChenPowerRows.scale X : ℝ)) ^ (1 - e) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hScale (sub_nonneg.mpr he₁)
    _ = (3 : ℝ) ^ (1 - e) * (ChenPowerRows.scale X : ℝ) ^ (1 - e) :=
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The same small-prime cutoff works for all losses in the exponent.
The right summands lie in the original box and are counted without weights. -/
theorem central_near_density_fixed_cutoff :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ᶠ X : ℕ in atTop,
        (((ChenPowerRows.window X).filter fun n =>
          ((centralNear X (sieveCut c X) n).card : ℝ) <
            C * (X : ℝ) ^ (1 - e) / Real.log ((sieveCut c X : ℝ) + 2) ^ 6).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ₁, hBox⟩ := box_few_witnesses
  obtain ⟨K, hK, hAggregate⟩ := card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθκ : θ ≤ κ / 8 := min_le_left ..
  have hθ₁ : θ ≤ 1 / 64 := min_le_right ..
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, K / 6, κ, hc, by positivity, hκ, by linarith, ?_⟩
  intro e he he₁
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit,
    ChenPowerRows.scale_tendsto.eventually (hBox e he)] with X hX hFitX hRaw
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := (N : ℝ) ^ (1 - e) / 2
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast rowModulus_le_primorial z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX hθ₁ hdX
  have hThreshold : K / 6 * (X : ℝ) ^ (1 - e) / Real.log ((z : ℝ) + 2) ^ 6 ≤
      K * T / Real.log ((z : ℝ) + 2) ^ 6 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_left (target_to_box_power hX he.le he₁) hK.le
    dsimp [T, N] at *
    linarith only [h]
  let bad := fun a b : ℕ => fewTargets N D a b e
  have hSub : (ChenPowerRows.window X).filter (fun n =>
        ((centralNear X z n).card : ℝ) < K / 6 * (X : ℝ) ^ (1 - e) / Real.log ((z : ℝ) + 2) ^ 6) ⊆
      (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2) := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    obtain ⟨hRange, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    by_contra hOutside
    have hTotal := hAggregate z n (centralNear X z n) T (by dsimp [T]; positivity) (by
      intro b hb
      let a := (n + D - b) % D
      have hLocal := rightRow_certificate hn₆ hb
      change ChenPowerRows.admissible D n a b ∧ _ at hLocal
      obtain ⟨⟨ha, hbLt, hCop, hSum⟩, hEnd⟩ := hLocal
      have hSumBA : n % D = (b + a) % D := by simpa only [add_comm b a] using hSum
      have hCopBA : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCop
      have hRow : (b, a) ∈ ChenPowerRows.rows D :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbLt, mem_range.mpr ha⟩, hCopBA⟩
      have hEnough : T / (D : ℝ) ≤ ((witnesses N n D b a).card : ℝ) := by
        apply le_of_not_gt
        intro hSmall
        apply hOutside
        refine mem_biUnion.mpr ⟨(b, a), hRow, mem_filter.mpr ⟨hRange, hLo, hHi, hn₆, hSumBA, ?_⟩⟩
        simpa only [T, div_div] using hSmall
      apply hEnough.trans (Nat.cast_le.mpr (card_le_card ?_))
      intro q hq
      refine mem_filter.mpr ⟨ChenNearRightAbundance.witnesses_subset (X := X)
        (a := ⟨a, ha⟩) (b := ⟨b, hbLt⟩) hEnd hq, ?_⟩
      exact (mem_filter.mp hq).2.2.2.2.2.1)
    exact (not_lt_of_ge (hThreshold.trans hTotal)) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ hθκ hdX bad
      (fun a b ha hb hCop => hRaw D a b hD hdN ha hb hCop))

private theorem eventually_log_cut_power {c η C : ℝ} (hc : 0 < c) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, Real.log ((sieveCut c X : ℝ) + 2) ^ 6 ≤ C * (X : ℝ) ^ η := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hη).bound
    (show 0 < C / (c + 1) ^ 6 by positivity)
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1] with X hSmallX hLogX
  change 1 ≤ Real.log (X : ℝ) at hLogX
  change ‖Real.log (X : ℝ) ^ ((6 : ℕ) : ℝ)‖ ≤ C / (c + 1) ^ 6 * ‖(X : ℝ) ^ η‖ at hSmallX
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLogX) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmallX
  let z := sieveCut c X
  have hz : (z : ℝ) ≤ c * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg hc.le (Real.log_natCast_nonneg _))
  have hArg : 1 < (z : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) z]
  have hBound : Real.log ((z : ℝ) + 2) ≤ (c + 1) * Real.log (X : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans hArg)
    linarith only [h, hz, hLogX]
  calc
    _ ≤ ((c + 1) * Real.log (X : ℝ)) ^ 6 := pow_le_pow_left₀ (Real.log_nonneg hArg.le) hBound _
    _ = (c + 1) ^ 6 * Real.log (X : ℝ) ^ 6 := mul_pow ..
    _ ≤ (c + 1) ^ 6 * (C / (c + 1) ^ 6 * (X : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hSmallX (by positivity)
    _ = _ := by field_simp

theorem central_near_almost_linear_fixed_cutoff :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (((ChenPowerRows.window X).filter fun n =>
          ((centralNear X (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨c, C, δ, hc, hC, hδ, hδ₁, hDensity⟩ := central_near_density_fixed_cutoff
  refine ⟨c, δ, hc, hδ, hδ₁, fun ε hε => eventually_atTop.mp ?_⟩
  let e := min (ε / 2) 1
  have he : 0 < e := lt_min (half_pos hε) zero_lt_one
  have he₁ : e ≤ 1 := min_le_right ..
  have hGap : 0 < ε - e := by linarith only [hε, show e ≤ ε / 2 from min_le_left ..]
  filter_upwards [hDensity e he he₁, eventually_log_cut_power hc hGap hC,
    eventually_ge_atTop (1 : ℕ)] with X hDensityX hSmall hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let z := sieveCut c X
  have hLog : 0 < Real.log ((z : ℝ) + 2) :=
    Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hAbsorb : (X : ℝ) ^ (1 - ε) ≤ C * (X : ℝ) ^ (1 - e) / Real.log ((z : ℝ) + 2) ^ 6 := by
    apply (le_div_iff₀ (pow_pos hLog _)).mpr
    calc
      _ ≤ (X : ℝ) ^ (1 - ε) * (C * (X : ℝ) ^ (ε - e)) :=
        mul_le_mul_of_nonneg_left hSmall (Real.rpow_nonneg hx.le _)
      _ = C * ((X : ℝ) ^ (1 - ε) * (X : ℝ) ^ (ε - e)) := by ring
      _ = _ := by rw [← Real.rpow_add hx, show 1 - ε + (ε - e) = 1 - e by ring]
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hDensityX
  intro n hn
  obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hWin, hFew.trans_le hAbsorb⟩

end ChenNearRowAbundance
