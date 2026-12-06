import ChenNearRightMultiplicity
import ChenQuantitativeBox39

/-!
Counting the actual right summands in a prescribed row of the Chen convolution.
The cutoff in the two additional forms and the original right half-window are
shared with `ChenNearRightMultiplicity`.
-/

namespace ChenNearRightAbundance

open Finset Filter ChenNearRightRows ChenNearRightMultiplicity
open ChenQuantitativeBox39
open scoped Classical
open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.rows_card_bound
  ChenPowerRows.window_in_box ChenPowerRows.scale_tendsto ChenPowerRows.polynomial_rows_fit
  from ChenPowerRows

private theorem scale_threshold {X d : ℕ} {ε e θ : ℝ} (hX : 120 ≤ X) (hd : 1 ≤ d)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hθ : e + θ ≤ ε / 2)
    (hdX : (d : ℝ) ≤ (X : ℝ) ^ θ) (hLarge : 6 ≤ (X : ℝ) ^ (ε / 2)) :
    (X : ℝ) ^ (1 - ε) ≤ (ChenPowerRows.scale X : ℝ) ^ (1 - e) / (2 * (d : ℝ)) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hXN : (X : ℝ) ≤ 3 * (ChenPowerRows.scale X : ℝ) := by
    exact_mod_cast (show X ≤ 3 * ChenPowerRows.scale X by unfold ChenPowerRows.scale; omega)
  have hThree : (3 : ℝ) ^ (1 - e) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (show 1 - e ≤ 1 by linarith)
  have hScale : (X : ℝ) ^ (1 - e) ≤ 3 * (ChenPowerRows.scale X : ℝ) ^ (1 - e) := by
    apply (Real.rpow_le_rpow hx.le hXN (by linarith : 0 ≤ 1 - e)).trans
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply (le_div_iff₀ (mul_pos (by norm_num) hd₀)).mpr
  have hCost : (X : ℝ) ^ (1 - ε) * (2 * (d : ℝ)) * 3 ≤ (X : ℝ) ^ (1 - e) := by
    calc
      _ = 6 * ((d : ℝ) * (X : ℝ) ^ (1 - ε)) := by ring
      _ ≤ (X : ℝ) ^ (ε / 2) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - ε)) := by gcongr
      _ = (X : ℝ) ^ (ε / 2 + (θ + (1 - ε))) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ ≤ (X : ℝ) ^ (1 - e) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  linarith only [hCost, hScale]

private theorem row_union_bound {X d : ℕ} {κ θ : ℝ} (hX : 120 ≤ X)
    (hκ₁ : κ ≤ 1 / 4) (hθ : θ ≤ κ / 8) (hdX : (d : ℝ) ≤ (X : ℝ) ^ θ)
    (bad : ℕ → ℕ → Finset ℕ) (hOne : ∀ a b, a < d → b < d →
      (a * (a + 2) * b * (b + 2)).Coprime d →
      ((bad a b).card : ℝ) ≤ 16 * (d : ℝ) ^ 2 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)) :
    (((ChenPowerRows.rows d).biUnion (fun ab => bad ab.1 ab.2)).card : ℝ) ≤
      16 * (X : ℝ) ^ (1 - κ) := by
  let K := 16 * (d : ℝ) ^ 2 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRows : (((ChenPowerRows.rows d).biUnion (fun ab => bad ab.1 ab.2)).card : ℝ) ≤
      (d : ℝ) ^ 2 * K := by
    calc
      _ ≤ ∑ ab ∈ ChenPowerRows.rows d, ((bad ab.1 ab.2).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ab ∈ ChenPowerRows.rows d, K := by
        apply sum_le_sum
        intro ab hab
        obtain ⟨hPair, hcop⟩ := mem_filter.mp hab
        obtain ⟨ha, hb⟩ := mem_product.mp hPair
        exact hOne _ _ (mem_range.mp ha) (mem_range.mp hb) hcop
      _ = ((ChenPowerRows.rows d).card : ℝ) * K := by simp
      _ ≤ (d : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_right (ChenPowerRows.rows_card_bound d) hK
  have hNX : (ChenPowerRows.scale X : ℝ) ≤ X := by
    exact_mod_cast (show ChenPowerRows.scale X ≤ X by unfold ChenPowerRows.scale; omega)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hScale := Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith : 0 ≤ 1 - 3 * κ / 2)
  refine hRows.trans ?_
  calc
    _ = 16 * ((d : ℝ) ^ 4 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)) := by dsimp [K]; ring
    _ ≤ 16 * (((X : ℝ) ^ θ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2)) := by gcongr
    _ = 16 * (X : ℝ) ^ (θ * 4 + (1 - 3 * κ / 2)) := by
      rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)) (by norm_num)

/-- The summands in the original convolution both lie in this dyadic block. -/
noncomputable def centralNear (X z n : ℕ) : Finset ℕ :=
  (nearEndpoints z n).filter (fun q => q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)))

private theorem witnesses_subset {X z n D : ℕ} {a b : Fin D}
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧
      (ChenAllResidueRows.stripFive (q + 8)).Coprime (primorial z)) :
    witnesses (ChenPowerRows.scale X) n D b.val a.val ⊆ centralNear X z n := by
  intro q hq
  obtain ⟨hR, hBlock, hpBlock, hqChen, hpChen, hqb, _⟩ := mem_filter.mp hq
  obtain ⟨hSix, hSixRough, hEightRough⟩ := hEnd q hqb
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hR, ⟨hpChen.1, hpChen.2⟩,
    ⟨hqChen.1, hqChen.2⟩, hSix, ?_⟩, hBlock, hpBlock⟩
  intro ℓ hPrime hCut
  exact ⟨avoids_prime_cut hSixRough hPrime hCut, avoids_prime_cut hEightRough hPrime hCut⟩

/-- The same power saving on targets works for every positive loss in the
number of distinct summands. The logarithmic cutoff constant may depend on
that loss. Both summands are true Chen primes in the same dyadic block. -/
theorem near_pairs_almost_linear :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (((ChenPowerRows.window X).filter fun n =>
          ((centralNear X (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
            16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ₁, hBox⟩ := box_few_witnesses
  refine ⟨κ, hκ, by linarith, ?_⟩
  intro ε hε
  let e := min (ε / 4) (1 / 4)
  let θ := min (ε / 4) (min (κ / 8) (1 / 64))
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1 := (min_le_right ..).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεsplit : e + θ ≤ ε / 2 := by
    linarith only [show e ≤ ε / 4 from min_le_left .., show θ ≤ ε / 4 from min_le_left ..]
  have hθκ : θ ≤ κ / 8 := (min_le_right ..).trans (min_le_left ..)
  have hθ₁ : θ ≤ 1 / 64 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, hc, eventually_atTop.mp ?_⟩
  have hLarge := ((tendsto_rpow_atTop (half_pos hε)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 6
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit, hLarge,
    ChenPowerRows.scale_tendsto.eventually (hBox e he)] with X hX hFitX hSix hRaw
  let z := sieveCut c X
  obtain ⟨D, hD, _, hDsize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hDsize).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX hθ₁ hdX
  have hThreshold := scale_threshold hX hD he.le he₁ hεsplit hdX hSix
  let bad := fun a b : ℕ => fewTargets (ChenPowerRows.scale X) D a b e
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((centralNear X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) ⊆
        (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2) := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hn₆
    have hcop : (b.val * (b.val + 2) * a.val * (a.val + 2)).Coprime D := by
      simpa only [ChenResidueTransfer.Compatible, mul_assoc, mul_left_comm, mul_comm] using hCompat
    apply mem_biUnion.mpr
    refine ⟨(b.val, a.val), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr b.isLt, mem_range.mpr a.isLt⟩, hcop⟩, ?_⟩
    exact mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a.val b.val) ▸ hSum,
      lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (witnesses_subset (X := X) (a := a) hEnd)))
        (lt_of_lt_of_le hFew hThreshold)⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (row_union_bound hX hκ₁ hθκ hdX bad (fun a b ha hb hc' => hRaw D a b hD hdN ha hb hc'))

end ChenNearRightAbundance
