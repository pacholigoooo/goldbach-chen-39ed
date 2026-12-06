import ChenNearRightMultiplicity
import ChenPowerRowsComposite

/-!
# Many nearby genuine Chen representations with one composite shifted form

In the original right window, almost every target admits polynomially many
distinct right summands satisfying the two prescribed roughness conditions.
One growing prime is a proper divisor of every corresponding shift by six.
-/

namespace ChenNearRightCompositeMultiplicity

open Finset Filter ChenNearRightRows ChenAllResidueRows ChenResidueTransfer
open scoped Classical

open private ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows
open private ChenNearRightMultiplicity.dyadic_scale from ChenNearRightMultiplicity

noncomputable def compositeNearEndpoints (z n r : ℕ) : Finset ℕ :=
  (ChenNearRightMultiplicity.nearEndpoints z n).filter fun q => r ∣ q + 6 ∧ r < q + 6

theorem mem_compositeNearEndpoints {z n r q : ℕ} :
    q ∈ compositeNearEndpoints z n r ↔
      q ≤ n ∧ Chen (n - q) ∧ Chen q ∧ q % 6 = 5 ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)) ∧
        r ∣ q + 6 ∧ r < q + 6 := by
  simp only [compositeNearEndpoints, ChenNearRightMultiplicity.nearEndpoints, mem_filter,
    mem_range, Nat.lt_succ_iff, and_assoc]

theorem not_prime_of_mem_compositeNearEndpoints {z n r q : ℕ} (hr : 2 ≤ r)
    (hq : q ∈ compositeNearEndpoints z n r) : ¬ (q + 6).Prime := by
  obtain ⟨_, _, _, _, _, hDiv, hLt⟩ := mem_compositeNearEndpoints.mp hq
  exact Nat.not_prime_of_dvd_of_lt hDiv hr hLt

private theorem many_of_refined_rows {D k n z r : ℕ} (hd : 0 < D) (hEven : 2 ∣ D)
    {a b : Fin D} (hCompat : Compatible a b) (hSum : n % D = (a.val + b.val) % D)
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧
      (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z))
    (hFind : ∀ A B : ℕ, ChenPowerRows.admissible (D * 2 ^ k) n A B →
      ∃ p q : ℕ, ChenSquareSample.IsChen p ∧ ChenSquareSample.IsChen q ∧ p + q = n ∧
        p % (D * 2 ^ k) = A ∧ q % (D * 2 ^ k) = B ∧ r ∣ q + 6 ∧ r < q + 6 ∧
        ¬ (q + 6).Prime) :
    2 ^ k ≤ (compositeNearEndpoints z n r).card := by
  let R := 2 ^ k
  let M := D * R
  have hM : 0 < M := Nat.mul_pos hd (pow_pos (by decide) k)
  have hDM : D ∣ M := dvd_mul_right D R
  let rightResidue := fun j : ℕ => D * j + b.val
  have hInj : StrictMono rightResidue :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hd) _
  have hEach (j : ℕ) (hj : j ∈ range R) :
      ∃ q ∈ compositeNearEndpoints z n r, q % M = rightResidue j := by
    let B := rightResidue j
    let A := (n + M - B) % M
    have hBM : B < M := by
      calc
        B < D * j + D := Nat.add_lt_add_left b.isLt _
        _ = D * (j + 1) := (Nat.mul_succ _ _).symm
        _ ≤ M := Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hBd : B ≡ b.val [MOD D] := Nat.ModEq.modulus_mul_add
    have hSumM : A + B ≡ n [MOD M] := by
      have hEqual := (Nat.mod_modEq (n + M - B) M).add_right B
      rw [Nat.sub_add_cancel (by omega : B ≤ n + M)] at hEqual
      exact hEqual.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
    have hAd : A ≡ a.val [MOD D] := hBd.add_right_cancel
      ((hSumM.of_dvd hDM).trans (show n ≡ a.val + b.val [MOD D] from hSum))
    have hCd := ChenAllResidueRows.coprime_of_congruent
      (ChenNearRightRows.four_congruent hAd hBd) hCompat
    have hCm : (A * (A + 2) * B * (B + 2)).Coprime M :=
      hCd.mul_right ((Nat.Coprime.of_dvd_right hEven hCd).pow_right k)
    have hRow : ChenPowerRows.admissible M n A B :=
      ⟨Nat.mod_lt _ hM, hBM, hCm, hSumM.symm⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqB, hDiv, hLt, _⟩ := hFind A B hRow
    have hqM : q ≡ B [MOD M] := hqB.trans (Nat.mod_eq_of_lt hBM).symm
    have hqD := (hqM.of_dvd hDM).trans hBd
    obtain ⟨hsix, hRoughSix, hRoughEight⟩ := hEnd q
      ((show q % D = b.val % D from hqD).trans (Nat.mod_eq_of_lt b.isLt))
    refine ⟨q, mem_compositeNearEndpoints.mpr
      ⟨by omega, ?_, hq, hsix, ?_, hDiv, hLt⟩, hqB⟩
    · rw [show n - q = p by omega]
      exact ⟨hp.1, hp.2⟩
    · exact fun ℓ hℓ hZ => ⟨avoids_prime_cut hRoughSix hℓ hZ, avoids_prime_cut hRoughEight hℓ hZ⟩
  have hSub : (range R).image rightResidue ⊆ (compositeNearEndpoints z n r).image (fun q => q % M) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hq, hAddr⟩ := hEach j hj
    exact mem_image.mpr ⟨q, hq, hAddr⟩
  have hCard := (card_le_card hSub).trans card_image_le
  simpa only [card_image_of_injective _ hInj.injective, card_range] using hCard

/-- The right summands are counted as distinct naturals. For fixed X the
    same proper prime divisor works for all these summands and all targets. -/
theorem many_composite_near_pairs_exception_power :
    ∃ c η δ : ℝ, 0 < c ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ r : ℕ, r.Prime ∧ sieveCut c X < r ∧
        (X : ℝ) ^ (4 * η) < (r : ℝ) ∧ (r : ℝ) ≤ 2 * (X : ℝ) ^ (4 * η) ∧
        ((((ChenPowerRows.window X).filter fun n =>
          ((compositeNearEndpoints (sieveCut c X) n r).card : ℝ) < (X : ℝ) ^ η / 2).card) : ℝ) ≤
            12 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨ρ, hρ, hρ₁, hComposite⟩ := ChenPowerRowsComposite.eventually_forced_composite_in_every_row
  obtain ⟨c, hc, hCut⟩ := primorial_fits (half_pos hρ)
  refine ⟨c, ρ / 2, ρ, hc, half_pos hρ, hρ, hρ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hComposite, hCut, eventually_ge_atTop (1 : ℕ)] with X hRowsX hModuli hX
  obtain ⟨r, hrPrime, _, hrLow, hrHigh, E, hE, hRows⟩ := hRowsX
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨k, hR, hR'⟩ := ChenNearRightMultiplicity.dyadic_scale
    (Real.one_le_rpow hx₁ (half_pos hρ).le)
  let z := sieveCut c X
  obtain ⟨D, hD, hEven, hSize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  let M := D * 2 ^ k
  have hdR : (D : ℝ) ≤ (X : ℝ) ^ (ρ / 2) :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hSize).trans hModuli
  have hRange : (M : ℝ) ≤ (X : ℝ) ^ ρ := by
    have hBoth := mul_le_mul hdR hR (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    change ((D * 2 ^ k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])
  have hM : 1 ≤ M := Nat.mul_pos hD (pow_pos (by decide) _)
  have hzPrim : (z : ℝ) ≤ (primorial z : ℝ) := Nat.cast_le.mpr le_primorial_self
  have hPrimNonneg : 0 ≤ (primorial z : ℝ) := Nat.cast_nonneg _
  have hPrimBound : (primorial z : ℝ) ≤ (X : ℝ) ^ (ρ / 2) :=
    (show (primorial z : ℝ) ≤ 150 * (primorial z : ℝ) by linarith).trans hModuli
  have hzR : z < r := Nat.cast_lt.mp (calc
    (z : ℝ) ≤ (primorial z : ℝ) := hzPrim
    _ ≤ (X : ℝ) ^ (ρ / 2) := hPrimBound
    _ ≤ (X : ℝ) ^ (2 * ρ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    _ < (r : ℝ) := hrLow)
  have hSub : ((ChenPowerRows.window X).filter fun n =>
      ((compositeNearEndpoints z n r).card : ℝ) < (X : ℝ) ^ (ρ / 2) / 2) ⊆ E := by
    intro n hn
    obtain ⟨hWindow, hFail⟩ := mem_filter.mp hn
    by_contra hGood
    have hSix : n % 6 = 4 := (mem_filter.mp hWindow).2
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hCount := many_of_refined_rows (k := k) hD hEven hCompat hSum hEnd
      (hRows n hWindow hGood M hM hRange)
    exact (not_lt_of_ge (hR'.trans (Nat.cast_le.mpr hCount))) hFail
  have hExponent : 4 * (ρ / 2) = 2 * ρ := by ring
  refine ⟨r, hrPrime, hzR, ?_, ?_, (Nat.cast_le.mpr (card_le_card hSub)).trans hE⟩
  · simpa only [hExponent] using hrLow
  · simpa only [hExponent] using hrHigh

#print axioms mem_compositeNearEndpoints
#print axioms not_prime_of_mem_compositeNearEndpoints
#print axioms many_composite_near_pairs_exception_power

end ChenNearRightCompositeMultiplicity
