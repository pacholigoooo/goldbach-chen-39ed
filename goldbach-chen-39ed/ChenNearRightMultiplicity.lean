import ChenNearRightWindow

/-!
Lifting both residue classes at the prime two preserves all the prescribed
local conditions and gives different genuine right summands for the same
target. The exceptional set is paid once for the larger modulus.
-/

namespace ChenNearRightMultiplicity

open Finset Filter ChenNearRightRows ChenAllResidueRows ChenResidueTransfer
open scoped Classical
open private ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows

noncomputable def nearEndpoints (z n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q => Chen (n - q) ∧ Chen q ∧ q % 6 = 5 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)

private theorem many_of_good_rows {D k n z X : ℕ} (hd : 0 < D) (hEven : 2 ∣ D)
    {a b : Fin D} (hCompat : Compatible a b) (hSum : n % D = (a.val + b.val) % D)
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧
      (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z))
    (hn : n ∈ ChenPowerRows.window X) (hGood : n ∉ ChenPowerRows.badTargets X (D * 2 ^ k)) :
    2 ^ k ≤ (nearEndpoints z n).card := by
  let R := 2 ^ k
  let M := D * R
  have hM : 0 < M := Nat.mul_pos hd (pow_pos (by decide) k)
  have hDM : D ∣ M := dvd_mul_right D R
  let addr := fun j : ℕ => D * j + b.val
  have hInj : StrictMono addr := fun i j h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hd) _
  have hEach (j : ℕ) (hj : j ∈ range R) : ∃ q ∈ nearEndpoints z n, q % M = addr j := by
    let B := addr j
    let A := (n + M - B) % M
    have hBM : B < M := by
      calc
        B < D * j + D := Nat.add_lt_add_left b.isLt _
        _ = D * (j + 1) := (Nat.mul_succ _ _).symm
        _ ≤ M := Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hBd : B ≡ b.val [MOD D] := Nat.ModEq.modulus_mul_add
    have hSumM : A + B ≡ n [MOD M] := by
      have he := (Nat.mod_modEq (n + M - B) M).add_right B
      rw [Nat.sub_add_cancel (by omega : B ≤ n + M)] at he
      exact he.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
    have hAd : A ≡ a.val [MOD D] := hBd.add_right_cancel
      ((hSumM.of_dvd hDM).trans (show n ≡ a.val + b.val [MOD D] from hSum))
    have hCd := ChenAllResidueRows.coprime_of_congruent (ChenNearRightRows.four_congruent hAd hBd) hCompat
    have hCm : (A * (A + 2) * B * (B + 2)).Coprime M :=
      hCd.mul_right ((Nat.Coprime.of_dvd_right hEven hCd).pow_right k)
    have hRow : ChenPowerRows.admissible M n A B :=
      ⟨Nat.mod_lt _ hM, hBM, hCm, hSumM.symm⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqB⟩ := ChenPowerRows.represents_of_not_mem_badTargets hn hGood hRow
    have hqM : q ≡ B [MOD M] := hqB.trans (Nat.mod_eq_of_lt hBM).symm
    have hqD := (hqM.of_dvd hDM).trans hBd
    obtain ⟨hsix, hR, hS⟩ := hEnd q
      ((show q % D = b.val % D from hqD).trans (Nat.mod_eq_of_lt b.isLt))
    refine ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hq, hsix, ?_⟩, hqB⟩
    · rw [show n - q = p by omega]
      exact ⟨hp.1, hp.2⟩
    · exact fun ℓ hℓ hZ => ⟨avoids_prime_cut hR hℓ hZ, avoids_prime_cut hS hℓ hZ⟩
  have hSub : (range R).image addr ⊆ (nearEndpoints z n).image (fun q => q % M) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hq, hAddr⟩ := hEach j hj
    exact mem_image.mpr ⟨q, hq, hAddr⟩
  have hCard := (card_le_card hSub).trans card_image_le
  simpa only [card_image_of_injective _ hInj.injective, card_range] using hCard

private theorem dyadic_scale {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, ((2 ^ k : ℕ) : ℝ) ≤ x ∧ x / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
  let y := ⌊x⌋₊
  have hy : 1 ≤ y := Nat.le_floor hx
  let k := Nat.log 2 y
  have h₁ : 2 ^ k ≤ y := Nat.pow_log_le_self 2 (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  change y < 2 ^ (k + 1) at h₂
  rw [pow_succ] at h₂
  have h₃ : (y : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) * 2 := by
    exact_mod_cast (show y + 1 ≤ (2 ^ k) * 2 by omega)
  have h₄ : x < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨k, (Nat.cast_le.mpr h₁).trans (Nat.floor_le (zero_le_one.trans hx)), by linarith⟩

theorem many_near_pairs_exception_power :
    ∃ c η δ : ℝ, 0 < c ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
        ((nearEndpoints (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ η / 2).card : ℝ) ≤
          4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hBox⟩ := ChenPowerRows.eventually_bad_targets_power
  obtain ⟨c, hc, hCut⟩ := primorial_fits (half_pos hθ)
  refine ⟨c, θ / 2, δ, hc, half_pos hθ, hδ, hδ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hBox, hCut, eventually_ge_atTop (1 : ℕ)] with X hRows hModuli hX
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨k, hR, hR'⟩ := dyadic_scale (Real.one_le_rpow hx₁ (half_pos hθ).le)
  let z := sieveCut c X
  obtain ⟨D, hD, hEven, hSize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  let M := D * 2 ^ k
  have hdR : (D : ℝ) ≤ (X : ℝ) ^ (θ / 2) :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hSize).trans hModuli
  have hRange : (M : ℝ) ≤ (X : ℝ) ^ θ := by
    have hBoth := mul_le_mul hdR hR (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    change ((D * 2 ^ k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])
  have hM : 1 ≤ M := Nat.mul_pos hD (pow_pos (by decide) _)
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
      ((nearEndpoints z n).card : ℝ) < (X : ℝ) ^ (θ / 2) / 2) ⊆ ChenPowerRows.badTargets X M := by
    intro n hn
    obtain ⟨hI, hSix, hFail⟩ := mem_filter.mp hn
    by_contra hGood
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hWindow : n ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hI, hSix⟩
    have hCount := many_of_good_rows (k := k) hD hEven hCompat hSum hEnd hWindow hGood
    exact (not_lt_of_ge (hR'.trans (Nat.cast_le.mpr hCount))) hFail
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hRows M hM hRange)

end ChenNearRightMultiplicity
