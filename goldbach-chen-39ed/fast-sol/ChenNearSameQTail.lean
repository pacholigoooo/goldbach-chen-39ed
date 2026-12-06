import ChenNearRightMultiplicity

/-!
An existing two-Chen row certificate still permits a prescribed non-small
prime factor of the shifted right endpoint in every dyadic lift of that row.
-/

namespace ChenNearSameQTail

open Finset ChenSquareSample ChenNearRightRows ChenNearRightMultiplicity ChenAllResidueRows
open ChenResidueTransfer (Compatible)
open scoped Classical

open private ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows

/-- A fixed right endpoint eventually leaves the near set as its cutoff grows. -/
theorem cut_lt_shift_of_mem {z n q : ℕ} (hq : q ∈ nearEndpoints z n) : z < q + 6 := by
  obtain ⟨_, _, _, _, hRough⟩ := mem_filter.mp hq
  obtain ⟨ℓ, hℓ, hDiv⟩ := Nat.exists_prime_and_dvd (show q + 6 ≠ 1 by omega)
  have hLe : ℓ ≤ q + 6 := Nat.le_of_dvd (by omega) hDiv
  by_contra! hCut
  exact (hRough ℓ hℓ (hLe.trans hCut)).1 hDiv

/-- Forcing a factor of `q+6` above the roughness cutoff is compatible with
the genuine two-Chen conclusion in every lifted right residue. -/
theorem factor_in_each_lift {D k n z ℓ X : ℕ} (hD : 0 < D) (hEven : 2 ∣ D)
    (hPrime : ℓ.Prime) (hLarge : 7 ≤ ℓ) (hDℓ : D.Coprime ℓ)
    (hLeft : ((n + 6) * (n + 8)).Coprime ℓ)
    {a b : Fin D} (hCompat : Compatible a b) (hSum : n % D = (a.val + b.val) % D)
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧
      (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z))
    (hn : n ∈ ChenPowerRows.window X) (hGood : n ∉ ChenPowerRows.badTargets X ((D * 2 ^ k) * ℓ)) :
    ∀ j < 2 ^ k, ∃ q ∈ nearEndpoints z n,
      q % (D * 2 ^ k) = D * j + b.val ∧ ℓ ∣ q + 6 := by
  intro j hj
  let M := D * 2 ^ k
  let B := D * j + b.val
  let A := (n + M - B) % M
  have hM : 0 < M := Nat.mul_pos hD (pow_pos (by decide) k)
  have hDM : D ∣ M := dvd_mul_right D (2 ^ k)
  have hBM : B < M := by
    calc
      _ < D * j + D := Nat.add_lt_add_left b.isLt _
      _ = D * (j + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left D (by omega : j + 1 ≤ 2 ^ k)
  have hBd : B ≡ b.val [MOD D] := Nat.ModEq.modulus_mul_add
  have hSumM : A + B ≡ n [MOD M] := by
    have he := (Nat.mod_modEq (n + M - B) M).add_right B
    rw [Nat.sub_add_cancel (by omega : B ≤ n + M)] at he
    exact he.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
  have hAd : A ≡ a.val [MOD D] := hBd.add_right_cancel
    ((hSumM.of_dvd hDM).trans (show n ≡ a.val + b.val [MOD D] from hSum))
  have hcD := ChenAllResidueRows.coprime_of_congruent (ChenNearRightRows.four_congruent hAd hBd) hCompat
  have hcM : (A * (A + 2) * B * (B + 2)).Coprime M :=
    hcD.mul_right ((Nat.Coprime.of_dvd_right hEven hcD).pow_right k)
  have ht : (2 : ℕ).Coprime ℓ := (hPrime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hMℓ : M.Coprime ℓ := hDℓ.mul_left (ht.pow_left k)
  let U := Nat.chineseRemainder hMℓ A (n + 6)
  let V := Nat.chineseRemainder hMℓ B (ℓ - 6)
  have hU : U.val < M * ℓ := Nat.chineseRemainder_lt_mul hMℓ A (n + 6) hM.ne' (by omega)
  have hV : V.val < M * ℓ := Nat.chineseRemainder_lt_mul hMℓ B (ℓ - 6) hM.ne' (by omega)
  have hcMm := ChenAllResidueRows.coprime_of_congruent
    (ChenNearRightRows.four_congruent U.property.1 V.property.1) hcM
  have hBadC : ((ℓ - 6) * (ℓ - 6 + 2)).Coprime ℓ := by
    have h1 : (ℓ - 6).Coprime ℓ := (hPrime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have h2 : (ℓ - 6 + 2).Coprime ℓ := (hPrime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    exact h1.mul_left h2
  have hcℓ := ChenAllResidueRows.coprime_of_congruent
    (ChenNearRightRows.four_congruent U.property.2 V.property.2)
    (show ((n + 6) * (n + 6 + 2) * (ℓ - 6) * (ℓ - 6 + 2)).Coprime ℓ from
      by simpa only [Nat.mul_assoc, show n + 6 + 2 = n + 8 by omega] using hLeft.mul_left hBadC)
  have hSumℓ : U.val + V.val ≡ n [MOD ℓ] := by
    have h := U.property.2.add V.property.2
    rw [show n + 6 + (ℓ - 6) = n + ℓ by omega] at h
    exact h.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
  have hSumAll : U.val + V.val ≡ n [MOD M * ℓ] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hMℓ).mp ⟨(U.property.1.add V.property.1).trans hSumM, hSumℓ⟩
  have hRow : ChenPowerRows.admissible (M * ℓ) n U.val V.val :=
    ⟨hU, hV, hcMm.mul_right hcℓ, hSumAll.symm⟩
  obtain ⟨p, q, hp, hq, hPQ, _, hqV⟩ :=
    ChenPowerRows.represents_of_not_mem_badTargets hn hGood hRow
  have hqBig : q ≡ V.val [MOD M * ℓ] := hqV.trans (Nat.mod_eq_of_lt hV).symm
  have hqM := (hqBig.of_dvd (dvd_mul_right M ℓ)).trans V.property.1
  have hqD := (hqM.of_dvd hDM).trans hBd
  have hqℓ := (hqBig.of_dvd (dvd_mul_left ℓ M)).trans V.property.2
  have hDiv : ℓ ∣ q + 6 := by
    have h := hqℓ.add_right 6
    rw [show ℓ - 6 + 6 = ℓ by omega] at h
    change (q + 6) % ℓ = ℓ % ℓ at h
    exact Nat.dvd_of_mod_eq_zero (h.trans (Nat.mod_self ℓ))
  have hqMod : q % M = B % M := hqM
  obtain ⟨hSix, hCut6, hCut8⟩ := hEnd q
    ((show q % D = b.val % D from hqD).trans (Nat.mod_eq_of_lt b.isLt))
  refine ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hq, hSix, ?_⟩,
    hqMod.trans (Nat.mod_eq_of_lt hBM), hDiv⟩
  · rw [show n - q = p by omega]
    exact hp
  · exact fun l hl hle => ⟨avoids_prime_cut hCut6 hl hle, avoids_prime_cut hCut8 hl hle⟩

/-- The residue injection keeps distinct candidates. At most one of the
prescribed-factor candidates has a prime shifted endpoint. -/
theorem composite_count_of_lifts {D k n z ℓ b : ℕ} (hD : 0 < D) (hPrime : ℓ.Prime)
    (hFill : ∀ j < 2 ^ k, ∃ q ∈ nearEndpoints z n,
      q % (D * 2 ^ k) = D * j + b ∧ ℓ ∣ q + 6) :
    2 ^ k ≤ ((nearEndpoints z n).filter (fun q => ℓ ∣ q + 6 ∧ ¬(q + 6).Prime)).card + 1 := by
  let T := (nearEndpoints z n).filter (fun q => ℓ ∣ q + 6)
  let f := fun j : ℕ => D * j + b
  have hInj : StrictMono f := fun i j h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hD) _
  have hSub : (range (2 ^ k)).image f ⊆ T.image (fun q => q % (D * 2 ^ k)) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hNear, hRes, hDiv⟩ := hFill j (mem_range.mp hj)
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hNear, hDiv⟩, hRes⟩
  have hCard : 2 ^ k ≤ T.card := by
    simpa only [card_image_of_injective _ hInj.injective, card_range] using
      (card_le_card hSub).trans card_image_le
  have hSingle : (T.filter (fun q => (q + 6).Prime)).card ≤ 1 := by
    calc
      _ ≤ ({ℓ - 6} : Finset ℕ).card := by
        apply card_le_card
        intro q hq
        obtain ⟨hqT, hqPrime⟩ := mem_filter.mp hq
        have hDiv := (mem_filter.mp hqT).2
        rcases (Nat.dvd_prime hqPrime).mp hDiv with h | h
        · have := hPrime.two_le
          omega
        · exact mem_singleton.mpr (by omega)
      _ = 1 := card_singleton _
  have hPart := card_filter_add_card_filter_not (s := T) (fun q => (q + 6).Prime)
  have hEq : T.filter (fun q => ¬(q + 6).Prime) =
      (nearEndpoints z n).filter (fun q => ℓ ∣ q + 6 ∧ ¬(q + 6).Prime) := by
    ext q
    simp only [T, mem_filter, and_assoc]
  rw [hEq] at hPart
  omega

end ChenNearSameQTail
