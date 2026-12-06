import Mathlib.NumberTheory.Primorial
import ChenAllResidueRows

/-!
Rows for genuine Chen summands p+q=n, with q+6 and the possibly
five-stripped q+8 avoiding every prime divisor of a prescribed modulus.
-/

namespace ChenNearRightRows

open Finset ChenResidueTransfer ChenAllResidueRows
open scoped Classical
open private ChenAllResidueRows.strip_dvd ChenAllResidueRows.stripped_small
  ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows

private def smallRight (i : ℕ) := if i % 5 = 1 ∨ i % 5 = 4 then 47 else 11
private def smallLeft (i : ℕ) := (i + 150 - smallRight i) % 150

private theorem small_table : ∀ i : Fin 150, i.val % 6 = 4 →
    let a := smallLeft i.val
    let b := smallRight i.val
    i.val = (a + b) % 150 ∧ (a * (a + 2) * b * (b + 2)).Coprime 150 ∧
    (b + 6).Coprime 150 ∧ b % 6 = 5 ∧ (b + 8) % 25 ≠ 0 := by
  decide +kernel

private theorem four_congruent {d p q a b : ℕ} (hP : p ≡ a [MOD d]) (hQ : q ≡ b [MOD d]) :
    p * (p + 2) * q * (q + 2) ≡ a * (a + 2) * b * (b + 2) [MOD d] :=
  (((hP.mul (hP.add_right 2)).mul hQ).mul (hQ.add_right 2))

/-- The modulus is common to all targets, while the selected admissible row may depend on n. -/
theorem rows_for_true_pair (m : ℕ) (hm : 0 < m) :
    ∃ D : ℕ, 0 < D ∧ 2 ∣ D ∧ D ≤ 150 * m ∧ ∀ n : ℕ, n % 6 = 4 → ∃ a b : Fin D,
      Compatible a b ∧ n % D = (a.val + b.val) % D ∧
      ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧ (q + 6).Coprime m ∧ (stripFive (q + 8)).Coprime m := by
  classical
  let S := m.primeFactors.filter (fun p => ¬ p ∣ 30)
  let d := ∏ p ∈ S, p
  have hdvd : d ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd m)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
  have hcop : d.Coprime 30 := Nat.Coprime.prod_left fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
  have h150 : Nat.Coprime 150 d := (hcop.mul_right (Nat.Coprime.of_dvd_right (by decide : 5 ∣ 30) hcop)).symm
  have transfer {t : ℕ} (h₃₀ : t.Coprime 30) (hD : t.Coprime d) : t.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpm
    by_cases hr : p ∣ 30
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, hr⟩) h₃₀
    · have hMem : p ∈ S := mem_filter.mpr ⟨hp.mem_primeFactors hpm hm.ne', hr⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, dvd_prod_of_mem id hMem⟩) hD
  refine ⟨150 * d, Nat.mul_pos (by decide) hd,
    dvd_mul_of_dvd_left (by decide : 2 ∣ 150) d,
    Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd), ?_⟩
  intro n hn
  let i : Fin 150 := ⟨n % 150, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 6 = 4 := by dsimp [i]; omega
  obtain ⟨hsum₀, hc₀, hc₆, hr₆, hr₂₅⟩ := small_table i hi
  let u := smallLeft i.val
  let v := smallRight i.val
  obtain ⟨a, b, c, hab, hac, hsum, hsum'⟩ := local_coprime_thirty d n hd hcop
  have hb₆ : b.val + 6 ≡ c.val [MOD d] := by
    have he := ((show n ≡ a.val + b.val [MOD d] from hsum).add_right 6).symm.trans
      (show n + 6 ≡ a.val + c.val [MOD d] from hsum')
    exact Nat.ModEq.add_left_cancel' a.val
      (show a.val + (b.val + 6) ≡ a.val + c.val [MOD d] by simpa only [Nat.add_assoc] using he)
  let P := Nat.chineseRemainder h150 u a.val
  let Q := Nat.chineseRemainder h150 v b.val
  have hP := Nat.chineseRemainder_lt_mul h150 u a.val (by decide) hd.ne'
  have hQ := Nat.chineseRemainder_lt_mul h150 v b.val (by decide) hd.ne'
  refine ⟨⟨P.val, hP⟩, ⟨Q.val, hQ⟩, ?_, ?_, ?_⟩
  · exact (ChenAllResidueRows.coprime_of_congruent (four_congruent P.property.1 Q.property.1) hc₀).mul_right
      (ChenAllResidueRows.coprime_of_congruent (four_congruent P.property.2 Q.property.2) hab)
  · apply (Nat.modEq_and_modEq_iff_modEq_mul h150).mp
    exact ⟨(show n ≡ u + v [MOD 150] from hsum₀).trans (P.property.1.add Q.property.1).symm,
      (show n ≡ a.val + b.val [MOD d] from hsum).trans (P.property.2.add Q.property.2).symm⟩
  · intro q hq
    have hrow : q ≡ Q.val [MOD 150 * d] := hq.trans (Nat.mod_eq_of_lt hQ).symm
    have hsmall := (hrow.of_dvd (dvd_mul_right 150 d)).trans Q.property.1
    have hbig := (hrow.of_dvd (dvd_mul_left d 150)).trans Q.property.2
    have hRight := (hbig.add_right 6).trans hb₆
    simp only [Compatible, Nat.coprime_mul_iff_left] at hac
    have hC₆ := ChenAllResidueRows.coprime_of_congruent hRight hac.1.2
    have hC₈ := ChenAllResidueRows.coprime_of_congruent (hRight.add_right 2) hac.2
    have hSix : q % 6 = v % 6 := hsmall.of_dvd (by decide : 6 ∣ 150)
    have hTwentyFive : (q + 8) % 25 = (v + 8) % 25 :=
      (hsmall.add_right 8).of_dvd (by decide : 25 ∣ 150)
    have h₆ : (q + 6).Coprime 30 := Nat.Coprime.of_dvd_right (by decide : 30 ∣ 150)
      (ChenAllResidueRows.coprime_of_congruent (hsmall.add_right 6) hc₆)
    have h₈ := ChenAllResidueRows.stripped_small (t := q + 8)
      (by change v % 6 = 5 at hr₆; omega) (hTwentyFive ▸ hr₂₅)
    exact ⟨hSix.trans hr₆, transfer h₆ hC₆, transfer h₈
      (Nat.Coprime.of_dvd_left (ChenAllResidueRows.strip_dvd (q + 8)) hC₈)⟩

noncomputable def sieveCut (c : ℝ) (X : ℕ) : ℕ := ⌊c * Real.log (X : ℝ)⌋₊

theorem primorial_fits {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      150 * (primorial (sieveCut c X) : ℝ) ≤ (X : ℝ) ^ θ := by
  let c := (θ / 2) / Real.log 4
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos (half_pos hθ) hLog4
  refine ⟨c, hc, ?_⟩
  have hPow := (tendsto_rpow_atTop (half_pos hθ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hPow.eventually_ge_atTop 150] with X hX hr
  change 150 ≤ (X : ℝ) ^ (θ / 2) at hr
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let z := sieveCut c X
  have hz : (z : ℝ) ≤ c * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg hc.le (Real.log_natCast_nonneg _))
  have hD : (primorial z : ℝ) ≤ (4 : ℝ) ^ z := by exact_mod_cast primorial_le_four_pow z
  have hEq : (4 : ℝ) ^ (c * Real.log (X : ℝ)) = (X : ℝ) ^ (θ / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hx]
    congr 1
    dsimp [c]
    field_simp [hLog4.ne']
  have hCut : (primorial z : ℝ) ≤ (X : ℝ) ^ (θ / 2) :=
    hD.trans (((Real.rpow_natCast (4 : ℝ) z).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hz)).trans_eq hEq)
  have hBoth := mul_le_mul hr hCut (Nat.cast_nonneg (primorial z)) (Real.rpow_nonneg hx.le _)
  exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])

def NearPair (z n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧ q % 6 = 5 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)

theorem avoids_prime_cut {z t : ℕ} (hc : t.Coprime (primorial z)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hRange : ℓ ≤ z) : ¬ ℓ ∣ t := by
  intro hd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ, hd, hℓ.dvd_primorial_iff.mpr hRange⟩) hc

end ChenNearRightRows
