import ChenQuantitativeBox39
import ChenSeventeenProgressions

/-!
The masked logarithmic block of `ChenSeventeenProgressions` retains the
genuine weight cap and the original pair margin from the verified
`Conjectures.Goldbach.ChenPrescribedProgressions`. The second moment and
conversion of supported mass to an unweighted count use the same argument as
`ChenQuantitativeBox39`.
-/

namespace ChenLogQuantitativeBox39

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open Chen39NextPositive ChenQuantitativeBox39
open scoped BigOperators Classical

open private ChenSeventeenProgressions.masked_logarithmic_block from ChenSeventeenProgressions
open private ChenQuantitativeBox39.convolution_le_card ChenQuantitativeBox39.mask_energy
  from ChenQuantitativeBox39
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.fourier_mask
  from Conjectures.Goldbach.ChenPrescribedProgressions

/-- Targets on one row with fewer than the logarithmic number of genuine pairs. -/
noncomputable def logFewTargets (N d a b : ℕ) (C : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
    T % 6 = 4 ∧ T % d = (a + b) % d ∧
    ((witnesses N T d a b).card : ℝ) < C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4))

set_option maxHeartbeats 800000 in
/-- A power-saving exceptional set for the unweighted two-Chen representation
count at the natural four-logarithm scale, uniformly in one prescribed row. -/
theorem box_few_log_witnesses :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ d a b : ℕ,
        1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        ((logFewTargets N d a b C).card : ℝ) ≤
          16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, c, J, _, hκ, hκquarter, hc, hJ, _, hblock⟩ :=
    ChenSeventeenProgressions.masked_logarithmic_block
  let C := 3 * c / (2 * J ^ 4)
  let e := κ / 8
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hC : 0 < C := by dsimp only [C]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have heκ : e ≤ κ / 8 := le_rfl
  have hK : 0 < 3 * c / J ^ 4 := by positivity
  refine ⟨κ, C, hκ, hκquarter, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hblock e he, eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 4 he hK] with N hN hN1nat hlogN hscale d a b hd hdN ha hb hcop
  obtain ⟨ν, m, u, v, hpos, htrue, hlower, hout, hin, hF, hν_cap, _, hmain⟩ := hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1nat
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let I := Ioc N (2 * N)
  let E := logFewTargets N d a b C
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4
  let H₀ := (N : ℝ) ^ (1 - e) / (d : ℝ)
  let M := (N : ℝ) ^ e
  let F := (N : ℝ) ^ (1 - κ)
  let err₁ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν)
  let err₂ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m)
  have hH₀pos : 0 < H₀ := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hFnonneg : 0 ≤ F := Real.rpow_nonneg hNpos.le _
  have hν (n : ℕ) : 0 ≤ ν n := (hpos n).1
  have hm (n : ℕ) : 0 ≤ m n := (hpos n).2.1
  have hsum_le (n : ℕ) (hn : n ∈ I) : ν n + m n ≤ M := by
    exact le_trans (le_abs_self _) (hin n hn).2
  have hν_in (n : ℕ) (hn : n ∈ I) : 0 ≤ ν n ∧ ν n ≤ M :=
    ⟨hν n, (le_add_of_nonneg_right (hm n)).trans (hsum_le n hn)⟩
  have hm_in (n : ℕ) (hn : n ∈ I) : 0 ≤ m n ∧ m n ≤ M :=
    ⟨hm n, (le_add_of_nonneg_left (hν n)).trans (hsum_le n hn)⟩
  have hν_supp (n : ℕ) (hn : ν n ≠ 0) : n ∈ I ∧ IsChen n := by
    exact ⟨by by_contra h; exact hn (hout n h).2.1, (htrue n hn).2⟩
  have hL : 1 ≤ L := hlogN.trans
    (Real.log_le_log hNpos (Nat.cast_le.mpr (by omega : N ≤ 3 * N)))
  have hLsquared : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hS : 0 < scaleLog N := scale_log_pos N
  have hdenpos : 0 < (J * scaleLog N) ^ 4 := by positivity
  have hden : (J * scaleLog N) ^ 4 ≤ 3 * c * M := by
    rw [mul_pow]
    calc
      _ ≤ J ^ 4 * ((3 * c / J ^ 4) * M) :=
        mul_le_mul_of_nonneg_left hscale (pow_nonneg hJpos.le _)
      _ = _ := by field_simp
  have hH₀ : H₀ ≤ H := by
    dsimp only [H]
    apply (le_div_iff₀ hdenpos).mpr
    have hmul : (N : ℝ) ^ (1 - e) * M = (N : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    calc
      H₀ * (J * scaleLog N) ^ 4 ≤ H₀ * (3 * c * M) :=
        mul_le_mul_of_nonneg_left hden hH₀pos.le
      _ = c * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [H₀]
        push_cast
        calc
          _ = (3 * c / (d : ℝ)) * ((N : ℝ) ^ (1 - e) * M) := by ring
          _ = _ := by rw [hmul]; ring
      _ ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left hLsquared hc.le)
  have hcutoff : (C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4)) * L ^ 2 = H / 2 := by
    dsimp only [C, H]
    push_cast
    rw [mul_pow]
    field_simp
  have hpoint (T : ℕ) (hT : T ∈ E) : (H₀ / 2) ^ 2 ≤ 2 * err₁ T ^ 2 + 2 * err₂ T ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hsmall⟩ := (mem_filter.mp hT).2
    have hsmallMass : pairValue T (ChenPrescribedProgressions.mask d a ν)
        (ChenPrescribedProgressions.mask d b ν) ≤ H / 2 := by
      refine (ChenQuantitativeBox39.convolution_le_card (zero_le_one.trans hL) hν
        (fun n _ => hν_cap n) hν_supp).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg L)).trans_eq hcutoff
    have hpair := ChenPrescribedProgressions.lower_sieve_pair_asym T d a b ν m u v hν hm hlower
    have hmainT := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hsub : H / 2 ≤ -err₁ T - err₂ T := by
      dsimp only [H, err₁, err₂]
      dsimp only [H] at hsmallMass
      linarith only [hsmallMass, hpair, hmainT]
    have habs : H₀ / 2 ≤ |err₁ T| + |err₂ T| := by
      linarith only [hH₀, hsub, neg_le_abs (err₁ T), neg_le_abs (err₂ T)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H₀ / 2) habs 2
    refine hsq.trans ?_
    nlinarith only [sq_nonneg (|err₁ T| - |err₂ T|), sq_abs (err₁ T), sq_abs (err₂ T)]
  have hsum : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) := by
    have hE : E ⊆ range (4 * N + 1) := filter_subset _ _
    calc
      _ = ∑ _T ∈ E, (H₀ / 2) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ E, (2 * err₁ T ^ 2 + 2 * err₂ T ^ 2) := sum_le_sum hpoint
      _ = 2 * (∑ T ∈ E, err₁ T ^ 2) + 2 * (∑ T ∈ E, err₂ T ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
  have hmask_out (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, n ∉ I → f n = 0) (n : ℕ) (hn : n ∉ I) :
      ChenPrescribedProgressions.mask d r f n = 0 := by
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hl2a := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν) hFnonneg
    (hmask_out a u (fun n hn => (hout n hn).1))
    (hmask_out b ν (fun n hn => (hout n hn).2.1))
    (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hl2b := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m) hFnonneg
    (hmask_out b u (fun n hn => (hout n hn).1))
    (hmask_out a m (fun n hn => (hout n hn).2.2))
    (ChenPrescribedProgressions.fourier_mask hd hb hF)
  have henergy₁ : (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2a.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) b ν hν_in) (sq_nonneg _))
  have henergy₂ : (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2b.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) a m hm_in) (sq_nonneg _))
  have htotal : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := by
    linarith only [hsum, henergy₁, henergy₂]
  have hexp : F ^ 2 * ((N : ℝ) * M ^ 2) ≤
      ((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
    dsimp only [F, M]
    have hpow1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    calc
      _ = (N : ℝ) ^ ((1 - κ) * (2 : ℕ) + (1 + e * (2 : ℕ))) := by
        rw [Real.rpow_add hNpos, Real.rpow_add hNpos, hpow1]
        rw [Real.rpow_mul_natCast hNpos.le, Real.rpow_mul_natCast hNpos.le]
      _ ≤ (N : ℝ) ^ ((1 - e) * (2 : ℕ) + (1 - 3 * κ / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        push_cast
        linarith only [heκ]
      _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le]
  change (E.card : ℝ) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hH₀pos))
  calc
    _ ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := htotal
    _ ≤ 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (H₀ / 2) ^ 2 * (16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      dsimp only [H₀]
      field_simp
      ring

#print axioms ChenLogQuantitativeBox39.box_few_log_witnesses

end ChenLogQuantitativeBox39

