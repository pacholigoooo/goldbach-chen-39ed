import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
A quantitative version of the prescribed-progression box estimate.
The analytic inputs and the two masked convolutions are from
`Conjectures.Goldbach.ChenPrescribedProgressions`. The additional step is
to bound the genuine convolution by its number of supported Chen pairs
before applying the same second-moment argument.
-/

namespace ChenQuantitativeBox39

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open scoped BigOperators Classical

open private ChenPrescribedProgressions.block_saving_mod
  ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.fourier_mask
  from Conjectures.Goldbach.ChenPrescribedProgressions

/-- Left indices for ordered Chen pairs in the same box with prescribed residues. -/
noncomputable def witnesses (N T d a b : ℕ) : Finset ℕ :=
  (range (T + 1)).filter (fun p =>
    p ∈ Ioc N (2 * N) ∧ T - p ∈ Ioc N (2 * N) ∧
    IsChen p ∧ IsChen (T - p) ∧ p % d = a ∧ (T - p) % d = b)

/-- Targets on one admissible row with fewer than the specified number of pairs. -/
noncomputable def fewTargets (N d a b : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
    T % 6 = 4 ∧ T % d = (a + b) % d ∧
    ((witnesses N T d a b).card : ℝ) < (N : ℝ) ^ (1 - ε) / (2 * (d : ℝ)))

private theorem convolution_le_card
    {N d a b T : ℕ} {ν : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hν : ∀ n, 0 ≤ ν n) (hν_le : ∀ n ∈ Ioc N (2 * N), ν n ≤ M)
    (hν_support : ∀ n, ν n ≠ 0 → n ∈ Ioc N (2 * N) ∧ IsChen n) :
    pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d b ν) ≤
      ((witnesses N T d a b).card : ℝ) * M ^ 2 := by
  unfold pairValue
  calc
    _ ≤ ∑ p ∈ range (T + 1), (if p ∈ witnesses N T d a b then M ^ 2 else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hpa : ChenPrescribedProgressions.mask d a ν p = 0
      · rw [hpa, zero_mul]
        split_ifs <;> positivity
      by_cases hqb : ChenPrescribedProgressions.mask d b ν (T - p) = 0
      · rw [hqb, mul_zero]
        split_ifs <;> positivity
      have hap : Nat.mod p d = a := by
        by_contra h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hbq : Nat.mod (T - p) d = b := by
        by_contra h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      have hpν : ν p ≠ 0 := by
        intro h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hqν : ν (T - p) ≠ 0 := by
        intro h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      obtain ⟨hpI, hpC⟩ := hν_support p hpν
      obtain ⟨hqI, hqC⟩ := hν_support (T - p) hqν
      have hw : p ∈ witnesses N T d a b :=
        mem_filter.mpr ⟨hp, hpI, hqI, hpC, hqC, hap, hbq⟩
      simp only [ite_eq_left hw, ChenPrescribedProgressions.mask, ite_eq_left hap, ite_eq_left hbq, pow_two]
      exact mul_le_mul (hν_le p hpI) (hν_le (T - p) hqI) (hν _) hM
    _ = _ := by
      rw [← sum_filter]
      have hfilter : (range (T + 1)).filter (fun p => p ∈ witnesses N T d a b) =
          witnesses N T d a b := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right, fun hp => ⟨(mem_filter.mp hp).1, hp⟩⟩
      rw [hfilter, sum_const, nsmul_eq_mul]

private theorem mask_energy {N d : ℕ} {e : ℝ}
    (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ Ioc N (2 * N), 0 ≤ f n ∧ f n ≤ (N : ℝ) ^ e) :
    (∑ n ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d r f n) ^ 2) ≤ (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
  have hterm (n : ℕ) (hn : n ∈ Ioc N (2 * N)) :
      (ChenPrescribedProgressions.mask d r f n) ^ 2 ≤ ((N : ℝ) ^ e) ^ 2 := by
    unfold ChenPrescribedProgressions.mask
    split_ifs
    · exact pow_le_pow_left₀ (hf n hn).1 (hf n hn).2 2
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using (sq_nonneg ((N : ℝ) ^ e))
  calc
    _ ≤ ∑ _n ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := sum_le_sum hterm
    _ = _ := by
      have hc : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
      simp [hc]

set_option maxHeartbeats 800000 in
/-- For every positive exponent loss, the same saving applies to all prescribed
rows at every sufficiently large box scale. The count is unweighted and requires
both Chen primes to lie in `(N, 2N]`. -/
theorem box_few_witnesses :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ d a b : ℕ,
        1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        ((fewTargets N d a b ε).card : ℝ) ≤
          16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, hκ, hκquarter, hsave⟩ := ChenPrescribedProgressions.block_saving_mod
  refine ⟨κ, hκ, hκquarter, ?_⟩
  intro ε hε
  let e := min (ε / 3) (κ / 8)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heε : 3 * e ≤ ε := by linarith [min_le_left (ε / 3) (κ / 8)]
  have heκ : e ≤ κ / 8 := min_le_right _ _
  filter_upwards [hsave e he, eventually_ge_atTop (2 : ℕ)] with N hN hN2 d a b hd hdN ha hb hcop
  obtain ⟨ν, m, u, v, hpos, htrue, hlower, hout, hin, hF, hmain⟩ := hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let I := Ioc N (2 * N)
  let E := fewTargets N d a b ε
  let H := (N : ℝ) ^ (1 - e) / (d : ℝ)
  let M := (N : ℝ) ^ e
  let F := (N : ℝ) ^ (1 - κ)
  let err₁ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν)
  let err₂ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m)
  have hHpos : 0 < H := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hMpos : 0 < M := Real.rpow_pos_of_pos hNpos _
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
  have hcutoff : (N : ℝ) ^ (1 - ε) / (2 * (d : ℝ)) * M ^ 2 ≤ H / 2 := by
    have hpow : (N : ℝ) ^ (1 - ε) * M ^ 2 ≤ (N : ℝ) ^ (1 - e) := by
      dsimp only [M]
      rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      push_cast
      linarith
    simpa only [div_mul_eq_mul_div, div_div, mul_comm (d : ℝ) 2, H] using
      div_le_div_of_nonneg_right hpow (show 0 ≤ 2 * (d : ℝ) by positivity)
  have hpoint (T : ℕ) (hT : T ∈ E) : (H / 2) ^ 2 ≤ 2 * err₁ T ^ 2 + 2 * err₂ T ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hsmall⟩ := (mem_filter.mp hT).2
    have hsmallMass : pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d b ν) ≤ H / 2 := by
      refine (convolution_le_card hMpos.le hν (fun n hn => (hν_in n hn).2) hν_supp).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg M)).trans hcutoff
    have hpair := ChenPrescribedProgressions.lower_sieve_pair_asym T d a b ν m u v hν hm hlower
    have hmainT := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hsub : H / 2 ≤ -err₁ T - err₂ T := by
      dsimp only [H, err₁, err₂]
      dsimp only [H] at hsmallMass
      linarith only [hsmallMass, hpair, hmainT]
    have habs : H / 2 ≤ |err₁ T| + |err₂ T| := by
      linarith only [hsub, neg_le_abs (err₁ T), neg_le_abs (err₂ T)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H / 2) habs 2
    refine hsq.trans ?_
    nlinarith only [sq_nonneg (|err₁ T| - |err₂ T|), sq_abs (err₁ T), sq_abs (err₂ T)]
  have hsum : (H / 2) ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) := by
    have hE : E ⊆ range (4 * N + 1) := filter_subset _ _
    calc
      _ = ∑ _T ∈ E, (H / 2) ^ 2 := by simp [mul_comm]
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
    hl2a.trans (mul_le_mul_of_nonneg_left (mask_energy (d := d) b ν hν_in) (sq_nonneg _))
  have henergy₂ : (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2b.trans (mul_le_mul_of_nonneg_left (mask_energy (d := d) a m hm_in) (sq_nonneg _))
  have htotal : (H / 2) ^ 2 * (E.card : ℝ) ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := by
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
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hHpos))
  calc
    _ ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := htotal
    _ ≤ 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (H / 2) ^ 2 * (16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      dsimp only [H]
      field_simp
      ring

#print axioms ChenQuantitativeBox39.box_few_witnesses

end ChenQuantitativeBox39

