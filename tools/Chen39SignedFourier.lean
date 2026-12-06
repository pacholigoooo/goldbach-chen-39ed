import Chen39SymmetricSquareSieve
import ChenRoughQuantitativeBox39

/-!
The shifted Möbius sign is kept on the genuine right weight throughout.
Only the masked left Fourier error is estimated by Parseval.
-/

namespace Chen39SignedFourier

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open Chen39SymmetricSquareSieve
open scoped BigOperators Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_upper
  from Chen39SymmetricSquareSieve
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.log_power_le
  from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def blockLog (N : ℕ) : ℝ := Real.log ((3 * N : ℕ) : ℝ)

/-- The near-endpoint wheel depends only on the right summand. -/
def nearWheel (z q : ℕ) : Prop :=
  q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧
    (ChenAllResidueRows.stripFive (q + 8)).Coprime (primorial z) ∧ Squarefree (q + 8)

noncomputable def mobiusMarker (wheel : ℕ → Prop) (q : ℕ) : ℝ :=
  if wheel q then
    (ArithmeticFunction.moebius (q + 6) : ℝ) * lambdaTwo (q + 6) * lambdaTwo (q + 8)
  else 0

noncomputable def signedRight (ν : ℕ → ℝ) (wheel : ℕ → Prop) (q : ℕ) : ℝ :=
  ν q * mobiusMarker wheel q

noncomputable def weightedRowError (d a b : ℕ) (u ν W : ℕ → ℝ) (T : ℕ) : ℝ :=
  pairValue T (ChenPrescribedProgressions.mask d a u)
    (ChenPrescribedProgressions.mask d b (fun q => ν q * W q))

noncomputable def signedRowError (d a b : ℕ) (u ν : ℕ → ℝ) (wheel : ℕ → Prop) (T : ℕ) : ℝ :=
  weightedRowError d a b u ν (mobiusMarker wheel) T

/-- The nonzero right coefficients stay in the genuine support and in the specified row. -/
theorem masked_signed_right_support {N z d b q : ℕ} {ν : ℕ → ℝ} {wheel : ℕ → Prop}
    (hOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hTrue : ∀ q, ν q ≠ 0 → IsChen q ∧ Clean z q ∧ Clean z (q + 2))
    (hq : ChenPrescribedProgressions.mask d b (signedRight ν wheel) q ≠ 0) :
    q ∈ Ioc N (2 * N) ∧ q % d = b ∧ IsChen q ∧ Clean z q ∧ Clean z (q + 2) ∧
      wheel q ∧ Squarefree (q + 6) ∧ 0 < lambdaTwo (q + 6) ∧ 0 < lambdaTwo (q + 8) := by
  have hb : Nat.mod q d = b := by
    by_contra h
    exact hq (by simp [ChenPrescribedProgressions.mask, h])
  have hq' : signedRight ν wheel q ≠ 0 := by
    simpa only [ChenPrescribedProgressions.mask, ite_eq_left hb] using hq
  obtain ⟨hν, hMark⟩ := mul_ne_zero_iff.mp hq'
  have hqI : q ∈ Ioc N (2 * N) := by by_contra h; exact hν (hOut q h)
  obtain ⟨hChen, hClean, hClean₂⟩ := hTrue q hν
  have hw : wheel q := by
    by_contra h
    exact hMark (by simp [mobiusMarker, h])
  have hProd : (ArithmeticFunction.moebius (q + 6) : ℝ) *
      lambdaTwo (q + 6) * lambdaTwo (q + 8) ≠ 0 := by
    simpa only [mobiusMarker, ite_eq_left hw] using hMark
  obtain ⟨hMix, hEight⟩ := mul_ne_zero_iff.mp hProd
  obtain ⟨hMu, hSix⟩ := mul_ne_zero_iff.mp hMix
  have hMuInt : ArithmeticFunction.moebius (q + 6) ≠ 0 := by exact_mod_cast hMu
  exact ⟨hqI, hb, hChen, hClean, hClean₂, hw,
    ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hMuInt,
    lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) hSix.symm,
    lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) hEight.symm⟩

theorem mobius_marker_abs_le {N q : ℕ} (hN : 8 ≤ N) (hq : q ∈ Ioc N (2 * N))
    (wheel : ℕ → Prop) : |mobiusMarker wheel q| ≤ 4 * blockLog N ^ 4 := by
  let L := blockLog N
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hqN := (mem_Ioc.mp hq).2
  have hbound (s : ℕ) (hs : s ≤ 8) : |lambdaTwo (q + s)| ≤ 2 * L ^ 2 := by
    rw [abs_of_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)]
    exact Chen39SymmetricSquareSieve.lambdaTwo_upper (show q + s ≤ 3 * N by omega)
  have hMu : |(ArithmeticFunction.moebius (q + 6) : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or (q + 6) with h | h | h <;> simp [h]
  by_cases hw : wheel q
  · simp only [mobiusMarker, ite_eq_left hw, abs_mul]
    calc
      _ ≤ (1 * (2 * L ^ 2)) * (2 * L ^ 2) :=
        mul_le_mul (mul_le_mul hMu (hbound 6 (by decide)) (abs_nonneg _) zero_le_one)
          (hbound 8 (by decide)) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [L]; ring
  · simp only [mobiusMarker, ite_eq_right hw, abs_zero]
    positivity

theorem signed_right_abs_le {N q : ℕ} (hN : 8 ≤ N) (hq : q ∈ Ioc N (2 * N))
    {ν : ℕ → ℝ} (hν : 0 ≤ ν q ∧ ν q ≤ blockLog N) (wheel : ℕ → Prop) :
    |signedRight ν wheel q| ≤ 4 * blockLog N ^ 5 := by
  rw [signedRight, abs_mul, abs_of_nonneg hν.1]
  exact (mul_le_mul hν.2 (mobius_marker_abs_le hN hq wheel) (abs_nonneg _)
    (Real.log_natCast_nonneg _)).trans_eq (by ring)

theorem weighted_right_energy {N d b : ℕ} {ν W : ℕ → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hν : ∀ q ∈ Ioc N (2 * N), |ν q| ≤ L)
    (hW : ∀ q ∈ Ioc N (2 * N), |W q| ≤ M) :
    (∑ q ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d b (fun q => ν q * W q) q) ^ 2) ≤
      (N : ℝ) * (L * M) ^ 2 := by
  let I := Ioc N (2 * N)
  let g := ChenPrescribedProgressions.mask d b (fun q => ν q * W q)
  have hpoint (q : ℕ) (hq : q ∈ I) : g q ^ 2 ≤ (L * M) ^ 2 := by
    have habs : |g q| ≤ L * M := by
      dsimp only [g, ChenPrescribedProgressions.mask]
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (hν q hq) (hW q hq) (abs_nonneg _) hL
      · rw [abs_zero]
        exact mul_nonneg hL hM
    exact (sq_abs (g q)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)
  calc
    _ ≤ ∑ _q ∈ I, (L * M) ^ 2 := sum_le_sum hpoint
    _ = _ := by
      have hcard : I.card = N := by dsimp only [I]; rw [Nat.card_Ioc]; omega
      simp [hcard]

/-- The left error can be paid against any bounded right-only multiplier,
including one that varies with the box scale and the residue row. -/
theorem weighted_error_l2 {N d a b : ℕ} {u ν W : ℕ → ℝ} {U L M : ℝ}
    (hd : 0 < d) (ha : a < d) (hU : 0 ≤ U) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hνOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hF : FourierBound (Ioc N (2 * N)) u U)
    (hν : ∀ q ∈ Ioc N (2 * N), |ν q| ≤ L)
    (hW : ∀ q ∈ Ioc N (2 * N), |W q| ≤ M) :
    (∑ T ∈ range (4 * N + 1), weightedRowError d a b u ν W T ^ 2) ≤
      U ^ 2 * ((N : ℝ) * (L * M) ^ 2) := by
  let um := ChenPrescribedProgressions.mask d a u
  let g := ChenPrescribedProgressions.mask d b (fun q => ν q * W q)
  have hu' (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : um q = 0 := by
    simp [um, ChenPrescribedProgressions.mask, hu q hq]
  have hg (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : g q = 0 := by
    simp [g, ChenPrescribedProgressions.mask, hνOut q hq]
  have h := ChenPrescribedProgressions.l2_conv_bound N um g hU hu' hg
    (ChenPrescribedProgressions.fourier_mask hd ha hF)
  exact h.trans (mul_le_mul_of_nonneg_left
    (weighted_right_energy (d := d) (b := b) hL hM hν hW) (sq_nonneg U))

theorem signed_right_energy {N d b : ℕ} (hN : 8 ≤ N) {ν : ℕ → ℝ}
    (hν : ∀ q ∈ Ioc N (2 * N), 0 ≤ ν q ∧ ν q ≤ blockLog N) (wheel : ℕ → Prop) :
    (∑ q ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d b (signedRight ν wheel) q) ^ 2) ≤
      16 * (N : ℝ) * blockLog N ^ 10 := by
  have h := weighted_right_energy (d := d) (b := b)
    (show 0 ≤ blockLog N from Real.log_natCast_nonneg (3 * N))
    (show 0 ≤ 4 * blockLog N ^ 4 by positivity)
    (fun q hq => (abs_of_nonneg (hν q hq).1).trans_le (hν q hq).2)
    (fun q hq => mobius_marker_abs_le hN hq wheel)
  exact h.trans_eq (by ring)

/-- The genuine marked right term against the left Fourier error. -/
theorem signed_error_l2 {N d a b : ℕ} {κ : ℝ} (hN : 8 ≤ N) (hd : 0 < d) (ha : a < d)
    {u ν : ℕ → ℝ} (hu : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hνOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hF : FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)))
    (hν : ∀ q ∈ Ioc N (2 * N), 0 ≤ ν q ∧ ν q ≤ blockLog N) (wheel : ℕ → Prop) :
    (∑ T ∈ range (4 * N + 1), signedRowError d a b u ν wheel T ^ 2) ≤
      16 * blockLog N ^ 10 * (N : ℝ) ^ (3 - 2 * κ) := by
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := weighted_error_l2 (b := b) hd ha (Real.rpow_nonneg hNpos.le _)
    (show 0 ≤ blockLog N from Real.log_natCast_nonneg (3 * N))
    (show 0 ≤ 4 * blockLog N ^ 4 by positivity)
    hu hνOut hF (fun q hq => (abs_of_nonneg (hν q hq).1).trans_le (hν q hq).2)
    (fun q hq => mobius_marker_abs_le hN hq wheel)
  have hpow : (N : ℝ) ^ (3 - 2 * κ) = ((N : ℝ) ^ (1 - κ)) ^ 2 * (N : ℝ) := by
    rw [show (3 - 2 * κ : ℝ) = (1 - κ) * (2 : ℕ) + 1 by push_cast; ring,
      Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le, Real.rpow_one]
  exact h.trans_eq (by rw [hpow]; ring)

noncomputable def signedLargeErrors (N d a b : ℕ) (u ν : ℕ → ℝ)
    (wheel : ℕ → Prop) (τ : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T => τ ≤ |signedRowError d a b u ν wheel T|)

private theorem card_abs_le_of_l2 {S : Finset ℕ} {f : ℕ → ℝ} {τ B : ℝ}
    (hτ : 0 < τ) (hF : (∑ T ∈ S, f T ^ 2) ≤ B) :
    (((S.filter (fun T => τ ≤ |f T|)).card : ℝ)) ≤ B / τ ^ 2 := by
  let E := S.filter (fun T => τ ≤ |f T|)
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
  calc
    (E.card : ℝ) * τ ^ 2 = ∑ _T ∈ E, τ ^ 2 := by simp
    _ ≤ ∑ T ∈ E, f T ^ 2 := by
      apply sum_le_sum
      intro T hT
      exact (pow_le_pow_left₀ hτ.le (mem_filter.mp hT).2 2).trans_eq (sq_abs _)
    _ ≤ ∑ T ∈ S, f T ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ B := hF

/-- A uniform finite tail estimate, with any chosen positive threshold. -/
theorem signed_error_exceptions {N d a b : ℕ} {κ τ : ℝ} (hN : 8 ≤ N)
    (hd : 0 < d) (ha : a < d) {u ν : ℕ → ℝ}
    (hu : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hνOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hF : FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)))
    (hν : ∀ q ∈ Ioc N (2 * N), 0 ≤ ν q ∧ ν q ≤ blockLog N) (wheel : ℕ → Prop) (hτ : 0 < τ) :
    ((signedLargeErrors N d a b u ν wheel τ).card : ℝ) ≤
      16 * blockLog N ^ 10 * (N : ℝ) ^ (3 - 2 * κ) / τ ^ 2 :=
  card_abs_le_of_l2 hτ (signed_error_l2 (b := b) hN hd ha hu hνOut hF hν wheel)

/-- The number of large signed left errors is power-saving, uniformly
over all fixed residue rows and all right-only wheels at each box scale. -/
theorem eventually_signed_error_exceptions {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (d a b : ℕ) (u ν : ℕ → ℝ) (wheel : ℕ → Prop),
        0 < d → a < d →
        (∀ q, q ∉ Ioc N (2 * N) → u q = 0) →
        (∀ q, q ∉ Ioc N (2 * N) → ν q = 0) →
        FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
        (∀ q ∈ Ioc N (2 * N), 0 ≤ ν q ∧ ν q ≤ blockLog N) →
        ((signedLargeErrors N d a b u ν wheel ((N : ℝ) ^ (1 - κ / 4))).card : ℝ) ≤
          (N : ℝ) ^ (1 - κ) := by
  have hLogSmall := ChenPrescribedProgressions.log_power_le 10 (half_pos hκ)
    (show (0 : ℝ) < 1 / (16 * 2 ^ 10) by norm_num)
  filter_upwards [eventually_ge_atTop (8 : ℕ), hLogSmall] with N hN hBudget
  intro d a b u ν wheel hd ha hu hνOut hF hν
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : ((3 * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast (show 3 * N ≤ N ^ 2 by rw [pow_two]; exact Nat.mul_le_mul_right N (by omega))
  have hLog : blockLog N ≤ 2 * Real.log (N : ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < 3 * N)) hB
    rw [Real.log_pow] at h
    simpa only [blockLog, Nat.cast_ofNat] using h
  have hL₀ : 0 ≤ blockLog N := Real.log_natCast_nonneg _
  have hCap : 16 * blockLog N ^ 10 ≤ (N : ℝ) ^ (κ / 2) := by
    calc
      _ ≤ 16 * (2 * Real.log (N : ℝ)) ^ 10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hLog 10) (by norm_num)
      _ = (16 * (2 : ℝ) ^ 10) * Real.log (N : ℝ) ^ 10 := by ring
      _ ≤ (16 * (2 : ℝ) ^ 10) * (1 / (16 * 2 ^ 10) * (N : ℝ) ^ (κ / 2)) :=
        mul_le_mul_of_nonneg_left hBudget (by positivity)
      _ = _ := by ring
  have hτ : 0 < (N : ℝ) ^ (1 - κ / 4) := Real.rpow_pos_of_pos hx _
  have hSquare : ((N : ℝ) ^ (1 - κ / 4)) ^ 2 = (N : ℝ) ^ (2 - κ / 2) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  refine (signed_error_exceptions (b := b) hN hd ha hu hνOut hF hν wheel hτ).trans ?_
  rw [hSquare]
  calc
    _ ≤ ((N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (3 - 2 * κ)) / (N : ℝ) ^ (2 - κ / 2) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
      exact mul_le_mul_of_nonneg_right hCap (Real.rpow_nonneg hx.le _)
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
      congr 1
      ring

#print axioms Chen39SignedFourier.eventually_signed_error_exceptions
#print axioms Chen39SignedFourier.masked_signed_right_support
#print axioms Chen39SignedFourier.signed_right_energy
#print axioms Chen39SignedFourier.signed_error_l2
#print axioms Chen39SignedFourier.signed_error_exceptions

end Chen39SignedFourier

