import ChenSeventeenProgressions

/-!
The finite count argument below is adapted from the fast-sol contribution
`ChenSeventeenProgressions.right_chens_log_two`. It uses the same masked
logarithmic block and window lemmas. The upstream sieve arguments in
`Conjectures.Goldbach.ChenPrescribedProgressions` are Apache-2.0.
The new step is to absorb all modulus-dependent thresholds simultaneously.
-/

namespace ChenUniformResidue

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open Chen39NextPositive ChenSeventeenProgressions ChenPrescribedProgressions
open scoped BigOperators Classical Topology

open private ChenSeventeenProgressions.masked_logarithmic_block
  ChenSeventeenProgressions.upperBand ChenSeventeenProgressions.upperBand_size
  ChenSeventeenProgressions.upperBand_geometry ChenSeventeenProgressions.masked_error_energy
  ChenSeventeenProgressions.sum_abs_le_quarter
  ChenSeventeenProgressions.sum_convolution_le_right_class from ChenSeventeenProgressions

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  from Conjectures.Goldbach.ChenPrescribedProgressions

open private Chen39NextPositive.scale_log_le_three_block_log from Chen39NextPositive

private def LogarithmicBlock (κ c J G e : ℝ) (N : ℕ) : Prop :=
    ∃ ν m u v : ℕ → ℝ,
      (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
      (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
      (∀ n, m n + u n - v n ≤ ν n) ∧
      (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
      (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
      (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
      (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
      ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 → T % d = (a + b) % d →
        c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
            (J * scaleLog N) ^ 4 +
          pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
          pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤ pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m)

set_option maxHeartbeats 800000 in
private theorem right_chens_log_two_finite {N d a : ℕ} {κ c J G e : ℝ}
    (hData : LogarithmicBlock κ c J G e N) (hc : 0 < c) (hJPos : 0 < J) (hG : 0 < G)
    (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d) (ha6 : a % 6 = 5)
    (hcop : (a * (a + 2)).Coprime d)
    (hN : 8 * d ≤ N) (hLogN : 1 ≤ Real.log (N : ℝ))
    (hModN : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ))
    (hErrorsN : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e))
    (hSmall : scaleLog N ^ 2 ≤ c / (3 * (d : ℝ) * J ^ 4) * (N : ℝ) ^ e) :
    (c / (96 * J ^ 4 * G)) * (N : ℝ) / ((d : ℝ) ^ 2 * scaleLog N ^ 2) ≤
      ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨ν, m, u, v, hPos, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hData
  let S := ChenSeventeenProgressions.upperBand N d a
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let b : ℝ := c / (3 * (d : ℝ) * J ^ 4)
  let H := b * (N : ℝ) / D ^ 2
  let E₁ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a ν)
  let E₂ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a m)
  have hNPos : 0 < N := by omega
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hD : 0 < D := scale_log_pos N
  have hH : 0 ≤ H := by dsimp [H, b]; positivity
  have hL : 1 ≤ L := hLogN.trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hFloor : H ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := Chen39NextPositive.scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
        dsimp only [H, b]
        push_cast
        field_simp [hdR.ne', hJPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hHLower : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (b * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = b * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) := ChenSeventeenProgressions.upperBand_size hd hN
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hHi := (ChenSeventeenProgressions.upperBand_geometry hd hN hT).2.1
    exact mem_range.mpr (by omega)
  have hνPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ ν n ∧ ν n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at h
    exact ⟨(hPos n).1, by linarith only [h, (hPos n).2.1]⟩
  have hmPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ m n ∧ m n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at h
    exact ⟨(hPos n).2.1, by linarith only [h, (hPos n).1]⟩
  have hErr₁ := ChenSeventeenProgressions.masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := ChenSeventeenProgressions.masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hQuarter₁ := ChenSeventeenProgressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₁ hErr₁
  have hQuarter₂ := ChenSeventeenProgressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₂ hErr₂
  have hLowerError (E : ℕ → ℝ) (hE : (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4) :
      -((S.card : ℝ) * H / 4) ≤ ∑ T ∈ S, E T := by
    calc
      _ ≤ -((S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4) :=
        neg_le_neg (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHLower (Nat.cast_nonneg _)) (by norm_num))
      _ ≤ -(∑ T ∈ S, |E T|) := neg_le_neg hE
      _ = ∑ T ∈ S, -|E T| := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun T _ => neg_abs_le _
  have hcop' : Nat.Coprime (a * (a + 2) * a * (a + 2)) d := by
    rw [show a * (a + 2) * a * (a + 2) = (a * (a + 2)) * (a * (a + 2)) by ring]
    exact hcop.mul_left hcop
  have hRow (T : ℕ) (hT : T ∈ S) : H + E₁ T + E₂ T ≤ pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    obtain ⟨hFirst, hLast, hRem⟩ := ChenSeventeenProgressions.upperBand_geometry hd hN hT
    have hSix : T % 6 = 4 := by
      have h6 := (show T ≡ a + a [MOD d] from hRem).of_dvd h6d
      change T % 6 = (a + a) % 6 at h6
      omega
    have hM := hMain d a a T hd hModN ha ha hcop' (by omega) hLast hSix hRem
    have hSieve := ChenPrescribedProgressions.lower_sieve_pair_asym T d a a ν m u v (fun n => (hPos n).1)
      (fun n => (hPos n).2.1) hMinor
    dsimp only [E₁, E₂]
    linarith only [hSieve, hM, hFloor]
  have hRowSum : (S.card : ℝ) * H + (∑ T ∈ S, E₁ T) + (∑ T ∈ S, E₂ T) ≤
      ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    calc
      _ = ∑ T ∈ S, (H + E₁ T + E₂ T) := by rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / (16 * (d : ℝ)) ≤
      ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    have hHalf : (S.card : ℝ) * H / 2 ≤ ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
      linarith only [hRowSum, hLowerError E₁ hQuarter₁, hLowerError E₂ hQuarter₂]
    calc
      _ = ((N : ℝ) / (8 * (d : ℝ))) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCard hH) (by norm_num)
      _ ≤ _ := hHalf
  have hMask₀ (n : ℕ) : 0 ≤ ChenPrescribedProgressions.mask d a ν n := by
    unfold ChenPrescribedProgressions.mask
    split_ifs <;> first | exact (hPos n).1 | exact le_rfl
  have hMaskLe (n : ℕ) : ChenPrescribedProgressions.mask d a ν n ≤ ν n := by
    unfold ChenPrescribedProgressions.mask
    split_ifs <;> first | exact le_rfl | exact (hPos n).1
  have hMaskChen (n : ℕ) (h : ChenPrescribedProgressions.mask d a ν n ≠ 0) : IsChen n ∧ n % d = a := by
    by_cases hCong : Nat.mod n d = a
    · have hν : ν n ≠ 0 := by
        unfold ChenPrescribedProgressions.mask at h
        rwa [ite_eq_left hCong] at h
      exact ⟨(hChen n hν).2, hCong⟩
    · unfold ChenPrescribedProgressions.mask at h
      rw [ite_eq_right hCong] at h
      exact (h rfl).elim
  have hUpper := ChenSeventeenProgressions.sum_convolution_le_right_class N d a S
    (fun T hT => (ChenSeventeenProgressions.upperBand_geometry hd hN hT).1) (ChenPrescribedProgressions.mask d a ν) hMask₀
    (fun n hn => by simp [ChenPrescribedProgressions.mask, (hOut n hn).2.1]) hMaskChen
    (fun n => (hMaskLe n).trans (hWeight n)) ((sum_le_sum fun n _ => hMaskLe n).trans hMass)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * G * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / (16 * (d : ℝ)) := by
      dsimp only [H, b, D]
      field_simp [hdR.ne', (scale_log_pos N).ne', hJPos.ne', hG.ne']
      ring
    _ ≤ 2 * G * (N : ℝ) * ((rightClassChens N d a).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

private theorem mul_modulus_le_power {x d A θ β : ℝ} (hx : 0 < x) (hA : 0 ≤ A)
    (hd : d ≤ x ^ θ) (hPower : A ≤ x ^ (β - θ)) : A * d ≤ x ^ β := by
  calc
    _ ≤ A * x ^ θ := mul_le_mul_of_nonneg_left hd hA
    _ ≤ x ^ (β - θ) * x ^ θ := mul_le_mul_of_nonneg_right hPower (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

set_option maxHeartbeats 800000 in
/-- The original right half-window contains this many left Chen primes in
every admissible class of every modulus up to a fixed power of the scale.
The positive constant and the starting scale are independent of the class and modulus. -/
theorem right_chens_log_two_uniform :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (N : ℝ) ^ θ →
        a < d → a % 6 = 5 → (a * (a + 2)).Coprime d →
        C * (N : ℝ) / ((d : ℝ) ^ 2 * scaleLog N ^ 2) ≤ ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨κ, c, J, G, hκ, _, hc, hJ, hG, hBlock⟩ := ChenSeventeenProgressions.masked_logarithmic_block
  change ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, LogarithmicBlock κ c J G e N at hBlock
  let θ : ℝ := min (1 / 32) (κ / 4)
  let e : ℝ := κ / 3
  let K : ℝ := c / (3 * J ^ 4)
  have hJPos : 0 < J := zero_lt_one.trans_le hJ
  have hK : 0 < K := by dsimp [K]; positivity
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1 / 32 := min_le_left _ _
  have hθκ : θ ≤ κ / 4 := min_le_right _ _
  have he : 0 < e := by dsimp [e]; positivity
  have hSizeGap : 0 < 1 - θ := by linarith only [hθ₁]
  have hGap : 0 < 2 * κ - 4 * e - θ := by dsimp [e]; linarith only [hκ, hθκ]
  have hLogGap : 0 < e - θ := by dsimp [e]; linarith only [hκ, hθκ]
  refine ⟨θ, c / (96 * J ^ 4 * G), hθ, hθ₁, by positivity, eventually_atTop.mp ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hSize := (tendsto_rpow_atTop hSizeGap).comp hNat
  have hErrors := (tendsto_rpow_atTop hGap).comp hNat
  filter_upwards [hBlock e he, eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hSize.eventually_ge_atTop 8, hErrors.eventually_ge_atTop 128,
    eventually_scale_log_pow_le 2 hLogGap hK] with N hData hN₁ hLogN hSizeN hErrorsN hSmallN
  intro d a hd h6d hdN ha ha6 hcop
  have hx₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hx₁
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hSizeR : 8 * (d : ℝ) ≤ (N : ℝ) :=
    (mul_modulus_le_power hx (by norm_num) hdN hSizeN).trans_eq (Real.rpow_one _)
  have hSizeD : 8 * d ≤ N := by exact_mod_cast hSizeR
  have hModD := hdN.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hθ₁)
  have hErrorD := mul_modulus_le_power hx (by norm_num) hdN hErrorsN
  have hSmallD : scaleLog N ^ 2 ≤ c / (3 * (d : ℝ) * J ^ 4) * (N : ℝ) ^ e := by
    have hMult : scaleLog N ^ 2 * (d : ℝ) ≤ K * (N : ℝ) ^ e := by
      calc
        _ ≤ (K * (N : ℝ) ^ (e - θ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hSmallN hdR.le
        _ ≤ (K * (N : ℝ) ^ (e - θ)) * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_left hdN (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
    calc
      _ ≤ (K * (N : ℝ) ^ e) / (d : ℝ) := (le_div_iff₀ hdR).mpr hMult
      _ = _ := by dsimp only [K]; ring
  exact right_chens_log_two_finite hData hc hJPos hG hd h6d ha ha6 hcop
    hSizeD hLogN hModD hErrorD hSmallD

end ChenUniformResidue
