import ChenSeventeenProgressions

/-!
The masked logarithmic block gives the same genuine Chen weight for every
admissible row of every sufficiently small power-sized modulus. Here the
conclusion keeps the full-block mass in each row. The proof adapts the
Apache-2.0 masked block and the right-window sum in
`ChenSeventeenProgressions` and retains uniformity in the modulus.
-/

namespace ChenNearRightUniformMass

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor Chen39NextPositive
open scoped Classical Topology

open private ChenSeventeenProgressions.masked_logarithmic_block
  ChenSeventeenProgressions.upperBand ChenSeventeenProgressions.upperBand_size
  ChenSeventeenProgressions.upperBand_geometry ChenSeventeenProgressions.masked_error_energy
  ChenSeventeenProgressions.sum_abs_le_quarter from ChenSeventeenProgressions
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39NextPositive.convolution_as_pairs Chen39NextPositive.scale_log_le_three_block_log
  from Chen39NextPositive

private theorem sum_pair_le_mass_sq {N : ℕ} (S : Finset ℕ) (ν : ℕ → ℝ)
    (hν : ∀ p, 0 ≤ ν p) (hOut : ∀ p ∉ Ioc N (2 * N), ν p = 0) :
    (∑ T ∈ S, pairValue T ν ν) ≤ (∑ p ∈ Ioc N (2 * N), ν p) ^ 2 := by
  let I := Ioc N (2 * N)
  have hReindex : (∑ T ∈ S, pairValue T ν ν) =
      ∑ p ∈ I, ∑ q ∈ I, if p + q ∈ S then ν p * ν q else 0 := by
    simp_rw [← Chen39NextPositive.convolution_as_pairs _ I ν ν hOut hOut]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    simp
  rw [hReindex, pow_two, sum_mul_sum]
  exact sum_le_sum fun p _ => sum_le_sum fun q _ => by
    split_ifs
    · rfl
    · exact mul_nonneg (hν p) (hν q)

set_option maxHeartbeats 900000 in
/-- Uniform logarithmic row mass for one nonnegative genuine Chen weight. -/
theorem uniform_masked_block_mass :
    ∃ β c : ℝ, 0 < β ∧ β ≤ 1 / 64 ∧ 0 < c ∧
      ∀ᶠ N : ℕ in atTop, ∃ ν : ℕ → ℝ,
        (∀ p, 0 ≤ ν p ∧ ν p ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
        (∀ p, ν p ≠ 0 → p ∈ Ioc N (2 * N) ∧ IsChen p) ∧
        ∀ d a : ℕ, 0 < d → (d : ℝ) ≤ (N : ℝ) ^ β → 6 ∣ d → a < d → a % 6 = 5 →
          (a * (a + 2)).Coprime d → c * (N : ℝ) / ((d : ℝ) * scaleLog N) ≤
            ∑ p ∈ Ioc N (2 * N), if p % d = a then ν p else 0 := by
  obtain ⟨κ, c, J, _, hκ, hκ', hc, hJ, _, hBlock⟩ :=
    ChenSeventeenProgressions.masked_logarithmic_block
  let e : ℝ := κ / 8
  let β : ℝ := κ / 16
  have he : 0 < e := by dsimp [e]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ' : β ≤ 1 / 64 := by dsimp [β]; linarith only [hκ']
  have heβ : 0 < e - β := by dsimp [e, β]; linarith only [hκ]
  have hSizeExp : 0 < 1 - β := by linarith only [hβ']
  have hErrExp : 0 < 2 * κ - 4 * e - β := by dsimp [e, β]; linarith only [hκ]
  have hJPos : 0 < J := zero_lt_one.trans_le hJ
  let b₀ : ℝ := c / (3 * J ^ 4)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  let c' := Real.sqrt (b₀ / 16)
  have hc' : 0 < c' := Real.sqrt_pos.mpr (by positivity)
  refine ⟨β, c', hβ, hβ', hc', ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hGrow {s : ℝ} (hs : 0 < s) : Tendsto (fun N : ℕ => (N : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    (hGrow hSizeExp).eventually_ge_atTop 8, (hGrow hErrExp).eventually_ge_atTop 128,
    eventually_scale_log_pow_le 2 heβ hb₀] with N hData hOne hLogN hSizeN hErrN hSmallN
  obtain ⟨ν, m, u, v, hPos, hChen, hMinor, hOut, hPoint, hFourier, hWeight, _, hMain⟩ := hData
  refine ⟨ν, fun n => ⟨(hPos n).1, hWeight n⟩, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, (hChen n hn).2⟩
    by_contra hNot
    exact hn (hOut n hNot).2.1
  intro d a hd hdN h6d ha ha6 hcop
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hOne
  have hSizeR : 8 * (d : ℝ) ≤ (N : ℝ) := by
    calc
      _ ≤ 8 * (N : ℝ) ^ β := mul_le_mul_of_nonneg_left hdN (by norm_num)
      _ ≤ (N : ℝ) ^ (1 - β) * (N : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right hSizeN (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hSize : 8 * d ≤ N := by exact_mod_cast hSizeR
  have hGapN : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e) := by
    calc
      _ ≤ 128 * (N : ℝ) ^ β := mul_le_mul_of_nonneg_left hdN (by norm_num)
      _ ≤ (N : ℝ) ^ (2 * κ - 4 * e - β) * (N : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right hErrN (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hModN : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) := hdN.trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hOne) (by linarith only [hβ']))
  let S := ChenSeventeenProgressions.upperBand N d a
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let b := b₀ / (d : ℝ)
  let H := b * (N : ℝ) / D ^ 2
  let E₁ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a ν)
  let E₂ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a m)
  have hD : 0 < D := scale_log_pos N
  have hb : 0 < b := div_pos hb₀ hdR
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hL : 1 ≤ L := (show 1 ≤ Real.log (N : ℝ) from hLogN).trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hFloor : H ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := Chen39NextPositive.scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
        dsimp only [H, b, b₀]
        push_cast
        field_simp [hdR.ne', hJPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hSmall : D ^ 2 ≤ b * (N : ℝ) ^ e := by
    have hProduct : (d : ℝ) * D ^ 2 ≤ b₀ * (N : ℝ) ^ e := by
      calc
        _ ≤ (N : ℝ) ^ β * (b₀ * (N : ℝ) ^ (e - β)) :=
          mul_le_mul hdN hSmallN (sq_nonneg D) (by positivity)
        _ = b₀ * ((N : ℝ) ^ (e - β) * (N : ℝ) ^ β) := by ring
        _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]
    calc
      _ = ((d : ℝ) * D ^ 2) / (d : ℝ) := by field_simp [hdR.ne']
      _ ≤ (b₀ * (N : ℝ) ^ e) / (d : ℝ) := div_le_div_of_nonneg_right hProduct hdR.le
      _ = _ := by dsimp only [b]; ring
  have hHLower : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (b * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = b * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) :=
    ChenSeventeenProgressions.upperBand_size hd hSize
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hh := (ChenSeventeenProgressions.upperBand_geometry hd hSize hT).2.1
    exact mem_range.mpr (by omega)
  have hνPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ ν n ∧ ν n ≤ (N : ℝ) ^ e := by
    intro n hn
    have hh := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at hh
    exact ⟨(hPos n).1, by linarith only [hh, (hPos n).2.1]⟩
  have hmPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ m n ∧ m n ≤ (N : ℝ) ^ e := by
    intro n hn
    have hh := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at hh
    exact ⟨(hPos n).2.1, by linarith only [hh, (hPos n).1]⟩
  have hErr₁ := ChenSeventeenProgressions.masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := ChenSeventeenProgressions.masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hQuarter₁ := ChenSeventeenProgressions.sum_abs_le_quarter hOne hd hCard hGapN E₁ hErr₁
  have hQuarter₂ := ChenSeventeenProgressions.sum_abs_le_quarter hOne hd hCard hGapN E₂ hErr₂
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
  let w := ChenPrescribedProgressions.mask d a ν
  have hRow (T : ℕ) (hT : T ∈ S) : H + E₁ T + E₂ T ≤ pairValue T w w := by
    obtain ⟨hFirst, hLast, hRem⟩ := ChenSeventeenProgressions.upperBand_geometry hd hSize hT
    have hSix : T % 6 = 4 := by
      have h := (show T ≡ a + a [MOD d] from hRem).of_dvd h6d
      change T % 6 = (a + a) % 6 at h
      omega
    have hM := hMain d a a T hd hModN ha ha hcop' (by omega) hLast hSix hRem
    have hSieve := ChenPrescribedProgressions.lower_sieve_pair_asym T d a a ν m u v (fun n => (hPos n).1)
      (fun n => (hPos n).2.1) hMinor
    dsimp only [E₁, E₂, w]
    linarith only [hSieve, hM, hFloor]
  have hRowSum : (S.card : ℝ) * H + (∑ T ∈ S, E₁ T) + (∑ T ∈ S, E₂ T) ≤
      ∑ T ∈ S, pairValue T w w := by
    calc
      _ = ∑ T ∈ S, (H + E₁ T + E₂ T) := by rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / (16 * (d : ℝ)) ≤ ∑ T ∈ S, pairValue T w w := by
    calc
      _ = ((N : ℝ) / (8 * (d : ℝ))) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCard hH) (by norm_num)
      _ ≤ _ := by linarith only [hRowSum, hLowerError E₁ hQuarter₁, hLowerError E₂ hQuarter₂]
  have hw (p : ℕ) : 0 ≤ w p := by
    unfold w ChenPrescribedProgressions.mask
    split_ifs <;> first | exact (hPos p).1 | exact le_rfl
  have hwOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : w p = 0 := by
    simp [w, ChenPrescribedProgressions.mask, (hOut p hp).2.1]
  change c' * (N : ℝ) / ((d : ℝ) * D) ≤ ∑ p ∈ Ioc N (2 * N), w p
  apply (sq_le_sq₀ (by positivity) (sum_nonneg fun p _ => hw p)).mp
  calc
    _ = (N : ℝ) * H / (16 * (d : ℝ)) := by
      rw [div_pow, mul_pow, show c' ^ 2 = b₀ / 16 from Real.sq_sqrt (by positivity)]
      dsimp only [H, b]
      field_simp [hdR.ne', hD.ne']
    _ ≤ _ := hMainLo.trans (sum_pair_le_mass_sq S w hw hwOut)

/-- Mass for a union of permitted residues, with the same uniform row constant. -/
theorem uniform_masked_union_mass :
    ∃ β c : ℝ, 0 < β ∧ β ≤ 1 / 64 ∧ 0 < c ∧
      ∀ᶠ N : ℕ in atTop, ∃ ν : ℕ → ℝ,
        (∀ p, 0 ≤ ν p ∧ ν p ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
        (∀ p, ν p ≠ 0 → p ∈ Ioc N (2 * N) ∧ IsChen p) ∧
        ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (N : ℝ) ^ β → 6 ∣ d →
          ∀ A : Finset ℕ, (∀ a ∈ A, a < d ∧ a % 6 = 5 ∧ (a * (a + 2)).Coprime d) →
            (A.card : ℝ) * (c * (N : ℝ) / ((d : ℝ) * scaleLog N)) ≤
              ∑ p ∈ Ioc N (2 * N), if p % d ∈ A then ν p else 0 := by
  obtain ⟨β, c, hβ, hβ', hc, hMass⟩ := uniform_masked_block_mass
  refine ⟨β, c, hβ, hβ', hc, hMass.mono ?_⟩
  intro N h
  obtain ⟨ν, hBounds, hSupport, hRows⟩ := h
  refine ⟨ν, hBounds, hSupport, ?_⟩
  intro d hd hdN h6d A hA
  calc
    _ = ∑ _a ∈ A, c * (N : ℝ) / ((d : ℝ) * scaleLog N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ A, ∑ p ∈ Ioc N (2 * N), if p % d = a then ν p else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hSmall, hSix, hCop⟩ := hA a ha
      exact hRows d a hd hdN h6d hSmall hSix hCop
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      simp [eq_comm]

#print axioms uniform_masked_block_mass
#print axioms uniform_masked_union_mass

end ChenNearRightUniformMass
