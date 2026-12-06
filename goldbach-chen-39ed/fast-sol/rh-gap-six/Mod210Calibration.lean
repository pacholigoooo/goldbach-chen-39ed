import Conjectures.Goldbach.ChenPrescribedProgressions

/-! The ordinary Chen block's own calibration forces reference mass in subclasses
of 11 and 17 modulo 30 in which the shifted endpoint `q + 6` is composite. -/

namespace Chen39GRHAudit

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open scoped Classical

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask
  ChenPrescribedProgressions.primeSum_eq_sum ChenPrescribedProgressions.block_saving_mod
  from Conjectures.Goldbach.ChenPrescribedProgressions

private theorem mass_of_same_row_calibration {N T b : ℕ} {e : ℝ} {m : ℕ → ℝ}
    (hN : 0 < N) (hm : ∀ q, 0 ≤ m q)
    (hout : ∀ q, q ∉ Ioc N (2 * N) → m q = 0)
    (hcap : ∀ q ∈ Ioc N (2 * N), m q ≤ (N : ℝ) ^ e)
    (hpair : (N : ℝ) ^ (1 - e) / 210 ≤
      pairValue T (ChenPrescribedProgressions.mask 210 b m) (ChenPrescribedProgressions.mask 210 b m)) :
    (N : ℝ) ^ (1 - 2 * e) / 210 ≤ ∑ q ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask 210 b m q := by
  let I := Ioc N (2 * N)
  let w := ChenPrescribedProgressions.mask 210 b m
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he : 0 < (N : ℝ) ^ e := Real.rpow_pos_of_pos hN' _
  have hw₀ (q : ℕ) : 0 ≤ w q := by
    by_cases hq : q.mod 210 = b <;> simp [w, ChenPrescribedProgressions.mask, hq, hm q]
  have hwout (q : ℕ) (hq : q ∉ I) : w q = 0 := by simp [w, ChenPrescribedProgressions.mask, hout q hq]
  have hwcap (q : ℕ) : w q ≤ (N : ℝ) ^ e := by
    by_cases hq : q.mod 210 = b
    · by_cases hi : q ∈ I
      · simpa [w, ChenPrescribedProgressions.mask, hq] using hcap q hi
      · rw [hwout q hi]
        exact he.le
    · simp [w, ChenPrescribedProgressions.mask, hq, he.le]
  have hsum : (∑ q ∈ range (T + 1), w q) ≤ ∑ q ∈ I, w q := by
    let J := (range (T + 1)).filter (· ∈ I)
    have heq : ∑ q ∈ J, w q = ∑ q ∈ range (T + 1), w q := by
      apply sum_subset (filter_subset _ _)
      intro q hrange hq
      apply hwout q
      intro hi
      exact hq (mem_filter.mpr ⟨hrange, hi⟩)
    rw [← heq]
    exact sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.mp hq).2) (fun q _ _ => hw₀ q)
  have hlim : pairValue T w w ≤ (∑ q ∈ I, w q) * (N : ℝ) ^ e := by
    have hterm : ∀ q, w q * w (T - q) ≤ w q * (N : ℝ) ^ e :=
      fun q => mul_le_mul_of_nonneg_left (hwcap (T - q)) (hw₀ q)
    calc
      _ ≤ ∑ q ∈ range (T + 1), w q * (N : ℝ) ^ e := sum_le_sum (fun q _ => hterm q)
      _ = (∑ q ∈ range (T + 1), w q) * (N : ℝ) ^ e := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum he.le
  apply le_of_mul_le_mul_right _ he
  rw [div_mul_eq_mul_div, ← Real.rpow_add hN', show 1 - 2 * e + e = 1 - e by ring]
  exact hpair.trans hlim

theorem not_prime_shift_on_mod210 {N q b : ℕ} (hN : 2 ≤ N)
    (hq : q ∈ Ioc N (2 * N)) (hb : b = 71 ∨ b = 197) (hqb : q.mod 210 = b) :
    ¬ Nat.Prime (q + 6) := by
  intro hp
  change q % 210 = b at hqb
  have hd : 7 ∣ q + 6 := Nat.dvd_of_mod_eq_zero (by rcases hb with rfl | rfl <;> omega)
  have he : q + 6 = 7 := hp.dvd_iff_eq (by decide) |>.mp hd
  have hgt := (mem_Ioc.mp hq).1
  omega

private theorem fourier_error_dominates_mod210_mass {N b : ℕ} {m g : ℕ → ℝ} {rho M : ℝ}
    (hN : 2 ≤ N) (hb : b = 71 ∨ b = 197)
    (hg : ∀ q, g q ≠ 0 → Nat.Prime (q + 6))
    (hf : FourierBound (Ioc N (2 * N)) (fun q => rho * ChenPrescribedProgressions.mask 30 (b.mod 30) m q - g q) M) :
    rho * (∑ q ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask 210 b m q) ≤ M := by
  have hb' : b < 210 := by omega
  have hF := ChenPrescribedProgressions.fourier_mask (d := 210) (r := b) (by decide) hb' hf 0
  rw [ChenPrescribedProgressions.primeSum_eq_sum] at hF
  simp only [mul_zero, GoldbachTripleMomentCharacter.E, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hF
  have heq : (∑ q ∈ Ioc N (2 * N),
      (ChenPrescribedProgressions.mask 210 b (fun q => rho * ChenPrescribedProgressions.mask 30 (b.mod 30) m q - g q) q : ℂ)) =
      ((rho * (∑ q ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask 210 b m q) : ℝ) : ℂ) := by
    rw [mul_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro q hq
    by_cases hqb : q.mod 210 = b
    · have h30 : q.mod 30 = b.mod 30 := by
        change q % 30 = b % 30
        have hqb' : q % 210 = b := hqb
        rw [← Nat.mod_mod_of_dvd q (by decide : 30 ∣ 210), hqb']
      have hg0 : g q = 0 := by
        by_contra h
        exact not_prime_shift_on_mod210 hN hq hb hqb (hg q h)
      simp [ChenPrescribedProgressions.mask, hqb, h30, hg0]
    · simp [ChenPrescribedProgressions.mask, hqb]
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hF
  exact (le_abs_self _).trans hF

/-- In both residue rows, gain in the ordinary calibrated model forces a matching
loss for any gap-six-prime-supported right weight tested against that model. -/
theorem eventual_mod210_obstruction :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
      ∃ ν m u v : ℕ → ℝ,
        (∀ q, m q + u q - v q ≤ ν q) ∧
        FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
        ∀ b : ℕ, b = 71 ∨ b = 197 →
          ((N : ℝ) ^ (1 - 2 * e) / 210 ≤ ∑ q ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask 210 b m q) ∧
          ∀ (rho M : ℝ) (g : ℕ → ℝ), 0 ≤ rho →
            (∀ q, g q ≠ 0 → Nat.Prime (q + 6)) →
            FourierBound (Ioc N (2 * N)) (fun q => rho * ChenPrescribedProgressions.mask 30 (b.mod 30) m q - g q) M →
            rho * ((N : ℝ) ^ (1 - 2 * e) / 210) ≤ M := by
  obtain ⟨κ, hκ₀, hκ₁, hblock⟩ := ChenPrescribedProgressions.block_saving_mod
  refine ⟨κ, hκ₀, hκ₁, ?_⟩
  intro e he
  have h210 : ∀ᶠ N : ℕ in atTop, (210 : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 210
  filter_upwards [hblock e he, h210, eventually_ge_atTop (1000 : ℕ)] with N h hd hN
  obtain ⟨ν, m, u, v, h0, _, hminor, hout, hcap, hF, hcal⟩ := h
  refine ⟨ν, m, u, v, hminor, hF, ?_⟩
  intro b hb
  have ha : b < 210 := by omega
  have hc : Nat.Coprime (b * (b + 2) * b * (b + 2)) 210 := by
    rcases hb with rfl | rfl <;> decide
  let T := 210 * (N / 70) + 2 * b
  have hlow : 5 * (2 * N) ≤ 4 * T := by dsimp [T]; omega
  have hhigh : 4 * T ≤ 7 * (2 * N) := by dsimp [T]; omega
  have h6 : T % 6 = 4 := by dsimp [T]; rcases hb with rfl | rfl <;> omega
  have hmod : T % 210 = (b + b) % 210 := by dsimp [T]; omega
  have h := hcal 210 b b T (by decide) hd ha ha hc hlow hhigh h6 hmod
  have hp₁ : 0 ≤ pairValue T (ChenPrescribedProgressions.mask 210 b v) (ChenPrescribedProgressions.mask 210 b ν) := by
    apply sum_nonneg
    intro q _
    apply mul_nonneg
    · by_cases hq : q.mod 210 = b <;> simp [ChenPrescribedProgressions.mask, hq, (h0 q).2.2]
    · by_cases hq : (T - q).mod 210 = b <;> simp [ChenPrescribedProgressions.mask, hq, (h0 (T - q)).1]
  have hp₂ : 0 ≤ pairValue T (ChenPrescribedProgressions.mask 210 b v) (ChenPrescribedProgressions.mask 210 b m) := by
    apply sum_nonneg
    intro q _
    apply mul_nonneg
    · by_cases hq : q.mod 210 = b <;> simp [ChenPrescribedProgressions.mask, hq, (h0 q).2.2]
    · by_cases hq : (T - q).mod 210 = b <;> simp [ChenPrescribedProgressions.mask, hq, (h0 (T - q)).2.1]
  have hpair : (N : ℝ) ^ (1 - e) / 210 ≤ pairValue T (ChenPrescribedProgressions.mask 210 b m) (ChenPrescribedProgressions.mask 210 b m) := by
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, hp₁, hp₂]
  have hmCap (q : ℕ) (hq : q ∈ Ioc N (2 * N)) : m q ≤ (N : ℝ) ^ e := by
    linarith only [(h0 q).1, le_abs_self (ν q + m q), (hcap q hq).2]
  have hmMass := mass_of_same_row_calibration (by omega : 0 < N) (fun q => (h0 q).2.1)
    (fun q hq => (hout q hq).2.2) hmCap hpair
  refine ⟨hmMass, ?_⟩
  intro rho M g hrho hg hf
  exact (mul_le_mul_of_nonneg_left hmMass hrho).trans
    (fourier_error_dominates_mod210_mass (by omega) hb hg hf)

end Chen39GRHAudit

#print axioms Chen39GRHAudit.not_prime_shift_on_mod210
#print axioms Chen39GRHAudit.eventual_mod210_obstruction
