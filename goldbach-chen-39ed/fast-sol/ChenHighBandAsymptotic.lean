import ChenBalancedSemiprimeDebit
import ChenPrimeBandHarmonics
import ChenSquareTailLittleO

namespace ChenHighBandAsymptotic

open Finset Filter ChenSquareTailLittleO
open scoped Classical

open private ChenSquareTailLittleO.eventually_log_pow_le_rpow from ChenSquareTailLittleO

noncomputable def highCut (X Y : ℕ) : ℕ := ⌈(X : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ)⌉₊

private theorem log_high_cut_ge {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    (1 / 2 : ℝ) * Real.log (X : ℝ) - Real.log (Y : ℝ) ≤ Real.log (highCut X Y : ℝ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hy : 0 < (Y : ℝ) := Nat.cast_pos.mpr hY
  have hs := Real.rpow_pos_of_pos hx (1 / 2 : ℝ)
  have h := Real.log_le_log (div_pos hs hy) (Nat.le_ceil ((X : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ)))
  rw [Real.log_div hs.ne' hy.ne', Real.log_rpow hx] at h
  exact h

private theorem sqrt_bound {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤ 2 * X) :
    ((n + 6).sqrt : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
  calc
    _ ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.sqrt_le' (n + 6)
    _ ≤ 4 * (X : ℝ) := by exact_mod_cast (show n + 6 ≤ 4 * X by omega)
    _ = (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx]
      norm_num

/-- The reciprocal sum at the upper end, with the same moving cutoff used
for the lower end. This only needs a logarithmic restriction on Y. -/
theorem high_band_geometry {α : ℝ} (hα : α < 1 / 4) {X n w Y : ℕ}
    (hX : 4 ≤ X) (hn : n ≤ 2 * X) (hY : 1 ≤ Y)
    (hG : 1 ≤ Real.log (Real.log (X : ℝ)))
    (hWY : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) / logLogFactor X ^ 7)
    (hw : (w : ℝ) ≤ (X : ℝ) ^ α) (keep : ℕ → Prop) :
    w < highCut X Y ∧
      (∑ r ∈ ChenBalancedSemiprimeDebit.primeBand (highCut X Y) (n + 6) keep, 1 / (r : ℝ)) ≤
        4 * Real.log 4 * (1 / logLogFactor X ^ 7 + 2 / Real.log (X : ℝ)) := by
  let ℓ := Real.log (X : ℝ)
  let G := logLogFactor X
  let L := highCut X Y
  let U := (n + 6).sqrt
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hG2 : 2 ≤ G := by dsimp [G, logLogFactor]; linarith
  have hG7 : (4 : ℝ) ≤ G ^ 7 :=
    (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 7).trans (pow_le_pow_left₀ (by norm_num) hG2 _)
  have hYQuarter : Real.log (Y : ℝ) ≤ ℓ / 4 :=
    hWY.trans (div_le_div_of_nonneg_left hℓ.le (by norm_num) hG7)
  have hLogL : (1 / 2 : ℝ) * ℓ - Real.log (Y : ℝ) ≤ Real.log (L : ℝ) :=
    log_high_cut_ge (by omega) hY
  have hLogL' : ℓ / 4 ≤ Real.log (L : ℝ) := by linarith
  have hLPos : 0 < Real.log (L : ℝ) := (by positivity : 0 < ℓ / 4).trans_le hLogL'
  have hL2 : 2 ≤ L := by
    by_contra! hSmall
    have h := Real.log_nonpos (Nat.cast_nonneg L) (Nat.cast_le.mpr (by omega : L ≤ 1))
    linarith only [h, hLPos]
  have hwL : w < L := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hw.trans_lt ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hx α)
      (Nat.cast_pos.mpr (by omega : 0 < L))).mp ?_)
    rw [Real.log_rpow hx]
    exact (mul_lt_mul_of_pos_right hα hℓ).trans_le (by linarith only [hLogL'])
  have hUpos : 0 < U := by
    have h := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ n + 6)
    exact h
  have hULog : Real.log (U : ℝ) ≤ Real.log 2 + (1 / 2 : ℝ) * ℓ := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hUpos) (sqrt_bound (by omega : 3 ≤ X) hn)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at h
    exact h
  have hWidth : 1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 2 + ℓ / G ^ 7 := by
    linarith only [hULog, hLogL, hWY, Real.log_two_lt_d9]
  refine ⟨hwL, ?_⟩
  by_cases hLU : L ≤ U
  · have hSub : ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep ⊆
        ChenPrimeBandHarmonics.primeBand L U := by
      intro p hp
      obtain ⟨hpR, hpP, _⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpR, hpP⟩
    have hFour : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hN : 0 ≤ 2 + ℓ / G ^ 7 := by positivity
    calc
      _ ≤ ∑ p ∈ ChenPrimeBandHarmonics.primeBand L U, 1 / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) / Real.log (L : ℝ) :=
        ChenPrimeBandHarmonics.sum_inv_primeBand_le hL2 hLU
      _ ≤ Real.log 4 * (2 + ℓ / G ^ 7) / Real.log (L : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth hFour.le) hLPos.le
      _ ≤ Real.log 4 * (2 + ℓ / G ^ 7) / (ℓ / 4) :=
        div_le_div_of_nonneg_left (mul_nonneg hFour.le hN) (by positivity) hLogL'
      _ = _ := by
        change Real.log 4 * (2 + ℓ / G ^ 7) / (ℓ / 4) = 4 * Real.log 4 * (1 / G ^ 7 + 2 / ℓ)
        field_simp [hℓ.ne', (show G ≠ 0 by linarith)]
        ring
  · have hEmpty : ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hp).1
      exact hLU (hLo.trans hHi)
    change (∑ r ∈ ChenBalancedSemiprimeDebit.primeBand L (n + 6) keep, 1 / (r : ℝ)) ≤
      4 * Real.log 4 * (1 / G ^ 7 + 2 / ℓ)
    rw [hEmpty, sum_empty]
    positivity

/-- Consume the finite high-band bound after a common six-root density
estimate. The power restriction pays for the second label's rounding. -/
theorem high_budget_uniform_little_o {α C K : ℝ} (hExp : 4129 * α < 1 / 2)
    (hC : 0 < C) (hK : 0 < K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n w : ℕ, n ≤ 2 * X → 1 ≤ w → (w : ℝ) ≤ (X : ℝ) ^ α →
      ∀ V H : ℝ, 0 ≤ V → V ≤ 1 → V ≤ C * logLogFactor X ^ 6 / Real.log (X : ℝ) ^ 6 → 0 ≤ H →
      H ≤ 4 * Real.log 4 * (1 / logLogFactor X ^ 7 + 2 / Real.log (X : ℝ)) →
      K * ((n : ℝ) * V * Real.log ((n + 8 : ℕ) : ℝ) ^ 4 * H +
        ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * Real.log ((n + 8 : ℕ) : ℝ) ^ 4) ≤
      ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  intro ε hε
  let J := 128 * C * Real.log 4
  let d := ε / (2 * K * J)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  let a : ℝ := 1 / 2 - 4129 * α
  have ha : 0 < a := sub_pos.mpr hExp
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hLogLog := Real.tendsto_log_atTop.comp hLog
  have hSmall := ChenSquareTailLittleO.eventually_log_pow_le_rpow hLog 6 (show (0 : ℝ) < 1 by norm_num)
    (show 0 < (d / 4) / (2 : ℝ) ^ 6 by positivity)
  have hPow := ChenSquareTailLittleO.eventually_log_pow_le_rpow hCast 6 ha (show 0 < ε / (128 * K) by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLogLog.eventually_ge_atTop 1,
    hLogLog.eventually_ge_atTop (2 / d), hSmall, hPow] with X hX hLL hSize hSmallX hPowX n w hn hw hwX V H hV hV₁ hVb hH hHb
  let x : ℝ := X
  let ℓ := Real.log x
  let G := logLogFactor X
  let b := Real.log ((n + 8 : ℕ) : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 < ℓ := Real.log_pos (by
    change (1 : ℝ) < (X : ℝ)
    exact_mod_cast (show 1 < X by omega))
  change 1 ≤ Real.log ℓ at hLL
  change 2 / d ≤ Real.log ℓ at hSize
  have hG : 0 < G := by dsimp [G, logLogFactor]; linarith
  have hInv : 1 / G ≤ d / 2 := by
    have hScale : 2 ≤ d * G := by
      have hh := (div_le_iff₀ hd).mp hSize
      have hAdd : Real.log ℓ ≤ G := by dsimp [G, logLogFactor]; linarith
      exact hh.trans ((mul_le_mul_of_nonneg_right hAdd hd.le).trans_eq (mul_comm _ _))
    apply (div_le_iff₀ hG).mpr
    linarith only [hScale]
  have hLogLoss : G ^ 6 / ℓ ≤ d / 4 := by
    have hbound : G ≤ 2 * Real.log ℓ := by dsimp [G, logLogFactor]; linarith only [hLL]
    change Real.log ℓ ^ 6 ≤ (d / 4) / (2 : ℝ) ^ 6 * ℓ ^ (1 : ℝ) at hSmallX
    rw [Real.rpow_one] at hSmallX
    apply (div_le_iff₀ hℓ).mpr
    calc
      _ ≤ (2 * Real.log ℓ) ^ 6 := pow_le_pow_left₀ hG.le hbound _
      _ = (2 : ℝ) ^ 6 * Real.log ℓ ^ 6 := mul_pow ..
      _ ≤ _ := (mul_le_mul_of_nonneg_left hSmallX (by positivity)).trans_eq (by ring)
  have hCombine : 1 / G + 2 * G ^ 6 / ℓ ≤ d := by
    calc
      _ = 1 / G + 2 * (G ^ 6 / ℓ) := by ring
      _ ≤ d / 2 + 2 * (d / 4) := add_le_add hInv (mul_le_mul_of_nonneg_left hLogLoss (by norm_num))
      _ = d := by ring
  have hnRe : (n : ℝ) ≤ 2 * x := by
    change (n : ℝ) ≤ 2 * (X : ℝ)
    exact_mod_cast hn
  have hx4 : (4 : ℝ) ≤ x := Nat.cast_le.mpr hX
  have hb₀ : 0 ≤ b := Real.log_natCast_nonneg _
  have hb : b ≤ 2 * ℓ := by
    have hSizeB : ((n + 8 : ℕ) : ℝ) ≤ x ^ 2 := by
      push_cast
      nlinarith only [hnRe, hx4, mul_nonneg (show 0 ≤ x - 4 by linarith) hx.le]
    have hh := Real.log_le_log (by positivity : 0 < ((n + 8 : ℕ) : ℝ)) hSizeB
    rwa [Real.log_pow, Nat.cast_ofNat] at hh
  have hb4 : b ^ 4 ≤ (2 * ℓ) ^ 4 := pow_le_pow_left₀ hb₀ hb _
  have hMain : (n : ℝ) * V * b ^ 4 * H ≤ J * (x / ℓ ^ 2) * d := by
    calc
      _ ≤ (2 * x) * (C * G ^ 6 / ℓ ^ 6) * (2 * ℓ) ^ 4 *
          (4 * Real.log 4 * (1 / G ^ 7 + 2 / ℓ)) := by gcongr
      _ = J * (x / ℓ ^ 2) * (1 / G + 2 * G ^ 6 / ℓ) := by
        dsimp only [J]
        field_simp [hG.ne', hℓ.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCombine (by positivity)
  have hwPow : (1 : ℝ) ≤ (w : ℝ) ^ 4128 := one_le_pow₀ (Nat.one_le_cast.mpr hw)
  have hWE : (w : ℝ) * (V + (w : ℝ) ^ 4128) ≤ 2 * (w : ℝ) ^ 4129 := by
    calc
      _ ≤ (w : ℝ) * (2 * (w : ℝ) ^ 4128) :=
        mul_le_mul_of_nonneg_left (by linarith only [hV₁, hwPow]) (Nat.cast_nonneg w)
      _ = _ := by rw [show 4129 = 4128 + 1 by decide, pow_succ]; ring
  have hwP : (w : ℝ) ^ 4129 ≤ x ^ (4129 * α) := by
    calc
      _ ≤ (x ^ α) ^ 4129 := pow_le_pow_left₀ (Nat.cast_nonneg w) hwX _
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, mul_comm α]
  have hErr : ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * b ^ 4 ≤
      64 * (x / ℓ ^ 2) * (ε / (128 * K)) := by
    calc
      _ = ((n + 6).sqrt : ℝ) * ((w : ℝ) * (V + (w : ℝ) ^ 4128)) * b ^ 4 := by ring
      _ ≤ (2 * x ^ (1 / 2 : ℝ)) * (2 * x ^ (4129 * α)) * (2 * ℓ) ^ 4 := by
        exact mul_le_mul (mul_le_mul (sqrt_bound (by omega : 3 ≤ X) hn)
          (hWE.trans (mul_le_mul_of_nonneg_left hwP (by norm_num))) (by positivity) (by positivity))
          hb4 (pow_nonneg hb₀ _) (by positivity)
      _ = 64 * (x ^ (1 / 2 : ℝ) * x ^ (4129 * α)) * ℓ ^ 4 := by ring
      _ = 64 * (x / ℓ ^ 2) * (ℓ ^ 6 / x ^ a) := by
        have hxSum : x ^ (1 / 2 : ℝ) * x ^ (4129 * α) = x / x ^ a := by
          calc
            _ = x ^ (1 - a) := by rw [← Real.rpow_add hx]; congr 1; dsimp only [a]; ring
            _ = _ := by rw [Real.rpow_sub hx, Real.rpow_one]
        rw [hxSum]
        field_simp [hℓ.ne', (Real.rpow_pos_of_pos hx a).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (Real.rpow_pos_of_pos hx a)).mpr hPowX) (by positivity)
  have hh := mul_le_mul_of_nonneg_left (add_le_add hMain hErr) hK.le
  refine hh.trans_eq ?_
  change K * (J * (x / ℓ ^ 2) * d + 64 * (x / ℓ ^ 2) * (ε / (128 * K))) = ε * x / ℓ ^ 2
  dsimp only [d]
  field_simp [hK.ne', hJ.ne', hℓ.ne']
  ring

end ChenHighBandAsymptotic
