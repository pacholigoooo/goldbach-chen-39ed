import ChenSquareTailAggregate

namespace ChenSquareTailLittleO

open Finset Filter ChenSquareSample.BrunCut ChenQuadBrunOverlap ChenSquareTailAggregate
open scoped Classical

/-- A square above the small-prime cutoff on one of the shifted right forms. -/
noncomputable def roughBad (X n : ℕ) (β c : ℝ) : Finset ℕ :=
  (range (n + 1)).filter fun q =>
    (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℝ) ≤ (X : ℝ) ^ β →
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2) ∧
    ∃ r : ℕ, r.Prime ∧ c * Real.log (X : ℝ) < (r : ℝ) ∧
      (r ^ 2 ∣ q + 6 ∨ r ^ 2 ∣ ChenAllResidueRows.stripFive (q + 8))

noncomputable def logLogFactor (X : ℕ) : ℝ := 1 + Real.log (Real.log (X : ℝ))

private theorem rough_sub_clean {X n w L : ℕ} {β c : ℝ} (hW : (w : ℝ) ≤ (X : ℝ) ^ β)
    (hL : (L : ℝ) ≤ c * Real.log (X : ℝ)) : roughBad X n β c ⊆ cleanBad n w L := by
  intro q hq
  obtain ⟨hqRange, hRough, r, hr, hR, hSquare⟩ := mem_filter.mp hq
  have hFour (ℓ : ℕ) (hℓ : ℓ ∈ w.primesLE) := by
    obtain ⟨hLe, hPrime⟩ := Nat.mem_primesLE.mp hℓ
    exact hRough ℓ hPrime ((Nat.cast_le.mpr hLe).trans hW)
  refine mem_filter.mpr ⟨hqRange, ⟨?_, ?_, ?_, ?_⟩, r, hr, Nat.cast_lt.mp (hL.trans_lt hR), hSquare⟩
  · exact fun ℓ hℓ => (hFour ℓ hℓ).1
  · exact fun ℓ hℓ => (hFour ℓ hℓ).2.1
  · exact fun ℓ hℓ => (hFour ℓ hℓ).2.2.1
  · exact fun ℓ hℓ => (hFour ℓ hℓ).2.2.2

private theorem clean_bad_empty {n w L : ℕ} (hW : 3 ≤ w) (hn : n % 6 ≠ 4) :
    cleanBad n w L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqRange, ⟨hq₀, hq₂, hp₀, hp₂⟩, _⟩ := mem_filter.mp hq
  have hqn := Nat.lt_succ_iff.mp (mem_range.mp hqRange)
  have hTwo : 2 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hThree : 3 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hW, Nat.prime_three⟩
  have ha : q % 2 ≠ 0 := fun h => hq₀ 2 hTwo (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hb : (n - q) % 2 ≠ 0 := fun h => hp₀ 2 hTwo (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hc : q % 3 ≠ 0 := fun h => hq₀ 3 hThree (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hd : (q + 2) % 3 ≠ 0 := fun h => hq₂ 3 hThree (Nat.dvd_iff_mod_eq_zero.mpr h)
  have he : (n - q) % 3 ≠ 0 := fun h => hp₀ 3 hThree (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hf : (n - q + 2) % 3 ≠ 0 := fun h => hp₂ 3 hThree (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hMod (t : ℕ) (h₂ : t % 2 ≠ 0) (h₃ : t % 3 ≠ 0) (h₃' : (t + 2) % 3 ≠ 0) :
      t % 6 = 5 := by
    have h₂' : (t % 6) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd t (by decide : 2 ∣ 6)]
      omega
    have h₃'' : (t % 6) % 3 = 2 := by
      rw [Nat.mod_mod_of_dvd t (by decide : 3 ∣ 6)]
      omega
    omega
  have hnq : q + (n - q) = n := Nat.add_sub_of_le hqn
  apply hn
  rw [← hnq, Nat.add_mod, hMod q ha hc hd, hMod (n - q) hb he hf]

private theorem half_le_cast_floor {t : ℝ} (ht : 2 ≤ t) : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
  linarith only [Nat.lt_floor_add_one t, ht]

private theorem eventually_target_penalty : ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ n ≤ 2 * X, n % 6 = 4 → quadPenalty (n + 2) ≤ A * logLogFactor X ^ 2 := by
  obtain ⟨A, hA, hLoss⟩ := ChenQuadLocalLoss.quad_local_loss_loglog
  refine ⟨4 * A, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (40 : ℕ), hLog.eventually_ge_atTop 1] with X hX hLogX n hNX hn
  change 1 ≤ Real.log (X : ℝ) at hLogX
  have hx : (40 : ℝ) ≤ X := Nat.cast_le.mpr hX
  have hb : 3 ≤ 10 * (((2 * X + 2 : ℕ) : ℝ) + 2) := by
    linarith only [Nat.cast_nonneg (α := ℝ) (2 * X + 2)]
  have hBPos : 0 < 10 * (((2 * X + 2 : ℕ) : ℝ) + 2) := by linarith
  have hInner : 1 ≤ Real.log (10 * (((2 * X + 2 : ℕ) : ℝ) + 2)) :=
    (Real.le_log_iff_exp_le hBPos).mpr (Real.exp_one_lt_three.le.trans hb)
  have hBig : 10 * (((2 * X + 2 : ℕ) : ℝ) + 2) ≤ (X : ℝ) ^ 2 := by
    push_cast
    nlinarith only [hx, mul_nonneg (show 0 ≤ (X : ℝ) - 40 by linarith) (show 0 ≤ (X : ℝ) by positivity)]
  have hLogLe := Real.log_le_log hBPos hBig
  rw [Real.log_pow, Nat.cast_ofNat] at hLogLe
  have hLogLogLe := Real.log_le_log (zero_lt_one.trans_le hInner) hLogLe
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans_le hLogX).ne'] at hLogLogLe
  have hNonneg : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hLogX
  have hFac : 1 + Real.log (Real.log (10 * (((2 * X + 2 : ℕ) : ℝ) + 2))) ≤ 2 * logLogFactor X := by
    unfold logLogFactor
    linarith only [hLogLogLe, hNonneg, Real.log_two_lt_d9]
  calc
    _ ≤ A * (1 + Real.log (Real.log (10 * (((2 * X + 2 : ℕ) : ℝ) + 2)))) ^ 2 :=
      hLoss (2 * X + 2) (n + 2) (by omega) (by omega) (by omega : 6 ∣ n + 2)
    _ ≤ A * (2 * logLogFactor X) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [Real.log_nonneg hInner]) hFac 2) hA.le
    _ = _ := by ring

/-- A pointwise bound on the offending summands, uniform over the full target range. -/
theorem eventually_rough_bad_card_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X,
      ((roughBad X n β c).card : ℝ) ≤
        K * logLogFactor X ^ 2 * (X : ℝ) / Real.log (X : ℝ) ^ 5 + 38 * (X : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨A, hA, hPenalty⟩ := eventually_target_penalty
  let κ := min β (1 / 8192)
  have hκ : 0 < κ := lt_min hβ (by norm_num)
  have hκβ : κ ≤ β := min_le_left ..
  have hκsmall : κ ≤ 1 / 8192 := min_le_right ..
  let K := 1296 * A / ((c / 2) * κ ^ 4)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hCut := (tendsto_rpow_atTop hκ).comp hCast
  have hRoot := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hCast
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLog.eventually_ge_atTop (2 / c),
    hCut.eventually_ge_atTop 3, hRoot.eventually_ge_atTop 2, hPenalty]
    with X hX hLogX hCutX hRootX hPenaltyX n hNX
  let x : ℝ := X
  let w := ⌊x ^ κ⌋₊
  let R := ⌊x ^ (1 / 4 : ℝ)⌋₊
  let L := ⌊c * Real.log x⌋₊
  have hx₁ : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr (by omega)
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hlog : 0 < Real.log x := Real.log_pos (by
    change (1 : ℝ) < (X : ℝ)
    exact_mod_cast (show 1 < X by omega))
  change 2 / c ≤ Real.log x at hLogX
  change (3 : ℝ) ≤ x ^ κ at hCutX
  change (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) at hRootX
  have hW3 : 3 ≤ w := Nat.le_floor hCutX
  have hWUpper : (w : ℝ) ≤ x ^ κ := Nat.floor_le (by positivity)
  have hRUpper : (R : ℝ) ≤ x ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hLUpper : (L : ℝ) ≤ c * Real.log x := Nat.floor_le (mul_nonneg hc.le hlog.le)
  have hLSize : (c / 2) * Real.log x ≤ (L : ℝ) := by
    have hLarge := (div_le_iff₀ hc).mp hLogX
    rw [div_mul_eq_mul_div]
    exact half_le_cast_floor (show 2 ≤ c * Real.log x by linarith)
  have hLPos : 0 < L := Nat.cast_pos.mp ((mul_pos (half_pos hc) hlog).trans_le hLSize)
  have hRSize : x ^ (1 / 4 : ℝ) / 2 ≤ (R : ℝ) := half_le_cast_floor hRootX
  have hRPos : 0 < R := Nat.cast_pos.mp ((half_pos (Real.rpow_pos_of_pos hx _)).trans_le hRSize)
  have hR2Re : (R : ℝ) ^ 2 ≤ x := by
    calc
      _ ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRUpper _
      _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
      _ ≤ _ := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hR2 : R ^ 2 ≤ X := by
    change (R : ℝ) ^ 2 ≤ (X : ℝ) at hR2Re
    exact_mod_cast hR2Re
  have hWLog : κ * Real.log x ≤ Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx κ) (Nat.lt_floor_add_one (x ^ κ)).le
    rw [Real.log_rpow hx] at h
    exact h
  have hWLogPos : 0 < Real.log ((w : ℝ) + 1) := (mul_pos hκ hlog).trans_le hWLog
  have hRoughSub : roughBad X n β c ⊆ cleanBad n w L :=
    rough_sub_clean (hWUpper.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hκβ)) hLUpper
  by_cases hn : n % 6 = 4
  · have hFin := (Nat.cast_le.mpr (card_le_card hRoughSub)).trans
      (clean_bad_card_le hn hNX (by omega) hLPos hRPos hR2)
    have hDenom : (c / 2) * κ ^ 4 * Real.log x ^ 5 ≤ (L : ℝ) * Real.log ((w : ℝ) + 1) ^ 4 := by
      calc
        _ = ((c / 2) * Real.log x) * (κ * Real.log x) ^ 4 := by ring
        _ ≤ _ := mul_le_mul hLSize (pow_le_pow_left₀ (mul_pos hκ hlog).le hWLog _)
          (by positivity) (Nat.cast_nonneg L)
    have hMain : 1296 * quadPenalty (n + 2) * x / ((L : ℝ) * Real.log ((w : ℝ) + 1) ^ 4) ≤
        K * logLogFactor X ^ 2 * x / Real.log x ^ 5 := by
      have hPen := hPenaltyX n hNX hn
      calc
        _ ≤ 1296 * (A * logLogFactor X ^ 2) * x / ((L : ℝ) * Real.log ((w : ℝ) + 1) ^ 4) := by gcongr
        _ ≤ 1296 * (A * logLogFactor X ^ 2) * x / ((c / 2) * κ ^ 4 * Real.log x ^ 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hDenom
        _ = _ := by dsimp only [K]; ring
    have hErrPow : (w : ℝ) ^ 2080 ≤ x ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (x ^ κ) ^ 2080 := pow_le_pow_left₀ (Nat.cast_nonneg w) hWUpper _
        _ = x ^ (κ * (2080 : ℝ)) := by rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hκsmall])
    have hErr : 2 * (R : ℝ) * (w : ℝ) ^ 2080 ≤ 2 * x ^ (3 / 4 : ℝ) := by
      calc
        _ ≤ 2 * (x ^ (1 / 4 : ℝ)) * (x ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num
    have hTail : (4 * x + 14) / (R : ℝ) ≤ 36 * x ^ (3 / 4 : ℝ) := by
      calc
        _ ≤ 18 * x / (R : ℝ) := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg R)
        _ ≤ 18 * x / (x ^ (1 / 4 : ℝ) / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hRSize
        _ = 36 * (x ^ (1 : ℝ) / x ^ (1 / 4 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_sub hx]; norm_num
    exact hFin.trans ((add_le_add (add_le_add hMain hErr) hTail).trans_eq (by ring))
  · have hZero : roughBad X n β c = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun q hq => by simpa [clean_bad_empty hW3 hn] using hRoughSub hq)
    rw [hZero, card_empty, Nat.cast_zero]
    positivity

private theorem eventually_log_pow_le_rpow {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) (k : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ x in l, Real.log (f x) ^ k ≤ C * f x ^ a := by
  have hSmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) ha).bound hC
  filter_upwards [hf.eventually hSmall, hf.eventually_ge_atTop 1] with x hSmallX hx
  change ‖Real.log (f x) ^ (k : ℝ)‖ ≤ C * ‖f x ^ a‖ at hSmallX
  rwa [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at hSmallX

/-- Uniform little-o, with the stronger denominator `(1 + log log X)^6`. -/
theorem rough_bad_card_uniform_little_o {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X,
      ((roughBad X n β c).card : ℝ) ≤
        ε * (X : ℝ) / (Real.log (X : ℝ) ^ 4 * logLogFactor X ^ 6) := by
  intro ε hε
  obtain ⟨K, hK, hBound⟩ := eventually_rough_bad_card_le hβ hc
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogAtTop := Real.tendsto_log_atTop.comp hCast
  have hLogLogAtTop := Real.tendsto_log_atTop.comp hLogAtTop
  have hA := eventually_log_pow_le_rpow hLogAtTop 8 (by norm_num : (0 : ℝ) < 1)
    (show 0 < ε / (2 * K * (2 : ℝ) ^ 8) by positivity)
  have hB := eventually_log_pow_le_rpow hCast 10 (by norm_num : (0 : ℝ) < 1 / 4)
    (show 0 < ε / 76 by positivity)
  filter_upwards [hBound, hA, hB, hLogAtTop.eventually_ge_atTop 1,
    hLogLogAtTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)] with X hCard hA hB hL hLL hX n hNX
  let x : ℝ := X
  let M := Real.log x
  let G := logLogFactor X
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  change 1 ≤ M at hL
  change 1 ≤ Real.log M at hLL
  have hm : 0 < M := zero_lt_one.trans_le hL
  have hg : 0 < G := by dsimp [G, logLogFactor, M, x] at hLL ⊢; linarith
  have hgM : G ≤ M := by
    change 1 + Real.log M ≤ M
    linarith only [Real.log_le_sub_one_of_pos hm]
  have hSmallA : K * G ^ 8 ≤ (ε / 2) * M := by
    have hG : G ≤ 2 * Real.log M := by change 1 + Real.log M ≤ _; linarith only [hLL]
    change Real.log M ^ 8 ≤ ε / (2 * K * (2 : ℝ) ^ 8) * M ^ (1 : ℝ) at hA
    rw [Real.rpow_one] at hA
    calc
      _ ≤ K * (2 * Real.log M) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hG _) hK.le
      _ = (K * (2 : ℝ) ^ 8) * Real.log M ^ 8 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq (by field_simp)
  have hSmallB : M ^ 4 * G ^ 6 ≤ (ε / 76) * x ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ M ^ 4 * M ^ 6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hgM _) (by positivity)
      _ = M ^ 10 := by ring
      _ ≤ _ := hB
  refine (hCard n hNX).trans ((le_div_iff₀ (mul_pos (pow_pos hm _) (pow_pos hg _))).mpr ?_)
  have hMain : (K * G ^ 2 * x / M ^ 5) * (M ^ 4 * G ^ 6) ≤ (ε / 2) * x := by
    calc
      _ = (K * G ^ 8) * (x / M) := by field_simp [hm.ne']
      _ ≤ ((ε / 2) * M) * (x / M) := mul_le_mul_of_nonneg_right hSmallA (by positivity)
      _ = _ := by field_simp
  have hTail : (38 * x ^ (3 / 4 : ℝ)) * (M ^ 4 * G ^ 6) ≤ (ε / 2) * x := by
    calc
      _ ≤ (38 * x ^ (3 / 4 : ℝ)) * ((ε / 76) * x ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmallB (by positivity)
      _ = (ε / 2) * (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  change ((K * G ^ 2 * x / M ^ 5) + 38 * x ^ (3 / 4 : ℝ)) * (M ^ 4 * G ^ 6) ≤ ε * x
  rw [add_mul]
  linarith only [hMain, hTail]

end ChenSquareTailLittleO
