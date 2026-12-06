import Conjectures.Goldbach.RoughFifthMass

namespace Chen39PrimeProductBVLibrary

open Finset
open scoped Classical

noncomputable def primeLogWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Proper prime powers cost the Chebyshev `ψ − θ` mass on any positive window. -/
theorem norm_mangoldt_sub_primeLog_window (L U : ℕ) (hU : 1 ≤ U)
    (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) :
    ‖(∑ n ∈ Ioc L U, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -
      ∑ n ∈ Ioc L U, (primeLogWeight n : ℂ) * χ n‖ ≤
      2 * Real.sqrt (U : ℝ) * Real.log (U : ℝ) := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Ioc L U, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n _
      by_cases hn : n.Prime
      · simp [primeLogWeight, hn, ArithmeticFunction.vonMangoldt_apply_prime hn]
      · have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        simp only [primeLogWeight, ite_eq_right hn, Complex.ofReal_zero, zero_mul, sub_zero, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hΛ]
        exact mul_le_of_le_one_right hΛ (hχ n)
    _ ≤ ∑ n ∈ Ioc 0 U, if n.Prime then 0 else ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hn₀, hnU⟩ := mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hn₀, hnU⟩
      · intro n _ _
        split_ifs <;> positivity
    _ = Chebyshev.psi (U : ℝ) - Chebyshev.theta (U : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n.Prime <;> simp [hn]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hU)

/-- Discrete Abel summation transfers a true-prime logarithmic bound to the
unweighted window. The prefix bound is only required inside that window. -/
theorem norm_prime_window_le_of_log_prefix {L U : ℕ} (hL : 1 ≤ L) (hLU : L ≤ U)
    (χ : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ V, L ≤ V → V ≤ U →
      ‖∑ n ∈ Ioc L V, (primeLogWeight n : ℂ) * χ n‖ ≤ B) :
    ‖∑ n ∈ Ioc L U, if n.Prime then χ n else 0‖ ≤ B / Real.log (L + 1 : ℕ) := by
  have hlog₀ : 0 < Real.log (L + 1 : ℕ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < L + 1 by omega)
  obtain rfl | hLU := hLU.eq_or_lt
  · simpa only [Ioc_eq_empty_of_le le_rfl, sum_empty, norm_zero] using div_nonneg hB hlog₀.le
  let w (n : ℕ) := (Real.log (n : ℝ))⁻¹
  let g (n : ℕ) := if L < n then (primeLogWeight n : ℂ) * χ n else 0
  have hcast (n : ℕ) (hn : L < n) : 1 < (n : ℝ) := by exact_mod_cast (hL.trans_lt hn)
  have hw₀ (n : ℕ) (hn : L < n) : 0 ≤ w n := (inv_pos.mpr (Real.log_pos (hcast n hn))).le
  have hw (i j : ℕ) (hi : L < i) (hij : i ≤ j) : w j ≤ w i := by
    exact inv_anti₀ (Real.log_pos (hcast i hi))
      (Real.log_le_log (zero_lt_one.trans (hcast i hi)) (by exact_mod_cast hij))
  have hG (V : ℕ) : (∑ n ∈ range (V + 1), g n) =
      ∑ n ∈ Ioc L V, (primeLogWeight n : ℂ) * χ n := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  have hGL : (∑ n ∈ range (L + 1), g n) = 0 := by
    rw [hG, Ioc_eq_empty_of_le le_rfl, sum_empty]
  have hweight : (∑ n ∈ Ioc L U, if n.Prime then χ n else 0) =
      ∑ n ∈ Ioc L U, w n • g n := by
    apply sum_congr rfl
    intro n hn
    have hnL := (mem_Ioc.mp hn).1
    have hnLog := (Real.log_pos (hcast n hnL)).ne'
    by_cases hp : n.Prime
    · simp only [ite_eq_left hp, w, g, ite_eq_left hnL, primeLogWeight, Complex.real_smul]
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hnLog, Complex.ofReal_one, one_mul]
    · simp [g, primeLogWeight, hp]
  have htel : (∑ n ∈ Ioc L (U - 1), (w n - w (n + 1))) = w (L + 1) - w U := by
    have heq : Ioc L (U - 1) = Ico (L + 1) U := by
      ext n
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [heq]
    have htelescope (V : ℕ) (hV : L + 1 ≤ V) :
        (∑ n ∈ Ico (L + 1) V, (w n - w (n + 1))) = w (L + 1) - w V := by
      induction V, hV using Nat.le_induction with
      | base => simp
      | succ V hV ih => rw [sum_Ico_succ_top hV, ih]; ring
    exact htelescope U (by omega)
  rw [hweight, sum_Ioc_by_parts w g hLU, hGL, smul_zero, sub_zero]
  calc
    _ ≤ ‖w U • (∑ n ∈ range (U + 1), g n)‖ +
          ∑ n ∈ Ioc L (U - 1), ‖(w (n + 1) - w n) • (∑ j ∈ range (n + 1), g j)‖ :=
      (norm_sub_le ..).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ w U * B + ∑ n ∈ Ioc L (U - 1), (w n - w (n + 1)) * B := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg (hw₀ U hLU), hG]
        exact mul_le_mul_of_nonneg_left (hprefix U hLU.le le_rfl) (hw₀ U hLU)
      · apply sum_le_sum
        intro n hn
        obtain ⟨hnL, hnU⟩ := mem_Ioc.mp hn
        have hw' := hw n (n + 1) hnL (by omega)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hw'), neg_sub, hG]
        exact mul_le_mul_of_nonneg_left (hprefix n hnL.le (by omega)) (sub_nonneg.mpr hw')
    _ = B / Real.log (L + 1 : ℕ) := by
      rw [← sum_mul, htel, div_eq_mul_inv]
      change w U * B + (w (L + 1) - w U) * B = B * w (L + 1)
      ring

/-- The finite low-conductor transfer. Supply the two `Λχ` endpoint estimates
at each prefix, then retain the exact unweighted prime window. -/
theorem norm_prime_window_le_of_mangoldt_prefix {L U : ℕ}
    (hL : 1 ≤ L) (hLU : L ≤ U) (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hprefix : ∀ V, L ≤ V → V ≤ U →
      ‖∑ n ∈ Ioc L V, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤ B) :
    ‖∑ n ∈ Ioc L U, if n.Prime then χ n else 0‖ ≤
      (B + 2 * Real.sqrt (U : ℝ) * Real.log (U : ℝ)) / Real.log (L + 1 : ℕ) := by
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast hL.trans hLU
  apply norm_prime_window_le_of_log_prefix hL hLU χ
    (add_nonneg hB (mul_nonneg (by positivity) (Real.log_nonneg hU₁)))
  intro V hLV hVU
  let A := ∑ n ∈ Ioc L V, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n
  let P := ∑ n ∈ Ioc L V, (primeLogWeight n : ℂ) * χ n
  change ‖P‖ ≤ _
  calc
    ‖P‖ = ‖A - (A - P)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖A‖ + ‖A - P‖ := norm_sub_le _ _
    _ ≤ B + 2 * Real.sqrt (V : ℝ) * Real.log (V : ℝ) :=
      add_le_add (hprefix V hLV hVU) (norm_mangoldt_sub_primeLog_window L V (hL.trans hLV) χ hχ)
    _ ≤ _ := by
      have hV₁ : (1 : ℝ) ≤ V := by exact_mod_cast hL.trans hLV
      have hVU' : (V : ℝ) ≤ U := by exact_mod_cast hVU
      exact add_le_add le_rfl (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVU') (by positivity))
        (Real.log_le_log (zero_lt_one.trans_le hV₁) hVU') (Real.log_nonneg hV₁) (by positivity))

/-- Low-conductor Siegel–Walfisz in the exact unweighted prime window. -/
theorem prime_window_siegelWalfisz (A H : ℝ) (hA : 0 < A) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ L U q : ℕ,
        X₀ ≤ (L : ℝ) → L ≤ U → 1 < q → (q : ℝ) ≤ Real.log (L : ℝ) ^ H →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          ‖∑ n ∈ Ioc L U, if n.Prime then χ (n : ZMod q) else 0‖ ≤
            (2 * (C * (U : ℝ) * Real.log (L : ℝ) ^ (-A)) +
              2 * Real.sqrt (U : ℝ) * Real.log (U : ℝ)) / Real.log (L + 1 : ℕ) := by
  obtain ⟨C, hC, X₀, hX₀, hSW⟩ := OAI.LargePrimeGaps.siegelWalfisz A H hA hH
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro L U q hL hLU hq hqLog χ hprim
  have : NeZero q := ⟨by omega⟩
  have hL₁ := hX₀.trans_le hL
  have hLn : 1 ≤ L := by exact_mod_cast hL₁.le
  have hLogL := Real.log_pos hL₁
  have hχne : χ ≠ 1 := by
    intro he
    have hcond := (DirichletCharacter.isPrimitive_def χ).1 hprim
    rw [he, DirichletCharacter.conductor_one] at hcond
    omega
  let B := C * (U : ℝ) * Real.log (L : ℝ) ^ (-A)
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.rpow_nonneg hLogL.le _)
  apply norm_prime_window_le_of_mangoldt_prefix hLn hLU (fun n => χ (n : ZMod q))
    (fun n => χ.norm_le_one _) (show 0 ≤ 2 * B by positivity)
  intro V hLV hVU
  have hLV' : (L : ℝ) ≤ V := by exact_mod_cast hLV
  have hVU' : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have hV₁ := hL₁.trans_le hLV'
  have hLogV := Real.log_pos hV₁
  have hLogLV := Real.log_le_log (zero_lt_one.trans hL₁) hLV'
  have hqt : (q : ℝ) ≤ Real.log (V : ℝ) ^ H :=
    hqLog.trans (Real.rpow_le_rpow hLogL.le hLogLV hH.le)
  have hpow : Real.log (V : ℝ) ^ (-A) ≤ Real.log (L : ℝ) ^ (-A) := by
    rw [Real.rpow_neg hLogV.le, Real.rpow_neg hLogL.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLogL _) (Real.rpow_le_rpow hLogL.le hLogLV hA.le)
  have hv : ‖OAI.LargePrimeGaps.primeCharacterError (V : ℝ) χ‖ ≤ B := by
    apply (hSW V (hL.trans hLV') q (by omega) hqt χ hprim).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hVU' hC.le) hpow
      (Real.rpow_nonneg hLogV.le _) (by positivity)
  have hl : ‖OAI.LargePrimeGaps.primeCharacterError (L : ℝ) χ‖ ≤ B := by
    apply (hSW L hL q (by omega) hqLog χ hprim).trans
    have hLU' : (L : ℝ) ≤ U := by exact_mod_cast hLU
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLU' hC.le)
      (Real.rpow_nonneg hLogL.le _)
  have hsplit :
      (∑ n ∈ Ioc L V, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
        OAI.LargePrimeGaps.primeCharacterError (V : ℝ) χ -
          OAI.LargePrimeGaps.primeCharacterError (L : ℝ) χ := by
    unfold OAI.LargePrimeGaps.primeCharacterError OAI.LargePrimeGaps.primeCharacterPrefix
    simp only [ite_eq_right hχne, sub_zero, Nat.floor_natCast]
    rw [← sum_Ioc_consecutive (fun n => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))
      (Nat.zero_le L) hLV, add_sub_cancel_left]
    exact sum_congr rfl (fun n _ => mul_comm _ _)
  rw [hsplit]
  exact (norm_sub_le _ _).trans ((add_le_add hv hl).trans_eq (by ring))

#print axioms norm_prime_window_le_of_mangoldt_prefix
#print axioms prime_window_siegelWalfisz

end Chen39PrimeProductBVLibrary
