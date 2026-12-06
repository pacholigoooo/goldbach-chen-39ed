import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# Uniform local loss for four-form overlaps

Split the prime factors of `D` at `1 + Nat.log 2 D`. The checked Mertens
comparison bounds the factors below the split. The radical divides `D`, so
the factors above the split number at most `Nat.log 2 D` and contribute at
most `exp 1` in total.
-/

namespace ChenQuadLocalLoss

open Finset
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel

private theorem all_small_primes_log :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      primeProduct z.primesLE ≤ C * (1 + Real.log ((z : ℝ) + 1)) := by
  obtain ⟨C, hC, h⟩ := prime_product_band
  have hZero : (0 : ℕ).primesLE = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hle, hP⟩ := Nat.mem_primesLE.mp hp
    exact (by omega : ¬ 2 ≤ p) hP.two_le
  refine ⟨C, zero_lt_one.trans_le hC, fun z => ?_⟩
  simpa [hZero] using h z 0 (Nat.zero_le z)

private theorem prime_factor_count {D : ℕ} (hD : 0 < D) :
    D.primeFactors.card ≤ Nat.log 2 D := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    (2 : ℕ) ^ D.primeFactors.card = ∏ _p ∈ D.primeFactors, 2 := (prod_const 2).symm
    _ ≤ ∏ p ∈ D.primeFactors, p := prod_le_prod₀ (fun _ _ => Nat.zero_le 2)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ D := Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)

/-- The inverse Euler product over the prime divisors of `D` grows at most
logarithmically in the number of binary digits of `D`. -/
theorem divisor_prime_product_log2 :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D →
      primeProduct D.primeFactors ≤ C * (1 + Real.log ((Nat.log 2 D : ℝ) + 2)) := by
  obtain ⟨C, hC, hSmall⟩ := all_small_primes_log
  refine ⟨Real.exp 1 * C, mul_pos (Real.exp_pos 1) hC, ?_⟩
  intro D hD
  let z := Nat.log 2 D + 1
  let small := D.primeFactors.filter (· ≤ z)
  let large := D.primeFactors \ small
  have hz : 0 < (z : ℝ) := Nat.cast_pos.mpr (by dsimp [z]; omega)
  have hs : small ⊆ D.primeFactors := filter_subset _ _
  have hSmallSub : small ⊆ z.primesLE := by
    intro p hp
    obtain ⟨hpD, hpz⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpz, Nat.prime_of_mem_primeFactors hpD⟩
  have hSmallProduct : primeProduct small ≤ primeProduct z.primesLE := by
    unfold primeProduct
    apply prod_le_prod_of_subset_of_one_le₀ hSmallSub
    · intro p hp
      have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors (hs hp)).two_le
      exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
    · intro p hp _
      have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
      linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]
  have hLargeCount : large.card ≤ z := by
    exact (card_le_card (sdiff_subset : large ⊆ D.primeFactors)).trans
      ((prime_factor_count hD).trans (Nat.le_succ _))
  have hLargeProduct : primeProduct large ≤ Real.exp 1 := by
    calc
      primeProduct large ≤ ∏ _p ∈ large, Real.exp (1 / (z : ℝ)) := by
        unfold primeProduct
        apply prod_le_prod₀
        · intro p hp
          have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr
            (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).two_le
          exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
        · intro p hp
          obtain ⟨hpD, hpSmall⟩ := mem_sdiff.mp hp
          have hpz : z < p := lt_of_not_ge (fun h => hpSmall (mem_filter.mpr ⟨hpD, h⟩))
          have hpR : (z : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt hpz
          have hDen : (z : ℝ) ≤ (p : ℝ) - 1 := by linarith only [hpR]
          calc
            _ ≤ 1 + 1 / (z : ℝ) := by
              exact add_le_add le_rfl (one_div_le_one_div_of_le hz hDen)
            _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (1 / (z : ℝ))
      _ = Real.exp ((large.card : ℝ) * (1 / (z : ℝ))) := by rw [prod_const, Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one hz]
        exact Nat.cast_le.mpr hLargeCount
  have hNonneg : 0 ≤ primeProduct small :=
    zero_le_one.trans (product_one_le small (fun _ hp => Nat.prime_of_mem_primeFactors (hs hp)))
  have hSplit : primeProduct large * primeProduct small = primeProduct D.primeFactors := by
    unfold primeProduct
    exact prod_sdiff hs
  calc
    primeProduct D.primeFactors = primeProduct large * primeProduct small := hSplit.symm
    _ ≤ Real.exp 1 * (C * (1 + Real.log ((z : ℝ) + 1))) :=
      mul_le_mul hLargeProduct (hSmallProduct.trans (hSmall z)) hNonneg (Real.exp_nonneg 1)
    _ = _ := by dsimp [z]; push_cast; ring

private theorem inverse_factors_eq (D : ℕ) :
    (∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℝ)⁻¹)⁻¹) = primeProduct D.primeFactors := by
  unfold primeProduct
  apply prod_congr rfl
  intro ℓ hℓ
  have hTwo : (2 : ℝ) ≤ ℓ := Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hℓ).two_le
  have h₀ : (ℓ : ℝ) ≠ 0 := by linarith
  have h₁ : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  rw [show 1 - (ℓ : ℝ)⁻¹ = ((ℓ : ℝ) - 1) / (ℓ : ℝ) by field_simp [h₀], inv_div]
  field_simp [h₁]
  ring

private noncomputable def logFactor : ℝ := 1 + Real.log (3 / Real.log 2 + 2)

private theorem logFactor_pos : 0 < logFactor := by
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : 1 ≤ 3 / Real.log 2 + 2 := by linarith only [div_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hTwo.le]
  unfold logFactor
  linarith only [Real.log_nonneg h]

private theorem log2_envelope {D H : ℕ} (hD : 0 < D) (hSize : D ≤ (10 * (H + 2)) ^ 3) :
    1 + Real.log ((Nat.log 2 D : ℝ) + 2) ≤
      logFactor * (1 + Real.log (Real.log (10 * ((H : ℝ) + 2)))) := by
  let B : ℝ := 10 * ((H : ℝ) + 2)
  let L := Real.log B
  let A : ℝ := 3 / Real.log 2 + 2
  have hB : 3 ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α := ℝ) H]
  have hL : 1 ≤ L :=
    (Real.le_log_iff_exp_le (by linarith : 0 < B)).mpr (Real.exp_one_lt_three.le.trans hB)
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith only [div_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hTwo.le]
  have hPow : (2 : ℝ) ^ Nat.log 2 D ≤ D := by exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hBase := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hPow
  have hSizeReal : (D : ℝ) ≤ B ^ 3 := by dsimp [B]; exact_mod_cast hSize
  have hDL : Real.log (D : ℝ) ≤ 3 * L := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hD) hSizeReal
    simpa [Real.log_pow, L] using h
  have hInput : (Nat.log 2 D : ℝ) + 2 ≤ A * L := by
    calc
      _ ≤ (3 * L) / Real.log 2 + 2 * L :=
        add_le_add ((le_div_iff₀ hTwo).mpr (hBase.trans hDL)) (by linarith)
      _ = _ := by dsimp [A]; ring
  have hLog := Real.log_le_log (show 0 < (Nat.log 2 D : ℝ) + 2 by positivity) hInput
  rw [Real.log_mul (zero_lt_one.trans_le hA).ne' (zero_lt_one.trans_le hL).ne'] at hLog
  change _ ≤ (1 + Real.log A) * (1 + Real.log L)
  nlinarith only [hLog, mul_nonneg (Real.log_nonneg hA) (Real.log_nonneg hL)]

/-- For all positive multiples `h` of six up to `H`, one absolute constant
controls the four-form local penalty. -/
theorem quad_local_loss_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ H h : ℕ, 0 < h → h ≤ H → 6 ∣ h →
      (∏ ℓ ∈ (6 * h * (h - 2) * (h + 2)).primeFactors, (1 - (ℓ : ℝ)⁻¹)⁻¹) ^ 2 ≤
        C * (1 + Real.log (Real.log (10 * ((H : ℝ) + 2)))) ^ 2 := by
  obtain ⟨C, hC, hProduct⟩ := divisor_prime_product_log2
  refine ⟨(C * logFactor) ^ 2, sq_pos_of_pos (mul_pos hC logFactor_pos), ?_⟩
  intro H h hh hH hSix
  let D := 6 * h * (h - 2) * (h + 2)
  have hhSix : 6 ≤ h := Nat.le_of_dvd hh hSix
  have hD : 0 < D := by
    have hSub : 0 < h - 2 := by omega
    dsimp [D]
    positivity
  have hDSize : D ≤ (10 * (H + 2)) ^ 3 := by
    calc
      D ≤ 6 * (H + 2) * (H + 2) * (H + 2) := by dsimp [D]; gcongr <;> omega
      _ = 6 * (H + 2) ^ 3 := by ring
      _ ≤ 10 ^ 3 * (H + 2) ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  change (∏ ℓ ∈ D.primeFactors, (1 - (ℓ : ℝ)⁻¹)⁻¹) ^ 2 ≤ _
  rw [inverse_factors_eq D]
  have hNonneg : 0 ≤ primeProduct D.primeFactors :=
    zero_le_one.trans (product_one_le D.primeFactors (fun _ => Nat.prime_of_mem_primeFactors))
  calc
    _ ≤ (C * (logFactor * (1 + Real.log (Real.log (10 * ((H : ℝ) + 2)))))) ^ 2 :=
      pow_le_pow_left₀ hNonneg ((hProduct D hD).trans
        (mul_le_mul_of_nonneg_left (log2_envelope hD hDSize) hC.le)) 2
    _ = _ := by ring

#print axioms divisor_prime_product_log2
#print axioms quad_local_loss_loglog

end ChenQuadLocalLoss
