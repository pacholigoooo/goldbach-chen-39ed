import ChenLogBlock

namespace ChenSquareSample.ChenMinor

open Finset BrunCut RoughModel WindowModel SieveFourier ChenSieve

noncomputable section

private def quarticLoss (p : ℕ) : ℝ := 8 / ((p : ℝ) - 1) ^ 2

private theorem quartic_loss_sum_le (w : ℕ) :
    (∑ p ∈ Finset.Icc 20 w, quarticLoss p) ≤ (4 : ℝ) / 9 := by
  by_cases hw : 20 ≤ w
  · let g (p : ℕ) : ℝ := -(8 / ((p : ℝ) - 2))
    calc
      _ ≤ ∑ p ∈ Finset.Icc 20 w, (g (p + 1) - g p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp20 : (20 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have hp₂ : 0 < (p : ℝ) - 2 := by linarith
        have hp₁ : 0 < (p : ℝ) - 1 := by linarith
        have hv : ((p + 1 : ℕ) : ℝ) - 2 = (p : ℝ) - 1 := by push_cast; ring
        have hd : g (p + 1) - g p = 8 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
          simp only [g, hv]
          field_simp [hp₁.ne', hp₂.ne']
          ring
        rw [hd, quarticLoss]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hp₂ hp₁)
          (by nlinarith only [hp₁])
      _ = g (w + 1) - g 20 := Finset.sum_Icc_sub hw g
      _ ≤ _ := by
        have hw20 : (20 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have h := div_nonneg (show (0 : ℝ) ≤ 8 by norm_num)
          (show 0 ≤ ((w + 1 : ℕ) : ℝ) - 2 by push_cast; linarith)
        change -(8 / ((↑(w + 1) : ℝ) - 2)) - -(8 / ((20 : ℝ) - 2)) ≤ (4 : ℝ) / 9
        norm_num
        push_cast at h
        linarith only [h]
  · rw [Finset.Icc_eq_empty_of_lt (by omega : w < 20), Finset.sum_empty]
    norm_num

private theorem one_sub_sum_le_prod (s : Finset ℕ) (g : ℕ → ℝ)
    (h₀ : ∀ p ∈ s, 0 ≤ g p) (h₁ : ∀ p ∈ s, g p ≤ 1) :
    1 - ∑ p ∈ s, g p ≤ ∏ p ∈ s, (1 - g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp₀ := h₀ p (Finset.mem_insert_self p s)
    have hp₁ := h₁ p (Finset.mem_insert_self p s)
    have hs₀ : ∀ j ∈ s, 0 ≤ g j := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, g j ≤ 1 := fun j hj => h₁ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 - g p) * (1 - ∑ j ∈ s, g j) := by
        nlinarith only [mul_nonneg hp₀ (Finset.sum_nonneg hs₀)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs₀ hs₁) (sub_nonneg.mpr hp₁)

private theorem quartic_local (T p : ℕ) (hp : 20 ≤ p) :
    1 - quarticLoss p ≤ (1 - localMass (forbidden T) p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4 := by
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 0 < (p : ℝ) - 1 := by linarith
  have hc : (forbidden T p).card ≤ 4 := by
    have c₁ := Finset.card_insert_le (0 : ZMod p) ({-2, (T : ZMod p), (T : ZMod p) + 2} : Finset (ZMod p))
    have c₂ := Finset.card_insert_le (-2 : ZMod p) ({(T : ZMod p), (T : ZMod p) + 2} : Finset (ZMod p))
    have c₃ := Finset.card_insert_le (T : ZMod p) ({(T : ZMod p) + 2} : Finset (ZMod p))
    simp only [Finset.card_singleton] at c₃
    unfold forbidden
    omega
  have hm : localMass (forbidden T) p ≤ 4 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc) hp₀.le
  let u : ℝ := 1 / ((p : ℝ) - 1)
  have hu₀ : 0 ≤ u := one_div_nonneg.mpr hp₁.le
  have hu : u ≤ (1 : ℝ) / 6 := by
    apply (div_le_iff₀ hp₁).mpr
    linarith
  have hu₂ : u ^ 2 ≤ (1 : ℝ) / 36 := by
    calc
      _ ≤ ((1 : ℝ) / 6) ^ 2 := pow_le_pow_left₀ hu₀ hu 2
      _ = _ := by norm_num
  have hu₃ : u ^ 3 ≤ (1 / 6 : ℝ) * u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have hu₄ : u ^ 4 ≤ (1 / 36 : ℝ) * u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu₂ (sq_nonneg u)]
  have hLoss : quarticLoss p = 8 * u ^ 2 := by
    simp only [quarticLoss, u, div_pow, one_pow, mul_one_div]
  have hIdentity : (1 - 4 / (p : ℝ)) * (1 + u) ^ 4 =
      1 - 6 * u ^ 2 - 8 * u ^ 3 - 3 * u ^ 4 := by
    dsimp [u]
    field_simp [hp₀.ne', hp₁.ne']
    ring
  change 1 - quarticLoss p ≤ (1 - localMass (forbidden T) p) * (1 + u) ^ 4
  calc
    _ ≤ (1 - 4 / (p : ℝ)) * (1 + u) ^ 4 := by
      rw [hLoss, hIdentity]
      nlinarith only [hu₃, hu₄, sq_nonneg u]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) (by positivity)

private theorem uniform_log_density_four_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      c / (1 + Real.log ((B : ℝ) + 1)) ^ 4 ≤ density (forbidden T) w := by
  obtain ⟨K₀, hK₀, hSmall⟩ := uniform_log_density
  obtain ⟨K, hK, hBand⟩ := prime_product_band
  let c₁ : ℝ := 1 / (K₀ * (1 + Real.log ((19 : ℝ) + 1))) ^ 20
  have hK₀pos : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁ / 2 / K ^ 4, by positivity, ?_⟩
  intro B w T hwB hT
  let y := min w 19
  let S := y.primesLE
  let A := w.primesLE \ S
  let ratio (p : ℕ) : ℝ := (1 - localMass (forbidden T) p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4
  have hS : S ⊆ w.primesLE := Nat.primesLE_mono (min_le_left _ _)
  have hA : A ⊆ Finset.Icc 20 w := by
    intro p hp
    obtain ⟨hpw, hpS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpw, hpPrime⟩ := Nat.mem_primesLE.mp hpw
    have hp20 : 20 ≤ p := by
      by_contra! h
      exact hpS (Nat.mem_primesLE.mpr ⟨le_min hpw (by omega), hpPrime⟩)
    exact Finset.mem_Icc.mpr ⟨hp20, hpw⟩
  have hLoss₀ (p : ℕ) : 0 ≤ quarticLoss p := by unfold quarticLoss; positivity
  have hLoss₁ (p : ℕ) (hp : p ∈ A) : quarticLoss p ≤ 1 := by
    have hp20 : (20 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (hA hp)).1
    have hp₁ : 0 < (p : ℝ) - 1 := by linarith
    apply (div_le_iff₀ (sq_pos_of_pos hp₁)).mpr
    have hSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19)
      (show (19 : ℝ) ≤ (p : ℝ) - 1 by linarith) 2
    norm_num at hSq ⊢
    linarith
  have hSum : (∑ p ∈ A, quarticLoss p) ≤ (4 : ℝ) / 9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA (fun p _ _ => hLoss₀ p)).trans (quartic_loss_sum_le w)
  have hTail : (1 : ℝ) / 2 ≤ ∏ p ∈ A, ratio p := by
    have h := one_sub_sum_le_prod A quarticLoss (fun p _ => hLoss₀ p) hLoss₁
    calc
      _ ≤ ∏ p ∈ A, (1 - quarticLoss p) := by linarith only [hSum, h]
      _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hLoss₁ p hp))
        (fun p hp => quartic_local T p (Finset.mem_Icc.mp (hA hp)).1)
  have hRatio (s : Finset ℕ) : (∏ p ∈ s, ratio p) =
      (∏ p ∈ s, (1 - localMass (forbidden T) p)) * primeProduct s ^ 4 := by
    simp only [ratio, Finset.prod_mul_distrib, Finset.prod_pow, primeProduct]
  have hPrimeOne (z : ℕ) : 1 ≤ primeProduct z.primesLE := by
    unfold primeProduct
    apply Finset.one_le_prod₀
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]
  have hSmall₁ : c₁ ≤ density (forbidden T) y := hSmall 19 y T (min_le_right _ _) hT
  have hSmallRatio : c₁ ≤ ∏ p ∈ S, ratio p := by
    rw [hRatio]
    change c₁ ≤ density (forbidden T) y * primeProduct y.primesLE ^ 4
    exact hSmall₁.trans (le_mul_of_one_le_right (hc₁.le.trans hSmall₁)
      (one_le_pow₀ (hPrimeOne y)))
  have hAdjusted : c₁ / 2 ≤ density (forbidden T) w * primeProduct w.primesLE ^ 4 := by
    have hMul := mul_le_mul hTail hSmallRatio hc₁.le ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hTail)
    rw [Finset.prod_sdiff hS, hRatio] at hMul
    calc
      c₁ / 2 = ((1 : ℝ) / 2) * c₁ := by ring
      _ ≤ _ := hMul
  have hDensity : 0 ≤ density (forbidden T) w := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h.le
      (pow_nonneg (zero_le_one.trans (hPrimeOne w)) 4)
    linarith only [hc₁, hAdjusted, hn]
  let L : ℝ := 1 + Real.log ((B : ℝ) + 1)
  have hLpos : 0 < L := by
    have hlog : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by
      linarith only [Nat.cast_nonneg (α := ℝ) B])
    dsimp [L]
    linarith
  have hlog : Real.log ((w : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hwB 1)
  have hW : primeProduct w.primesLE ≤ K * L := by
    have hh := hBand w 0 (Nat.zero_le _)
    simp only [Nat.primesLE_zero, Finset.sdiff_empty, Nat.cast_zero, zero_add,
      Real.log_one, add_zero, div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (show 1 + Real.log ((w : ℝ) + 1) ≤ L by
      dsimp [L]
      linarith only [hlog]) hKpos.le)
  change c₁ / 2 / K ^ 4 / L ^ 4 ≤ density (forbidden T) w
  rw [div_div, ← mul_pow]
  apply (div_le_iff₀ (show 0 < (K * L) ^ 4 by positivity)).mpr
  exact hAdjusted.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (hPrimeOne w)) hW 4) hDensity)

/-- A direct replacement for the twenty-power logarithmic lower bound. -/
theorem uniform_log_density_four :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      1 / (K * (1 + Real.log ((B : ℝ) + 1))) ^ 4 ≤ density (forbidden T) w := by
  obtain ⟨c, hc, h⟩ := uniform_log_density_four_constant
  let K := max (1 : ℝ) (1 / c)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, ?_⟩
  intro B w T hw hT
  have hProd : (1 : ℝ) ≤ c * K := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_right _ _)
  have hPow : K ≤ K ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ 4)
  have hcK : (1 : ℝ) / K ^ 4 ≤ c :=
    (div_le_iff₀ (pow_pos hKpos _)).mpr
      (hProd.trans (mul_le_mul_of_nonneg_left hPow hc.le))
  rw [mul_pow, ← div_div]
  exact (div_le_div_of_nonneg_right hcK (pow_nonneg (by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (B : ℝ) + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) B])
    linarith) _)).trans (h B w T hw hT)

end
end ChenSquareSample.ChenMinor
