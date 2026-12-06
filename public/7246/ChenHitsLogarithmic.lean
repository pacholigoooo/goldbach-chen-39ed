import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# A logarithmic Chen convolution lower bound

The construction of the four weights in logarithmic_block is adapted from
the Apache-2.0 proof of ChenSquareSample.ChenMinor.block_saving in the
Goldbach project, snapshot de423746b17cfa099340988b7f9f45a04039cdf6.
It retains the upper bound on the genuine weight and uses the Euler
product comparison before the final power estimate.
-/

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut RoughModel WindowModel SieveFourier ChenSieve
open scoped Topology

private theorem triple_nat_tends : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

private theorem log_forbidden_admissible {n : ℕ} (hn : Nat.mod n 6 = 4) (p : ℕ) (hp : p.Prime) :
    (forbidden n p).card ≤ 4 ∧ localMass (forbidden n) p ≤ 4/5 := by
  have hcard : (forbidden n p).card ≤ 4 := by
    have h₁ := card_insert_le (0:ZMod p) ({-2,(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₂ := card_insert_le (-2:ZMod p) ({(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₃ := card_insert_le (n:ZMod p) ({(n:ZMod p)+2} : Finset (ZMod p))
    simp only [card_singleton] at h₃
    unfold forbidden
    omega
  refine ⟨hcard,?_⟩
  have hdec : 6*(n/6)+Nat.mod n 6 = n := Nat.div_add_mod n 6
  rw [hn] at hdec
  by_cases h2 : p=2
  · subst p
    have nc : (n:ZMod 2) = 0 := by
      exact (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
    have cc : (forbidden n 2).card = 1 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  by_cases h3 : p=3
  · subst p
    have nc : (n:ZMod 3) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
    have cc : (forbidden n 3).card = 2 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  change ((forbidden n p).card:ℝ)/(p:ℝ) ≤ 4/5
  rw [div_le_div_iff₀ (by linarith : (0:ℝ)<p) (by norm_num)]
  have hc : ((forbidden n p).card:ℝ) ≤ 4 := by exact_mod_cast hcard
  linarith


private theorem log_density_nonnegative (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p,p.Prime → localMass R p≤4/5) : 0≤density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]


theorem uniform_log_density :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      1 / (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 ≤ density (forbidden T) w := by
  obtain ⟨K, hK, hKbound⟩ := prime_product_band
  refine ⟨K, hK, ?_⟩
  intro B w T hw hT
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let V := density (forbidden T) w
  have hV : 0 ≤ V := log_density_nonnegative _ _ (fun p hp => (log_forbidden_admissible hT p hp).2)
  have hzero : density (forbidden T) 0 = 1 := by simp [density]
  have hcut := density_cut (forbidden T) (Nat.zero_le w) (log_forbidden_admissible hT)
  rw [hzero] at hcut
  have hlogB : 0 ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  have hlogW : Real.log ((w : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hw 1)
  have hband : primeProduct (w.primesLE \ (0 : ℕ).primesLE) ≤ K * (1 + Real.log ((B : ℝ) + 1)) := by
    have h := hKbound w 0 (Nat.zero_le w)
    simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero, div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hprod : 0 ≤ primeProduct (w.primesLE \ (0 : ℕ).primesLE) := by
    unfold primeProduct
    apply Finset.prod_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    positivity
  apply (div_le_iff₀ (show 0 < (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 by positivity)).mpr
  exact hcut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod hband 20) hV)

end ChenSquareSample.ChenMinor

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

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut RoughModel WindowModel SieveFourier ChenSieve
open scoped Topology


def LogBlockSaving : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
    (∀ n, 0 ≤ ν n ∧ 0 ≤ m n) ∧ (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
    (∀ n, m n + u n - v n ≤ ν n) ∧
    (∀ n, n ∉ Ioc N (2*N) → u n = 0 ∧ ν n + m n = 0) ∧
    (∀ n ∈ Ioc N (2*N), |u n| ≤ (N:ℝ)^e ∧ |ν n + m n| ≤ (N:ℝ)^e) ∧
    FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-κ)) ∧
    (∀ n, ν n ≤ Real.log ((3*N : ℕ) : ℝ)) ∧
    ∀ T : ℕ, 5*(2*N) ≤ 4*T → 4*T ≤ 7*(2*N) → T % 6 = 4 →
      c * (Real.log ((3*N : ℕ) : ℝ))^2 * ((3*N : ℕ) : ℝ) /
        (K * (1 + Real.log (((3*N : ℕ) : ℝ) + 1)))^4 +
        pairValue T v (fun n => ν n + m n) ≤ pairValue T m m


theorem logarithmic_block : LogBlockSaving := by
  classical
  obtain ⟨c₀,η,τ,K,hc₀,hη,hη',hτ,hτ',hpositive⟩ := positive_parameters
  obtain ⟨Cw,c,hCw,hc,hwindows⟩ := physical_block
  obtain ⟨C₀,D,hC₀,hphys⟩ := physical_presieve 2
  obtain ⟨U,s,hU,hmeans⟩ := mean_parameters
  let σ := τ/32
  have hσ : 0<σ := by dsimp only [σ]; positivity
  have hσ' : σ≤1/32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ,hκ,hκ',hmedium⟩ := medium_fourier hσ hσ'
  let b := D+3
  let A := U+Cw
  have hA : 1≤A := by dsimp only [A]; linarith only [hCw,hU]
  let j := min (κ/4) (min (η/16) (τ/16))
  have hj : 0<j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q,rank⟩ := (choose_rank hc hCw hc₀ hC₀ hA hj b s D).exists
  obtain ⟨hq,hθ,hθloss,hθ₁,hα,hα',hℓ,hℓγ,hℓj,hC,hδ,hδ',hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A*(q:ℝ)^s
  let G := 5*C^3
  let a := c₀*α^2
  let δ := rankError Cw c q
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hG : 0<G := by dsimp only [G]; positivity
  have ha : 0<a := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α≤1 := by change 2*α<1/262144 at hα'; linarith only [hα']
  have hℓκ : ℓ<κ/4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ<η/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ<τ/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α/2) (min (η/32) (τ/32))
  have hρ : 0<ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ<α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ≤η/32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ≤τ/32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ≤1/32 := by linarith only [hρη,hη']
  obtain ⟨W₀,hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀≤W := le_max_left ..
  have hWK : K≤W := le_max_right ..
  have hinc : U*(q:ℝ)^s≤C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw≤C := (le_add_of_nonneg_left (zero_le_one.trans hU)).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q:=q) (b:=b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k,hk,hk',hrows⟩ := fourier_rows (q:=q) (b:=b) (η:=η) (τ:=τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0<arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q≤1/128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q≤1/32 := by linarith only [hα']
  obtain ⟨v,hv,hv',hfour⟩ := block_fourier (q:=q) (b:=b) (η:=η) (τ:=τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenSquareSample.ChenMinor.uniform_log_density_four
  refine ⟨v,hv,hv',a^2/128,J,by positivity,hJ,?_⟩
  intro e he
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,triple_nat_tends.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    block_energy (η:=η) (τ:=τ) (b:=b) (q:=q) he hC hδ hδ',triple_nat_tends.eventually hphys,model_pair_lower,
    triple_nat_tends.eventually (square_density hε),eventually_ge_atTop (5:ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hN
  let B := 3*N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1<B := by dsimp only [B]; omega
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hBN : B≤4*N := by dsimp only [B]; omega
  have hNB : N≤B := by dsimp only [B]; omega
  have hBplus : 2*N+2≤B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV' (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a*L≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let g := fun n => m*roughWeight (2*N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n-blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2≤w := (show 2≤ max W 3 from (by decide : 2≤3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0<z := (show 0<w by omega).trans_le sb.w_z
  refine ⟨ν,g,u,debit',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨?_,mul_nonneg hm' (rough_weight_bounds ..).1⟩
    by_cases hn : n∈Ioc N (2*N)
    · exact (genuine_bounds hL w n).1.trans_eq (show ν n=genuine B w n from ite_eq_left hn).symm
    · change 0≤onBlock N (genuine B w) n; rw [onBlock,ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n≠0 := by intro h; apply hn; by_cases h' : n∈Ioc N (2*N) <;> simp [ν,onBlock,h',h]
    exact ⟨(genuine_support hg).1,(genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n=0 := ite_eq_right hn
    have hg : roughWeight (2*N) w n=0 := (rough_on_block N w n).trans (ite_eq_right hn)
    refine ⟨ite_eq_right hn,?_⟩
    change ν n+m*roughWeight (2*N) w n=0
    rw [hν,hg,mul_zero,add_zero]
  · intro n hn
    change |onBlock N _ n|≤_ ∧ _
    rw [onBlock,ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ Real.log (B : ℝ)
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · intro T hl hu hT
    let V := density (forbidden T) w
    have hV : 0≤V := log_density_nonnegative _ _ (fun p hp => (log_forbidden_admissible hT p hp).2)
    have hmodel := hm₀ T w m sm.cutoff hl hu hT
    have hdebit := hb₀ T w b q (partners B T w) α δ hT hw sm.cutoffB (le_refl b) (Subset.rfl) hα hα₁ sm.small_log hδ
    have hsquare := hs₀ T z w hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin (N:=N) (B:=B) (T:=T) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D) C C₀ G a δ α m
      hBplus hBN hz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebit hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    have hbase : a^2/128*L^2*(B:ℝ)/(J*(1+Real.log ((B:ℝ)+1)))^4 ≤ a^2/128*L^2*(B:ℝ)*V := by
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hden (show 0 ≤ a^2/128*L^2*(B:ℝ) by positivity))
    exact (add_le_add hbase (le_refl _)).trans hmargin

end ChenSquareSample.ChenMinor

namespace GoldbachChenRightWindow

open Finset Filter
open scoped Topology Classical

/-!
The fixed right endpoint is five. The final theorem counts actual representations
in every sufficiently large right-hand window and obtains a logarithmic lower
bound for their number of distinct targets.
-/

abbrev P2 (n : ℕ) : Prop := n.primeFactorsList.length ≤ 2

abbrev LeftEndpoint (p : ℕ) : Prop := p.Prime ∧ P2 (p + 2)

abbrev RightEndpoint (q : ℕ) : Prop :=
  (q.Prime ∧ P2 (q + 2)) ∧ (q + 6).Prime ∧ P2 (q + 6 + 2)

abbrev HasRepresentation (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), LeftEndpoint p ∧ RightEndpoint (n - p)

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

/-- A Chen prime congruent to five modulo six gives a true target with right endpoint five. -/
theorem success_at_five {p : ℕ} (hp : LeftEndpoint p) (hMod : p % 6 = 5) :
    (p + 5) % 6 = 4 ∧ HasRepresentation (p + 5) := by
  refine ⟨by omega, p, mem_range.mpr (by omega), hp, ?_⟩
  rw [show p + 5 - p = 5 by omega]
  change (Nat.Prime 5 ∧ P2 7) ∧ Nat.Prime 11 ∧ P2 13
  refine ⟨⟨by decide, ?_⟩, by decide, ?_⟩
  · change (7 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]
    decide
  · change (13 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 13)]
    decide

open ChenSquareSample

private def squareBand (N : ℕ) : Finset ℕ :=
  Ioc (44 * (Nat.sqrt N / 60)) (45 * (Nat.sqrt N / 60))

private theorem squareBand_geometry {N : ℕ} (hN : 12960000 ≤ N) :
    squareBand N ⊆ Icc 1 N ∧ Real.sqrt (N : ℝ) / 120 ≤ ((squareBand N).card : ℝ) ∧
    ∀ t ∈ squareBand N, 3 * N < 6 * t ^ 2 + 4 ∧ 4 * (6 * t ^ 2 + 4) ≤ 7 * (2 * N) := by
  let r := Nat.sqrt N / 60
  have hs : 3600 ≤ Nat.sqrt N := Nat.le_sqrt'.2 (by norm_num; exact hN)
  have hr : 60 ≤ r := by dsimp [r]; omega
  have hLow : (60 * r) ^ 2 ≤ N :=
    (Nat.pow_le_pow_left (show 60 * r ≤ Nat.sqrt N by dsimp [r]; omega) 2).trans (Nat.sqrt_le' N)
  have hHigh : N < (60 * (r + 1)) ^ 2 :=
    (Nat.lt_succ_sqrt' N).trans_le (Nat.pow_le_pow_left
      (show Nat.sqrt N + 1 ≤ 60 * (r + 1) by dsimp [r]; omega) 2)
  have hCard : (squareBand N).card = r := by
    change (Ioc (44 * r) (45 * r)).card = r
    rw [Nat.card_Ioc]
    omega
  have hSqrtNat : Nat.sqrt N + 1 ≤ 120 * r := by dsimp [r] at *; omega
  have hSqrtReal : (Nat.sqrt N : ℝ) + 1 ≤ 120 * (r : ℝ) := by exact_mod_cast hSqrtNat
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨htLo, htHi⟩ := mem_Ioc.mp (show t ∈ Ioc (44 * r) (45 * r) from ht)
    have hsn := Nat.sqrt_le_self N
    exact mem_Icc.mpr ⟨by omega, by dsimp [r] at *; omega⟩
  · rw [hCard]
    linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := N), hSqrtReal]
  · intro t ht
    obtain ⟨htLo, htHi⟩ := mem_Ioc.mp (show t ∈ Ioc (44 * r) (45 * r) from ht)
    have htLoSq := Nat.pow_le_pow_left htLo.le 2
    have htHiSq := Nat.pow_le_pow_left htHi 2
    have hrSq : 60 * r ≤ r ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right r hr
    constructor <;> nlinarith only [hr, hrSq, htLoSq, htHiSq, hLow, hHigh]

private theorem convolution_as_pairs (n : ℕ) (S : Finset ℕ) (u w : ℕ → ℝ)
    (hu : ∀ a, a ∉ S → u a = 0) (hw : ∀ a, a ∉ S → w a = 0) :
    (∑ a ∈ S, ∑ b ∈ S, if a + b = n then u a * w b else 0) = pairValue n u w := by
  have hRow (a : ℕ) : (∑ b ∈ S, if a + b = n then u a * w b else 0) =
      if a ≤ n then u a * w (n - a) else 0 := by
    by_cases ha : a ≤ n
    · have he (b : ℕ) : a + b = n ↔ b = n - a := by omega
      by_cases hb : n - a ∈ S
      · simp [he, ha, hb]
      · simp [he, ha, hb, hw _ hb]
    · have he (b : ℕ) : a + b ≠ n := by omega
      simp [ha, he]
  simp_rw [hRow]
  rw [← sum_filter]
  unfold pairValue
  refine sum_subset (fun a ha => mem_range.mpr (by have := (mem_filter.mp ha).2; omega)) ?_
  intro a ha hNot
  have hOutside : a ∉ S := by
    intro hIn
    exact hNot (mem_filter.mpr ⟨hIn, Nat.lt_succ_iff.mp (mem_range.mp ha)⟩)
  simp [hu a hOutside]

private theorem block_square_energy (N : ℕ) (e : ℝ) (hN : 0 < N) (f : ℕ → ℝ)
    (hBound : ∀ a ∈ Ioc N (2 * N), |f a| ≤ (N : ℝ) ^ e) :
    (∑ a ∈ Ioc N (2 * N), f a ^ 2) ≤ (N : ℝ) ^ (1 + 2 * e) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCard : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _a ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := by
      apply sum_le_sum
      intro a ha
      rw [← sq_abs (f a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound a ha) 2
    _ = (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by rw [sum_const, nsmul_eq_mul, hCard]
    _ = (N : ℝ) ^ (1 + 2 * e) := by
      rw [← Real.rpow_mul_natCast hn.le]
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1
      norm_num
      ring

/-- A quadratic target near the top of the model's target interval has small signed error. -/
private theorem eventually_quadratic_error (κ e : ℝ) (he : 0 < e) (hGap : 0 < 2 * κ - 11 * e) :
    ∀ᶠ N : ℕ in atTop, 12960000 ≤ N ∧ ∀ u w : ℕ → ℝ,
      (∀ a, a ∉ Ioc N (2 * N) → u a = 0 ∧ w a = 0) →
      (∀ a ∈ Ioc N (2 * N), |u a| ≤ (N : ℝ) ^ e ∧ |w a| ≤ (N : ℝ) ^ e) →
      ChenMinor.FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      ∃ t ∈ squareBand N, |pairValue (6 * t ^ 2 + 4) u w| ≤ (N : ℝ) ^ (1 - e) / 2 := by
  obtain ⟨C, hC, hQuadratic⟩ := large_quadratic_convolutions he
  have hPow := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (12960000 : ℕ), hPow.eventually_gt_atTop (230400 * C)]
    with N hN hLarge
  refine ⟨hN, ?_⟩
  intro u w hOutside hInside hFourier
  have hNPos : 0 < N := by omega
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hH : 0 < (N : ℝ) ^ (1 - e) / 2 := by positivity
  obtain ⟨hSub, hCard, _⟩ := squareBand_geometry hN
  let S := Ioc N (2 * N)
  by_contra! hNone
  have hApply := hQuadratic N (by omega) (squareBand N) hSub S S u w
    ((N : ℝ) ^ (1 - κ)) ((N : ℝ) ^ (1 - e) / 2) hH (fun x _ => hFourier x) (by
      intro t ht
      rw [convolution_as_pairs _ S u w (fun a ha => (hOutside a ha).1) (fun a ha => (hOutside a ha).2)]
      exact (hNone t ht).le)
  have hU := block_square_energy N e hNPos u (fun a ha => (hInside a ha).1)
  have hW := block_square_energy N e hNPos w (fun a ha => (hInside a ha).2)
  have hLo : (((N : ℝ) ^ (1 - e)) / 2) ^ 4 * (Real.sqrt (N : ℝ) / 120) ^ 2 =
      (N : ℝ) ^ (5 - 4 * e) / 230400 := by
    rw [div_pow, div_pow, Real.sq_sqrt hPos.le, ← Real.rpow_mul_natCast hPos.le]
    norm_num
    calc
      _ = ((N : ℝ) ^ ((1 - e) * 4) * (N : ℝ) ^ (1 : ℝ)) / 230400 := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hPos, show (1 - e) * 4 + 1 = 5 - 4 * e by ring]
  have hHi : C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) ^ (1 + 2 * e)) *
      ((N : ℝ) ^ (1 + 2 * e)) ^ 2 = C * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := by
    simp only [← Real.rpow_mul_natCast hPos.le, Nat.cast_ofNat]
    calc
      _ = C * ((N : ℝ) ^ e * (N : ℝ) ^ ((1 - κ) * 2) * (N : ℝ) ^ (1 + 2 * e) *
          (N : ℝ) ^ ((1 + 2 * e) * 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hPos, ← Real.rpow_add hPos, ← Real.rpow_add hPos,
          show e + (1 - κ) * 2 + (1 + 2 * e) + (1 + 2 * e) * 2 = 5 - 2 * κ + 7 * e by ring]
  have hIneq : (N : ℝ) ^ (5 - 4 * e) / 230400 ≤ C * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := calc
    _ = ((N : ℝ) ^ (1 - e) / 2) ^ 4 * (Real.sqrt (N : ℝ) / 120) ^ 2 := hLo.symm
    _ ≤ ((N : ℝ) ^ (1 - e) / 2) ^ 4 * ((squareBand N).card : ℝ) ^ 2 := by
      gcongr
    _ ≤ C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * (∑ a ∈ S, u a ^ 2) *
        (∑ a ∈ S, w a ^ 2) ^ 2 := hApply
    _ ≤ C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) ^ (1 + 2 * e)) *
        ((N : ℝ) ^ (1 + 2 * e)) ^ 2 := by gcongr
    _ = _ := hHi
  have hScaled : (N : ℝ) ^ (5 - 4 * e) ≤ (230400 * C) * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := calc
    _ ≤ (C * (N : ℝ) ^ (5 - 2 * κ + 7 * e)) * 230400 :=
      (div_le_iff₀ (by norm_num)).mp hIneq
    _ = _ := by ring
  rw [show 5 - 4 * e = (2 * κ - 11 * e) + (5 - 2 * κ + 7 * e) by ring, Real.rpow_add hPos] at hScaled
  exact hLarge.not_ge (le_of_mul_le_mul_right hScaled (Real.rpow_pos_of_pos hPos _))

noncomputable def RightChens (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun p => LeftEndpoint p ∧ p % 6 = 5)

noncomputable def RightWindowFiveHits (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun n => n % 6 = 4 ∧ 5 ≤ n ∧ LeftEndpoint (n - 5))

noncomputable def RightWindowHits (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun n => n % 6 = 4 ∧ HasRepresentation n)

theorem right_window_five_subset (N : ℕ) : RightWindowFiveHits N ⊆ RightWindowHits N := by
  intro n hn
  obtain ⟨hnI, hnMod, hnFive, hnLeft⟩ := mem_filter.mp hn
  have hpMod : (n - 5) % 6 = 5 := by omega
  have hnRep := (success_at_five hnLeft hpMod).2
  rw [Nat.sub_add_cancel hnFive] at hnRep
  exact mem_filter.mpr ⟨hnI, hnMod, hnRep⟩

private theorem prime_pair_mod_six {p q T : ℕ} (hSum : p + q = T) (hMod : T % 6 = 4)
    (hp : p.Prime) (hq : q.Prime) (hpLarge : 3 < p) (hqLarge : 3 < q) :
    p % 6 = 5 ∧ q % 6 = 5 := by
  have hp2 := prime_mod_ne_zero hp (d := 2) (by decide) (by omega)
  have hq2 := prime_mod_ne_zero hq (d := 2) (by decide) (by omega)
  have hp3 := prime_mod_ne_zero hp (d := 3) (by decide) hpLarge
  have hq3 := prime_mod_ne_zero hq (d := 3) (by decide) hqLarge
  have hResidueThree : p % 3 = 2 ∧ q % 3 = 2 := by constructor <;> omega
  exact ⟨by omega, by omega⟩

private theorem convolution_le_right_count (N T : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hT : 3 * N < T) (hMod : T % 6 = 4)
    (ν : ℕ → ℝ) (hNonneg : ∀ a, 0 ≤ ν a)
    (hSupport : ∀ a, ν a ≠ 0 → a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a)
    (hWeight : ∀ a ∈ Ioc N (2 * N), ν a ≤ W) :
    pairValue T ν ν ≤ (2 * ((RightChens N).card : ℝ)) * W ^ 2 := by
  let R := RightChens N
  let A := (range (T + 1)).filter (fun a => ν a ≠ 0 ∧ ν (T - a) ≠ 0)
  have hSubset : A ⊆ R ∪ R.image (fun b => T - b) := by
    intro a ha
    obtain ⟨haT, haNZ, hbNZ⟩ := mem_filter.mp ha
    let b := T - a
    have haLe : a ≤ T := Nat.lt_succ_iff.mp (mem_range.mp haT)
    have haSum : a + b = T := Nat.add_sub_of_le haLe
    obtain ⟨haB, haLarge, haChen⟩ := hSupport a haNZ
    obtain ⟨hbB, hbLarge, hbChen⟩ := hSupport b hbNZ
    obtain ⟨haMod, hbMod⟩ := prime_pair_mod_six haSum hMod haChen.1 hbChen.1 haLarge hbLarge
    by_cases haRight : N + N / 2 < a
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp haB).2⟩, haChen, haMod⟩)
    · have hbTop := (mem_Ioc.mp hbB).2
      have hbRight : b ∈ R := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hbTop⟩, hbChen, hbMod⟩
      exact mem_union_right _ (mem_image.mpr ⟨b, hbRight, by omega⟩)
  have hCard : A.card ≤ 2 * R.card := calc
    A.card ≤ (R ∪ R.image (fun b => T - b)).card := card_le_card hSubset
    _ ≤ R.card + (R.image (fun b => T - b)).card := card_union_le _ _
    _ ≤ R.card + R.card := Nat.add_le_add_left card_image_le _
    _ = _ := by omega
  have hCardReal : (A.card : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hCard
  unfold pairValue
  calc
    _ = ∑ a ∈ A, ν a * ν (T - a) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha haNot
      by_cases haa : ν a = 0
      · simp [haa]
      · by_cases hab : ν (T - a) = 0
        · simp [hab]
        · exact (haNot (mem_filter.mpr ⟨ha, haa, hab⟩)).elim
    _ ≤ ∑ _a ∈ A, W ^ 2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨_, hNZ₁, hNZ₂⟩ := mem_filter.mp ha
      rw [pow_two]
      exact mul_le_mul (hWeight a (hSupport a hNZ₁).1) (hWeight _ (hSupport _ hNZ₂).1)
        (hNonneg _) hW
    _ = (A.card : ℝ) * W ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardReal (sq_nonneg _)

private theorem right_chens_le_hits_add (N : ℕ) :
    (RightChens N).card ≤ (RightWindowFiveHits N).card + 5 := by
  let P := RightChens N
  let A := P.filter (fun p => p + 5 ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + 5 ≤ 2 * N)
  have hA : A.card ≤ (RightWindowFiveHits N).card := by
    apply card_le_card_of_injOn (fun p => p + 5)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpI, hpChen, hpMod⟩ := mem_filter.mp hpR
      have hpLo := (mem_Icc.mp hpI).1
      change p + 5 ∈ RightWindowFiveHits N
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, (success_at_five hpChen hpMod).1, by omega, ?_⟩
      rwa [show p + 5 - 5 = p by omega]
    · intro p _ q _ h
      change p + 5 = q + 5 at h
      omega
  have hB : B.card ≤ 5 := by
    have hSubset : B ⊆ Icc (2 * N - 4) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp hpR).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowFiveHits N).card + 5
  omega

/-- Every sufficiently large right window contains genuine frozen-task hits with fixed right endpoint five.
The input from the library is the unconditional Fourier estimate for the Chen block weight. -/
theorem right_window_five_hits_subpower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (1 - ε) ≤ ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨κ, hκ, _, hBlock⟩ := ChenMinor.block_saving
  let e := min (κ / 16) (ε / 4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hGap : 0 < 2 * κ - 11 * e := by
    linarith only [hκ, min_le_left (κ / 16) (ε / 4)]
  have hGain : 0 < ε - 3 * e := by
    linarith only [hε, min_le_right (κ / 16) (ε / 4)]
  have hPower := (tendsto_rpow_atTop hGain).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [hBlock e he, eventually_quadratic_error κ e he hGap,
    hPower.eventually_ge_atTop 24] with N hBlockN hQuadN hGainN
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinorant, hOutside, hWeight, hFourier, hMain⟩ := hBlockN
  obtain ⟨hN, hQuad⟩ := hQuadN
  let w : ℕ → ℝ := fun a => ν a + m a
  obtain ⟨t, ht, hSmall⟩ := hQuad u w hOutside hWeight hFourier
  let T := 6 * t ^ 2 + 4
  obtain ⟨hT, hTUpper⟩ := (squareBand_geometry hN).2.2 t ht
  have hMod : T % 6 = 4 := by dsimp only [T]; omega
  have hModel := hMain T (by dsimp only [T]; omega) hTUpper hMod
  have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1)
    (fun a => (hPositive a).2) hMinorant
  have hSmallLo : -(N : ℝ) ^ (1 - e) / 2 ≤ pairValue T u w := by
    have hh := (abs_le.mp hSmall).1
    dsimp only [T]
    linarith only [hh]
  have hPairLo : (N : ℝ) ^ (1 - e) / 2 ≤ pairValue T ν ν := by
    change (N : ℝ) ^ (1 - e) + pairValue T v w ≤ pairValue T m m at hModel
    change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
    linarith only [hModel, hSieve, hSmallLo]
  have hSupport (a : ℕ) (ha : ν a ≠ 0) : a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a := by
    refine ⟨?_, hChen a ha⟩
    by_contra hOut
    exact ha (by linarith only [(hOutside a hOut).2, (hPositive a).1, (hPositive a).2])
  have hν (a : ℕ) (ha : a ∈ Ioc N (2 * N)) : ν a ≤ (N : ℝ) ^ e :=
    (le_add_of_nonneg_right (hPositive a).2).trans ((le_abs_self _).trans (hWeight a ha).2)
  have hPairHi := convolution_le_right_count N T ((N : ℝ) ^ e) (by positivity) hT hMod
    ν (fun a => (hPositive a).1) hSupport hν
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hνCount : (N : ℝ) ^ (1 - 3 * e) / 4 ≤ ((RightChens N).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * (((N : ℝ) ^ e) ^ 2) by positivity)
    calc
      _ = (N : ℝ) ^ (1 - e) / 2 := by
        rw [← Real.rpow_mul_natCast hPos.le]
        norm_num
        calc
          _ = ((N : ℝ) ^ (1 - 3 * e) * (N : ℝ) ^ (e * 2)) / 2 := by ring
          _ = _ := by rw [← Real.rpow_add hPos, show 1 - 3 * e + e * 2 = 1 - e by ring]
      _ ≤ (2 * ((RightChens N).card : ℝ)) * (((N : ℝ) ^ e) ^ 2) := hPairLo.trans hPairHi
      _ = _ := by ring
  have hGainN' : (24 : ℝ) ≤ (N : ℝ) ^ (ε - 3 * e) := hGainN
  have hMargin : 6 * (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - 3 * e) / 4 := calc
    _ = (24 * (N : ℝ) ^ (1 - ε)) / 4 := by ring
    _ ≤ ((N : ℝ) ^ (ε - 3 * e) * (N : ℝ) ^ (1 - ε)) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGainN' (by positivity)) (by norm_num)
    _ = _ := by rw [← Real.rpow_add hPos, show ε - 3 * e + (1 - ε) = 1 - 3 * e by ring]
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hOne := Real.one_le_rpow hN₁ (sub_nonneg.mpr hε₁)
  have hShift : ((RightChens N).card : ℝ) ≤ ((RightWindowFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  linarith only [hνCount, hMargin, hOne, hShift]

theorem right_window_hits_subpower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (1 - ε) ≤ ((RightWindowHits N).card : ℝ) := by
  obtain ⟨N₀, h⟩ := right_window_five_hits_subpower ε hε hε₁
  exact ⟨N₀, fun N hN => (h N hN).trans (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

private noncomputable def logDenominator (N : ℕ) : ℝ := 1 + Real.log (((3 * N : ℕ) : ℝ) + 1)

private noncomputable def logBlockScale (c K : ℝ) (N : ℕ) : ℝ :=
  c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * ((3 * N : ℕ) : ℝ) /
    (K * logDenominator N) ^ 4

private theorem logDenominator_pos (N : ℕ) : 0 < logDenominator N := by
  have hLog : 0 ≤ Real.log (((3 * N : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold logDenominator
  linarith

private theorem eventually_logDenominator_le (e D : ℝ) (he : 0 < e) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧ logDenominator N ^ 4 ≤ D * (N : ℝ) ^ e := by
  let G : ℝ := 2 + Real.log 4
  have hLog₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hG : 0 < G := by dsimp [G]; linarith
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) he).bound
    (show 0 < D / G ^ 4 by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hO hNLog hN
  change 1 ≤ Real.log (N : ℝ) at hNLog
  change ‖Real.log (N : ℝ) ^ (4 : ℝ)‖ ≤ D / G ^ 4 * ‖(N : ℝ) ^ e‖ at hO
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hNLog) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hO
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : 0 < (N : ℝ) := by linarith
  have hArg : ((3 * N : ℕ) : ℝ) + 1 ≤ 4 * (N : ℝ) := by
    push_cast
    linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hNPos.ne'] at hLogLe
  refine ⟨hNLog, ?_⟩
  have hDen : logDenominator N ≤ G * Real.log (N : ℝ) := by
    unfold logDenominator G
    nlinarith only [hLogLe, mul_nonneg (by linarith only [hLog₄] : 0 ≤ 1 + Real.log 4)
      (sub_nonneg.mpr hNLog)]
  calc
    _ ≤ (G * Real.log (N : ℝ)) ^ 4 := pow_le_pow_left₀ (logDenominator_pos N).le hDen _
    _ = G ^ 4 * (Real.log (N : ℝ)) ^ 4 := mul_pow _ _ _
    _ ≤ G ^ 4 * (D / G ^ 4 * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hO (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hG.ne')]

/-- The logarithmic block estimate yields many genuine hits with the fixed right endpoint five. -/
theorem right_window_five_hits_log_of_blocks (hBlocks : ChenMinor.LogBlockSaving) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 4 ≤
        ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨κ, hκ, _, c, K, hc, hK, hBlock⟩ := hBlocks
  let e : ℝ := κ / 16
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 11 * e := by dsimp [e]; linarith
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  let A : ℝ := 3 * c / (4 * K ^ 4)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A / 2, by positivity, eventually_atTop.mp ?_⟩
  have hGrowth := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_quadratic_error κ e he hGap,
    eventually_logDenominator_le e (c / K ^ 4) he (by positivity),
    eventually_logDenominator_le (1 / 2) 1 (by norm_num) zero_lt_one,
    hGrowth.eventually_ge_atTop (10 / A)] with N hBlockN hQuadN hDenSmall hDenHalf hGrowthN
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinorant, hOutside, hWeight, hFourier, hLogWeight, hMain⟩ := hBlockN
  obtain ⟨hN, hQuad⟩ := hQuadN
  let w : ℕ → ℝ := fun n => ν n + m n
  obtain ⟨t, ht, hError⟩ := hQuad u w hOutside hWeight hFourier
  let T := 6 * t ^ 2 + 4
  obtain ⟨hT, hTUpper⟩ := (squareBand_geometry hN).2.2 t ht
  have hMod : T % 6 = 4 := by dsimp [T]; omega
  have hModel := hMain T (by dsimp only [T]; omega) hTUpper hMod
  change logBlockScale c K N + pairValue T v w ≤ pairValue T m m at hModel
  have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1)
    (fun a => (hPositive a).2) hMinorant
  change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
  have hErrLo : -(N : ℝ) ^ (1 - e) / 2 ≤ pairValue T u w := by
    have h := (abs_le.mp hError).1
    dsimp only [T]
    linarith only [h]
  have hNPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTriple : ((3 * N : ℕ) : ℝ) = 3 * (N : ℝ) := by push_cast; rfl
  let W := Real.log ((3 * N : ℕ) : ℝ)
  have hW₁ : 1 ≤ W := hDenSmall.1.trans (Real.log_le_log hNPos (by rw [hTriple]; linarith))
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  have hD : 0 < logDenominator N := logDenominator_pos N
  have hBlockDen : (K * logDenominator N) ^ 4 ≤ c * (N : ℝ) ^ e := by
    rw [mul_pow]
    calc
      _ ≤ K ^ 4 * (c / K ^ 4 * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hDenSmall.2 (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hKPos.ne')]
  have hFloor : (N : ℝ) ^ (1 - e) ≤ logBlockScale c K N := by
    apply (le_div_iff₀ (show 0 < (K * logDenominator N) ^ 4 by positivity)).2
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (c * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hBlockDen (by positivity)
      _ = c * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = c * (N : ℝ) := by rw [← Real.rpow_add hNPos, sub_add_cancel, Real.rpow_one]
      _ ≤ c * W ^ 2 * ((3 * N : ℕ) : ℝ) := by
        rw [hTriple]
        have hW₂ : 1 ≤ W ^ 2 := by
          simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hW₁ 2
        calc
          _ ≤ c * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
          _ = c * 1 * (3 * (N : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₂ hc.le) (by positivity)
  have hPairLo : logBlockScale c K N / 2 ≤ pairValue T ν ν := by
    linarith only [hModel, hSieve, hErrLo, hFloor]
  have hSupport (a : ℕ) (ha : ν a ≠ 0) : a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a := by
    refine ⟨?_, hChen a ha⟩
    by_contra hOut
    exact ha (by linarith only [(hOutside a hOut).2, (hPositive a).1, (hPositive a).2])
  have hPairHi := convolution_le_right_count N T W hW.le hT hMod ν
    (fun a => (hPositive a).1) hSupport (fun a _ => hLogWeight a)
  have hCount : A * (N : ℝ) / logDenominator N ^ 4 ≤ ((RightChens N).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * W ^ 2 by positivity)
    calc
      _ = logBlockScale c K N / 2 := by
        change (3 * c / (4 * K ^ 4)) * (N : ℝ) / logDenominator N ^ 4 * (2 * W ^ 2) =
          c * W ^ 2 * ((3 * N : ℕ) : ℝ) / (K * logDenominator N) ^ 4 / 2
        rw [hTriple, mul_pow K]
        field_simp [ne_of_gt hKPos, ne_of_gt hD]
        ring
      _ ≤ (2 * ((RightChens N).card : ℝ)) * W ^ 2 := hPairLo.trans hPairHi
      _ = _ := by ring
  have hGrowthN' : 10 / A ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hGrowthN
  have hMargin : 10 ≤ A * (N : ℝ) / logDenominator N ^ 4 := by
    apply (le_div_iff₀ (pow_pos hD _)).2
    have hDen : logDenominator N ^ 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by simpa using hDenHalf.2
    calc
      _ ≤ 10 * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hDen (by norm_num)
      _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * A) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hGrowthN') (by positivity)
      _ = A * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hNPos]; norm_num
  have hShift : ((RightChens N).card : ℝ) ≤ ((RightWindowFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  change (A / 2) * (N : ℝ) / logDenominator N ^ 4 ≤ ((RightWindowFiveHits N).card : ℝ)
  rw [show (A / 2) * (N : ℝ) / logDenominator N ^ 4 =
    (A * (N : ℝ) / logDenominator N ^ 4) / 2 by ring]
  linarith only [hCount, hMargin, hShift]

theorem right_window_hits_log_of_blocks (hBlocks : ChenMinor.LogBlockSaving) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 4 ≤
        ((RightWindowHits N).card : ℝ) := by
  obtain ⟨a, ha, N₀, hN₀⟩ := right_window_five_hits_log_of_blocks hBlocks
  exact ⟨a, ha, N₀, fun N hN => (hN₀ N hN).trans
    (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

theorem right_window_five_hits_log :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 4 ≤
        ((RightWindowFiveHits N).card : ℝ) :=
  right_window_five_hits_log_of_blocks ChenMinor.logarithmic_block

theorem right_window_hits_log :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 4 ≤
        ((RightWindowHits N).card : ℝ) :=
  right_window_hits_log_of_blocks ChenMinor.logarithmic_block

end GoldbachChenRightWindow
