import Mathlib
import Mathlib.Tactic.Primality.Lucas
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# Shared Chen summands in every eligible class modulo thirty

This file counts distinct targets in the right half of each dyadic window.
Every target counted by the fixed-five theorem has a common left summand
in its representations with right summands five and eleven.

The block construction and the convolution Parseval calculation adapt the
Apache-2.0 Goldbach project modules Taskbce67d4a088a33fc40a0cd0d and
ChenPrescribedProgressions at de423746b17cfa099340988b7f9f45a04039cdf6.
The four-factor density comparison is from the research note in PR 7246.
-/

namespace ChenRightWindowLogTwo.Density

open ChenSquareSample ChenSquareSample.ChenMinor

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

end ChenRightWindowLogTwo.Density

namespace ChenRightWindowLogTwo.Density

open ChenSquareSample ChenSquareSample.ChenMinor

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
end ChenRightWindowLogTwo.Density

namespace ChenRightWindowLogTwo.Targets

open Finset
open scoped Classical

abbrev P2 (n : ℕ) : Prop := n.primeFactorsList.length ≤ 2

abbrev LeftEndpoint (p : ℕ) : Prop := p.Prime ∧ P2 (p + 2)

abbrev RightEndpoint (q : ℕ) : Prop :=
  (q.Prime ∧ P2 (q + 2)) ∧ (q + 6).Prime ∧ P2 (q + 6 + 2)

abbrev HasRepresentation (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), LeftEndpoint p ∧ RightEndpoint (n - p)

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

end ChenRightWindowLogTwo.Targets

/-!
# Mass of the genuine Chen weight in a dyadic block
-/

namespace ChenRightWindowLogTwo

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open scoped Classical Topology

noncomputable def scaleLog (N : ℕ) : ℝ := 1 + Real.log (((3 * N : ℕ) : ℝ) + 1)

theorem scale_log_pos (N : ℕ) : 0 < scaleLog N := by
  unfold scaleLog
  have h := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (3 * N)))
  linarith

theorem scale_log_ge_block_log (N : ℕ) : Real.log ((3 * N : ℕ) : ℝ) ≤ scaleLog N := by
  by_cases hN : N = 0
  · simp [hN, scaleLog]
  have hPos : 0 < ((3 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := Real.log_le_log hPos (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 1 by linarith)
  unfold scaleLog
  linarith

theorem eventually_scale_log_pow_le (k : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, scaleLog N ^ k ≤ c * (N : ℝ) ^ ε := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound
    (show 0 < c / (4 : ℝ) ^ k by positivity)
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hSmallN hLogN hN
  change 1 ≤ Real.log (N : ℝ) at hLogN
  change ‖Real.log (N : ℝ) ^ (k : ℝ)‖ ≤ c / (4 : ℝ) ^ k * ‖(N : ℝ) ^ ε‖ at hSmallN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLogN) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmallN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hArg : ((3 * N : ℕ) : ℝ) + 1 ≤ 4 * (N : ℝ) := by push_cast; linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hNPos.ne'] at hLogLe
  have hLog₄ : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hDen : scaleLog N ≤ 4 * Real.log (N : ℝ) := by
    unfold scaleLog
    linarith only [hLogLe, hLog₄, hLogN]
  calc
    _ ≤ (4 * Real.log (N : ℝ)) ^ k := pow_le_pow_left₀ (scale_log_pos N).le hDen _
    _ = (4 : ℝ) ^ k * Real.log (N : ℝ) ^ k := mul_pow ..
    _ ≤ (4 : ℝ) ^ k * (c / (4 : ℝ) ^ k * (N : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hSmallN (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]

private def twinRoots (p : ℕ) : Finset (ZMod p) := {0, -2}

private theorem twin_roots_card_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (twinRoots p).card = 2 := by
  have hNe : (0 : ZMod p) ≠ -2 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      linear_combination h
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  rw [twinRoots, card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton]

private theorem twin_roots_admissible (p : ℕ) (hp : p.Prime) :
    (twinRoots p).card ≤ 4 ∧ localMass twinRoots p ≤ 4 / 5 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  have hCard := twin_roots_card_two hp h₂
  rw [localMass, hCard]
  have h₃ : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
  refine ⟨by decide, (div_le_iff₀ (show (0 : ℝ) < p by linarith)).mpr ?_⟩
  push_cast
  linarith

private theorem twin_factor_le (p : ℕ) (hp : p.Prime) :
    (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ if p = 2 then 2 else 1 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  rw [ite_eq_right h₂, localMass, twin_roots_card_two hp h₂]
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hPos : 0 < (p : ℝ) := by linarith
  have hM : 0 < (p : ℝ) - 1 := by linarith
  have hEq : (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 =
      1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hPos.ne', hM.ne']
    ring
  change (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ 1
  rw [hEq]
  have := one_div_nonneg.mpr (sq_nonneg ((p : ℝ) - 1))
  linarith

private theorem twin_density_le (w : ℕ) (hw : 2 ≤ w) :
    density twinRoots w ≤ 2 / (Real.log ((w : ℝ) + 1)) ^ 2 := by
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  have hProdLe := prod_le_prod₀ (s := w.primesLE)
    (f := fun p => (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2)
    (g := fun p => if p = 2 then 2 else 1) (fun p hp =>
      mul_nonneg (by linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]) (sq_nonneg _))
    (fun p hp => twin_factor_le p (Nat.prime_of_mem_primesLE hp))
  have hTwoProd : (∏ p ∈ w.primesLE, (if p = 2 then (2 : ℝ) else 1)) = 2 := by
    classical
    rw [← insert_erase hTwo, prod_insert (notMem_erase _ _), ite_eq_left rfl]
    have hRest : (∏ p ∈ w.primesLE.erase 2, (if p = 2 then (2 : ℝ) else 1)) = 1 :=
      prod_eq_one fun p hp => ite_eq_right (mem_erase.mp hp).1
    simp [hRest]
  rw [prod_mul_distrib, Finset.prod_pow, hTwoProd] at hProdLe
  change density twinRoots w * primeProduct w.primesLE ^ 2 ≤ 2 at hProdLe
  have hLog : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hDen : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  apply (le_div_iff₀ (sq_pos_of_pos hLog)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 2) hDen).trans hProdLe

private theorem primes_eq (w : ℕ) : FareyBrun.primes w = w.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem clean_pair_card_le (N w : ℕ) (hw : 2 ≤ w) :
    (((Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))).card : ℝ) ≤
      4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 := by
  have hs : (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2)) ⊆
      sifted twinRoots w N (2 * N) := by
    intro n hn
    obtain ⟨hn, hN, hN₂⟩ := mem_filter.mp hn
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo.le, hHi⟩, ?_⟩
    intro p hp hBad
    rw [primes_eq] at hp
    simp only [twinRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with h | h
    · exact hN p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
    · have h' : ((n + 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
      exact hN₂ p hp ((ZMod.natCast_eq_zero_iff _ p).mp h')
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simpa only [show 2 * N - N + 1 = N + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    primes_eq, density] using
    (interval_upper twinRoots hw (lo := N) (hi := 2 * N) (by omega) twin_roots_admissible)

private theorem scale_log_le_twice_long_log {N : ℕ} (hL : 1 ≤ Real.log ((3 * N : ℕ) : ℝ)) :
    scaleLog N ≤ 2 * Real.log (((3 * N : ℕ) : ℝ) + 3) := by
  have hB : 0 < ((3 * N : ℕ) : ℝ) := by
    by_contra! hz
    have h := (Nat.cast_nonneg (α := ℝ) (3 * N)).antisymm hz
    rw [← h, Real.log_zero] at hL
    norm_num at hL
  have hLong := Real.log_le_log hB
    (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  have hShift := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity)
    (show ((3 * N : ℕ) : ℝ) + 1 ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  unfold scaleLog
  linarith

/-- The genuine Chen weight keeps only two rough linear forms. Its total mass
in the original block has one full logarithm in the denominator. -/
theorem genuine_block_mass {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * N) 131072 →
      ρ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ C * (N : ℝ) / scaleLog N := by
  let C : ℝ := 64 / ρ ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hLogN hPower w hw hCut hRough
  change 1 ≤ Real.log (N : ℝ) at hLogN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hD := scale_log_pos N
  have hBLog : 1 ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    hLogN.trans (Real.log_le_log hNPos (Nat.cast_le.mpr (by omega)))
  have hCutR : (w : ℝ) ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) / scaleLog N ^ 2 := by
    have hBase : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hBasePos := zero_lt_one.trans_le hBase
    have hError₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hCutR _).trans ?_
      rw [← Real.rpow_mul_natCast hBasePos.le]
      exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
    have hError₂ : ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hNPos.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa using h
    refine (hError₁.trans hError₂).trans ((le_div_iff₀ (sq_pos_of_pos hD)).mpr ?_)
    calc
      _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hPower (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hNPos]; norm_num
  have hShortLog : (ρ / 2) * scaleLog N ≤ Real.log ((w : ℝ) + 1) := by
    have hL : Real.log (w : ℝ) ≤ Real.log ((w : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) (by linarith)
    have hRough' := hRough.trans hL
    have h := mul_le_mul_of_nonneg_left (scale_log_le_twice_long_log hBLog) (half_pos hρ).le
    linarith only [hRough', h]
  have hDensity : density twinRoots w ≤ 2 / ((ρ / 2) * scaleLog N) ^ 2 := by
    refine (twin_density_le w hw).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by positivity))
      (pow_le_pow_left₀ (by positivity) hShortLog _)
  let A := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))
  have hDensityNonneg : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  have hCard : (A.card : ℝ) ≤ C * (N : ℝ) / scaleLog N ^ 2 := by
    have hSize : 4 * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) := by linarith
    calc
      _ ≤ 4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 :=
        clean_pair_card_le N w hw
      _ ≤ 8 * (N : ℝ) * (2 / ((ρ / 2) * scaleLog N) ^ 2) + (N : ℝ) / scaleLog N ^ 2 :=
        by linarith only [mul_le_mul hSize hDensity hDensityNonneg (by positivity), hErr]
      _ = _ := by
        dsimp [C]
        field_simp [hρ.ne', hD.ne']
        ring
  have hLogB : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hWeight : (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := by
    have hEq : (∑ n ∈ A, genuine (3 * N) w n) = ∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n := by
      apply sum_subset (filter_subset ..)
      intro n hn hn'
      by_contra hNonzero
      have hs := genuine_support hNonzero
      exact hn' (mem_filter.mpr ⟨hn, hs.2.2⟩)
    rw [← hEq]
    calc
      _ ≤ ∑ _n ∈ A, Real.log ((3 * N : ℕ) : ℝ) := sum_le_sum fun n _ => (genuine_bounds hLogB w n).2
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := hWeight
    _ ≤ scaleLog N * (C * (N : ℝ) / scaleLog N ^ 2) :=
      mul_le_mul (scale_log_ge_block_log N) hCard (by positivity) hD.le
    _ = _ := by field_simp [hD.ne']


end ChenRightWindowLogTwo

/-!
# A logarithmic Chen block with its genuine weight mass retained

The construction below adapts the Apache-2.0 Chen block proof in the
Goldbach project, snapshot de423746b17cfa099340988b7f9f45a04039cdf6,
and its logarithmic strengthening in ChenHitsLogarithmic.
-/

namespace ChenRightWindowLogTwo

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.SieveFourier
open ChenSquareSample.ChenSieve
open scoped Topology

private theorem triple_tendsto : Tendsto (fun N : ℕ => 3 * N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

def RoughLogBlockSaving : Prop :=
  ∃ κ c K G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ K ∧ 0 < G ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
    (∀ n, 0 ≤ ν n ∧ 0 ≤ m n) ∧ (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n ∧ n % 5 ≠ 0 ∧ n % 5 ≠ 3) ∧
    (∀ n, m n + u n - v n ≤ ν n) ∧
    (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n + m n = 0) ∧
    (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
    FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
    (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
    (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
    ∀ T : ℕ, 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 →
      c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * ((3 * N : ℕ) : ℝ) / (K * scaleLog N) ^ 4 +
        pairValue T v (fun n => ν n + m n) ≤ pairValue T m m

theorem rough_logarithmic_block : RoughLogBlockSaving := by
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
  let W := max (max W₀ K) 5
  have hW : W₀≤W := (le_max_left _ _).trans (le_max_left _ _)
  have hWK : K≤W := (le_max_right _ _).trans (le_max_left _ _)
  have hW₅ : 5 ≤ W := le_max_right _ _
  have hinc : U*(q:ℝ)^s≤C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw≤C := (le_add_of_nonneg_left (zero_le_one.trans hU)).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q:=q) (b:=b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k,hk,hk',hrows⟩ := fourier_rows (q:=q) (b:=b) (η:=η) (τ:=τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0<arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q≤1/128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q≤1/32 := by linarith only [hα']
  obtain ⟨v,hv,hv',hfour⟩ := block_fourier (q:=q) (b:=b) (η:=η) (τ:=τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenRightWindowLogTwo.Density.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := genuine_block_mass hα
  refine ⟨v,a^2/128,J,G₁,hv,hv',by positivity,hJ,hG₁,?_⟩
  intro e he
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,triple_tendsto.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    block_energy (η:=η) (τ:=τ) (b:=b) (q:=q) he hC hδ hδ',triple_tendsto.eventually hphys,model_pair_lower,
    triple_tendsto.eventually (square_density hε),eventually_ge_atTop (5:ℕ),hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hN mass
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
  refine ⟨ν,g,u,debit',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨?_,mul_nonneg hm' (rough_weight_bounds ..).1⟩
    by_cases hn : n∈Ioc N (2*N)
    · exact (genuine_bounds hL w n).1.trans_eq (show ν n=genuine B w n from ite_eq_left hn).symm
    · change 0≤onBlock N (genuine B w) n; rw [onBlock,ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n≠0 := by intro h; apply hn; by_cases h' : n∈Ioc N (2*N) <;> simp [ν,onBlock,h',h]
    obtain ⟨hLarge, hChen, hClean, hClean₂⟩ := genuine_support hg
    have h₅ : (5 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr
      ⟨hW₅.trans ((le_max_left _ _).trans sm.lower), by decide⟩
    refine ⟨hLarge, hChen, fun h => hClean 5 h₅ (Nat.dvd_of_mod_eq_zero h), ?_⟩
    intro h
    exact hClean₂ 5 h₅ (Nat.dvd_of_mod_eq_zero (by omega))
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
  · have hh := mass w hw sm.cutoff sm.small_log
    refine (le_of_eq ?_).trans hh
    exact sum_congr rfl (fun n hn => ite_eq_left hn)
  · intro T hl hu hT
    let V := density (forbidden T) w
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ V at hden
    have hD := scale_log_pos N
    have hJ' : 0 < J := zero_lt_one.trans_le hJ
    have hV : 0 ≤ V := (show 0 ≤ 1 / (J * scaleLog N) ^ 4 by positivity).trans hden
    have hmodel := hm₀ T w m sm.cutoff hl hu hT
    have hdebit := hb₀ T w b q (partners B T w) α δ hT hw sm.cutoffB (le_refl b) (Subset.rfl) hα hα₁ sm.small_log hδ
    have hsquare := hs₀ T z w hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin (N:=N) (B:=B) (T:=T) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D) C C₀ G a δ α m
      hBplus hBN hz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebit hsquare hbudget
    have hbase : a^2/128*L^2*(B:ℝ)/(J*scaleLog N)^4 ≤ a^2/128*L^2*(B:ℝ)*V := by
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hden (show 0 ≤ a^2/128*L^2*(B:ℝ) by positivity))
    exact (add_le_add hbase (le_refl _)).trans hmargin


end ChenRightWindowLogTwo

/-!
# Right-window counts at the two-logarithm scale

The Fourier convolution and finite reindexing below are adapted from the
Apache-2.0 verified ChenPrescribedProgressions proof and its local
right-window logarithmic application.
-/

namespace ChenRightWindowLogTwo

open Finset Filter MeasureTheory
open ChenSquareSample ChenSquareSample.ChenMinor ChenRightWindowLogTwo.Targets
open scoped Classical Topology

private theorem primeSum_eq_sum (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    primeSum S w x = ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
  rfl

private theorem primeSum_continuous (S : Finset ℕ) (w : ℕ → ℝ) : Continuous (primeSum S w) := by
  rw [show primeSum S w = _ from funext (primeSum_eq_sum S w)]
  apply continuous_finsetSum
  intro a _
  unfold GoldbachTripleMomentCharacter.E
  fun_prop

private theorem primeSum_mul_eq_conv (N : ℕ) (u g : ℕ → ℝ)
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0) (x : ℝ) :
    primeSum (Ioc N (2 * N)) u x * primeSum (Ioc N (2 * N)) g x =
      primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x := by
  let I := Ioc N (2 * N)
  let F : ℕ × ℕ → ℂ := fun p => ((u p.1 * g p.2 : ℝ) : ℂ) *
    GoldbachTripleMomentCharacter.E (((-((p.1 + p.2 : ℕ) : ℤ) : ℤ) : ℝ) * x)
  have hmaps : ∀ p ∈ I ×ˢ I, p.1 + p.2 ∈ range (4 * N + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have ha := (mem_Ioc.mp h1).2
    have hb := (mem_Ioc.mp h2).2
    exact mem_range.mpr (by omega)
  have hlhs : primeSum I u x * primeSum I g x = ∑ p ∈ I ×ˢ I, F p := by
    simp only [primeSum_eq_sum, sum_mul_sum, Finset.sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [Complex.ofReal_mul]
    have hph : GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
        GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x) =
        GoldbachTripleMomentCharacter.E (((-((a + b : ℕ) : ℤ) : ℤ) : ℝ) * x) := by
      rw [← GoldbachTripleMomentCharacter.phase_add]
      congr 1
      push_cast
      ring
    calc
      (u a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
          ((g b : ℂ) * GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) =
          ((u a : ℂ) * (g b : ℂ)) *
          (GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
            GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) := by ring
      _ = _ := by rw [hph]
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, primeSum_eq_sum]
  apply sum_congr rfl
  intro T _
  have hfib : (∑ p ∈ (I ×ˢ I).filter (fun p => p.1 + p.2 = T), F p) =
      ∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, heq⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), h1, ?_⟩
      simpa only [show T - p.1 = p.2 by omega] using h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_filter.mp hp₁).2
      have h2 := (mem_filter.mp hp₂).2
      exact Prod.ext heq (by omega)
    · intro a ha
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp ha
      have haT := mem_range.mp hr
      exact ⟨(a, T - a), mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, by omega⟩, rfl⟩
    · intro p hp
      have heq := (mem_filter.mp hp).2
      dsimp only [F]
      rw [heq, show T - p.1 = p.2 by omega]
  rw [hfib]
  have hsub : (∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x)) =
      ∑ a ∈ range (T + 1),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    apply sum_subset (filter_subset ..)
    intro a ha hnot
    have hzero : u a * g (T - a) = 0 := by
      by_cases h1 : a ∈ I
      · have h2 : T - a ∉ I := fun h2 => hnot (mem_filter.mpr ⟨ha, h1, h2⟩)
        rw [hg (T - a) h2, mul_zero]
      · rw [hu a h1, zero_mul]
    simp [hzero]
  rw [hsub, ← sum_mul, ← Complex.ofReal_sum]
  rfl

/-- Parseval's energy bound for the convolution of two weights on the same block. -/
theorem block_convolution_energy (N : ℕ) (u g : ℕ → ℝ) {M : ℝ}
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0)
    (hF : FourierBound (Ioc N (2 * N)) u M) :
    (∑ T ∈ range (4 * N + 1), (pairValue T u g) ^ 2) ≤ M ^ 2 * (∑ n ∈ Ioc N (2 * N), (g n) ^ 2) := by
  let I := Ioc N (2 * N)
  rw [← prime_sum_energy (range (4 * N + 1)) (fun T => pairValue T u g),
    ← prime_sum_energy I g, ← intervalIntegral.integral_const_mul]
  have heq : (fun x => ‖primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x‖ ^ 2) =
      fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2 := by
    funext x
    rw [← primeSum_mul_eq_conv N u g hu hg x, norm_mul, mul_pow]
  rw [heq]
  have hc1 : Continuous (fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    ((primeSum_continuous I u).norm.pow 2).mul ((primeSum_continuous I g).norm.pow 2)
  have hc2 : Continuous (fun x => M ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    continuous_const.mul ((primeSum_continuous I g).norm.pow 2)
  refine intervalIntegral.integral_mono zero_le_one (hc1.intervalIntegrable ..) (hc2.intervalIntegrable ..) ?_
  intro x
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF x) 2) (sq_nonneg _)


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


private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega


private theorem prime_pair_mod_six {p q T : ℕ} (hSum : p + q = T) (hMod : T % 6 = 4)
    (hp : p.Prime) (hq : q.Prime) (hpLarge : 3 < p) (hqLarge : 3 < q) :
    p % 6 = 5 ∧ q % 6 = 5 := by
  have hp2 := prime_mod_ne_zero hp (d := 2) (by decide) (by omega)
  have hq2 := prime_mod_ne_zero hq (d := 2) (by decide) (by omega)
  have hp3 := prime_mod_ne_zero hp (d := 3) (by decide) hpLarge
  have hq3 := prime_mod_ne_zero hq (d := 3) (by decide) hqLarge
  have hResidueThree : p % 3 = 2 ∧ q % 3 = 2 := by constructor <;> omega
  exact ⟨by omega, by omega⟩


noncomputable def RightWindowSixteenFiveHits (N : ℕ) : Finset ℕ :=
  (RightWindowFiveHits N).filter (fun n => n % 30 = 16)

private noncomputable def rightChensResidue (N r : ℕ) : Finset ℕ :=
  (RightChens N).filter (fun p => p % 5 = r)

private theorem right_chens_le_hits_add (N : ℕ) :
    (rightChensResidue N 1).card ≤ (RightWindowSixteenFiveHits N).card + 5 := by
  let P := rightChensResidue N 1
  let A := P.filter (fun p => p + 5 ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + 5 ≤ 2 * N)
  have hA : A.card ≤ (RightWindowSixteenFiveHits N).card := by
    apply card_le_card_of_injOn (fun p => p + 5)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpOld, hp₅⟩ := mem_filter.mp hpR
      obtain ⟨hpI, hpChen, hpMod⟩ := mem_filter.mp hpOld
      have hpLo := (mem_Icc.mp hpI).1
      change p + 5 ∈ RightWindowSixteenFiveHits N
      apply mem_filter.mpr
      refine ⟨?_, by omega⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, (success_at_five hpChen hpMod).1, by omega, ?_⟩
      rwa [show p + 5 - 5 = p by omega]
    · intro p _ q _ h
      change p + 5 = q + 5 at h
      omega
  have hB : B.card ≤ 5 := by
    have hSubset : B ⊆ Icc (2 * N - 4) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpR).1).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowSixteenFiveHits N).card + 5
  omega

private def bandResidue (r : ℕ) : ℕ := if r = 1 then 22 else 4

private def linearBand (N r : ℕ) : Finset ℕ :=
  (range (N / 120)).image (fun j => 30 * (N / 10 + 1 + j) + bandResidue r)

private theorem linear_band_size {N : ℕ} (hN : 240 ≤ N) (r : ℕ) :
    (N : ℝ) / 240 ≤ ((linearBand N r).card : ℝ) := by
  have hCard : (linearBand N r).card = N / 120 := by
    rw [linearBand, card_image_of_injective _ (fun i j h => by omega), card_range]
  have hCast : (N : ℝ) ≤ 240 * ((linearBand N r).card : ℝ) := by
    exact_mod_cast (show N ≤ 240 * (linearBand N r).card by rw [hCard]; omega)
  linarith

private theorem band_residue_mod_six (r : ℕ) : bandResidue r % 6 = 4 := by
  unfold bandResidue
  split <;> decide

private theorem linear_band_geometry {N T r : ℕ} (hN : 240 ≤ N) (hT : T ∈ linearBand N r) :
    3 * N < T ∧ 4 * T ≤ 7 * (2 * N) ∧ T % 30 = bandResidue r ∧ T ∈ range (4 * N + 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hj' := mem_range.mp hj
  have hResidue : bandResidue r ≤ 22 := by unfold bandResidue; split <;> decide
  refine ⟨by omega, by omega, by omega, mem_range.mpr (by omega)⟩

private theorem eventually_linear_error_cap (κ e : ℝ) (hGap : 0 < 2 * κ - 4 * e) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, 240 ≤ N ∧ ∀ u w : ℕ → ℝ,
      (∀ a, a ∉ Ioc N (2 * N) → u a = 0 ∧ w a = 0) →
      (∀ a ∈ Ioc N (2 * N), |w a| ≤ (N : ℝ) ^ e) →
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      (∑ T ∈ linearBand N r, |pairValue T u w|) ≤ ((linearBand N r).card : ℝ) * (N : ℝ) ^ (1 - e) / 2 := by
  have hGrow := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (240 : ℕ), hGrow.eventually_ge_atTop 960] with N hN hLarge
  refine ⟨hN, ?_⟩
  intro u w hOut hIn hFourier
  let S := linearBand N r
  let E (T : ℕ) := pairValue T u w
  let x : ℝ := N
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hSquare : (∑ T ∈ S, E T ^ 2) ≤ x ^ (3 - 2 * κ + 2 * e) := by
    have hSub : S ⊆ range (4 * N + 1) := fun T hT => (linear_band_geometry hN hT).2.2.2
    calc
      _ ≤ ∑ T ∈ range (4 * N + 1), E T ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hSub (fun T _ _ => sq_nonneg _)
      _ ≤ (x ^ (1 - κ)) ^ 2 * (∑ a ∈ Ioc N (2 * N), w a ^ 2) :=
        block_convolution_energy N u w (fun a ha => (hOut a ha).1) (fun a ha => (hOut a ha).2) hFourier
      _ ≤ (x ^ (1 - κ)) ^ 2 * x ^ (1 + 2 * e) :=
        mul_le_mul_of_nonneg_left (block_square_energy N e (by omega) w hIn) (sq_nonneg _)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
  have hPad : x ^ (3 - 2 * κ + 2 * e) ≤ (S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4 := by
    have hLarge' : (960 : ℝ) ≤ x ^ (2 * κ - 4 * e) := hLarge
    have hScaled : x ^ (3 - 2 * κ + 2 * e) ≤ x ^ (3 - 2 * e) / 960 := by
      apply (le_div_iff₀ (show (0 : ℝ) < 960 by norm_num)).mpr
      calc
        _ ≤ x ^ (3 - 2 * κ + 2 * e) * x ^ (2 * κ - 4 * e) :=
          mul_le_mul_of_nonneg_left hLarge' (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    calc
      _ ≤ x ^ (3 - 2 * e) / 960 := hScaled
      _ = (x / 240) * (x ^ (1 - e)) ^ 2 / 4 := by
        rw [← Real.rpow_mul_natCast hx.le]
        have h: x ^ (3 - 2 * e) = x * x ^ ((1 - e) * ((2 : ℕ) : ℝ)) := by
          nth_rewrite 2 [← Real.rpow_one x]
          rw [← Real.rpow_add hx]
          congr 1
          push_cast
          ring
        rw [h]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linear_band_size hN r) (sq_nonneg _)) (by norm_num)
  have hCS : (∑ T ∈ S, |E T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
      (r := fun T => |E T|) (f := fun _ => 1) (g := fun T => E T ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun T _ => by simp [sq_abs])
  change (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * x ^ (1 - e) / 2
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  calc
    _ ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (hSquare.trans hPad) (by positivity)
    _ = _ := by ring

private theorem sum_convolution_le_right_mass (N : ℕ) (S : Finset ℕ) {r : ℕ} (hr : r = 1 ∨ r = 2) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T ∧ T % 30 = bandResidue r) (ν : ℕ → ℝ)
    (hν₀ : ∀ n, 0 ≤ ν n) (hνOut : ∀ n, n ∉ Ioc N (2 * N) → ν n = 0)
    (hChen : ∀ n, ν n ≠ 0 → 3 < n ∧ LeftEndpoint n ∧ n % 5 ≠ 0 ∧ n % 5 ≠ 3)
    (hWeight : ∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * ((rightChensResidue N r).card : ℝ) := by
  let I := Ioc N (2 * N)
  let R := rightChensResidue N r
  let onlyRight : ℕ → ℝ := fun n => if n ∈ R then ν n else 0
  have hOnlyRight₀ (a : ℕ) : 0 ≤ onlyRight a := by
    dsimp [onlyRight]
    split_ifs <;> first | exact hν₀ a | exact le_rfl
  have hPair (a b : ℕ) (ha : a ∈ I) (hb : b ∈ I) :
      (if a + b ∈ S then ν a * ν b else 0) ≤ onlyRight a * ν b + ν a * onlyRight b := by
    by_cases hS : a + b ∈ S
    · rw [ite_eq_left hS]
      by_cases hA : ν a = 0
      · simp [onlyRight, hA]
      by_cases hB : ν b = 0
      · simp [onlyRight, hB]
      obtain ⟨haLarge, haChen, ha₀, ha₃⟩ := hChen a hA
      obtain ⟨hbLarge, hbChen, hb₀, hb₃⟩ := hChen b hB
      obtain ⟨hSum, hThirty⟩ := hT (a + b) hS
      have hBand := band_residue_mod_six r
      have hSix : (a + b) % 6 = 4 := by omega
      have hBoth : a % 5 = r ∧ b % 5 = r := by
        rcases hr with rfl | rfl <;> simp [bandResidue] at hThirty <;> omega
      obtain ⟨haMod, hbMod⟩ := prime_pair_mod_six rfl hSix haChen.1 hbChen.1 haLarge hbLarge
      by_cases haRight : N + N / 2 < a
      · have hRa : a ∈ R := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp ha).2⟩, haChen, haMod⟩, hBoth.1⟩
        have heq : onlyRight a = ν a := ite_eq_left hRa
        rw [heq]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ a) (hOnlyRight₀ b))
      · have hRb : b ∈ R := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hb).2⟩, hbChen, hbMod⟩, hBoth.2⟩
        have heq : onlyRight b = ν b := ite_eq_left hRb
        rw [heq]
        exact le_add_of_nonneg_left (mul_nonneg (hOnlyRight₀ a) (hν₀ b))
    · rw [ite_eq_right hS]
      exact add_nonneg (mul_nonneg (hOnlyRight₀ a) (hν₀ b)) (mul_nonneg (hν₀ a) (hOnlyRight₀ b))
  have hReindex : (∑ T ∈ S, pairValue T ν ν) =
      ∑ a ∈ I, ∑ b ∈ I, if a + b ∈ S then ν a * ν b else 0 := by
    simp_rw [← convolution_as_pairs _ I ν ν hνOut hνOut]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  have hRMass : (∑ a ∈ I, onlyRight a) ≤ scaleLog N * (R.card : ℝ) := by
    unfold onlyRight
    rw [← sum_filter]
    have hSubset : I.filter (· ∈ R) ⊆ R := fun a ha => (mem_filter.mp ha).2
    calc
      _ ≤ ∑ _a ∈ I.filter (· ∈ R), scaleLog N :=
        sum_le_sum fun a _ => (hWeight a).trans (scale_log_ge_block_log N)
      _ = ((I.filter (· ∈ R)).card : ℝ) * scaleLog N := by simp
      _ ≤ _ := by
        rw [mul_comm (scaleLog N)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSubset)) (scale_log_pos N).le
  calc
    _ = ∑ a ∈ I, ∑ b ∈ I, if a + b ∈ S then ν a * ν b else 0 := hReindex
    _ ≤ ∑ a ∈ I, ∑ b ∈ I, (onlyRight a * ν b + ν a * onlyRight b) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hPair a b ha hb
    _ = 2 * ((∑ a ∈ I, onlyRight a) * ∑ b ∈ I, ν b) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    _ ≤ 2 * ((scaleLog N * (R.card : ℝ)) * (G * (N : ℝ) / scaleLog N)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hRMass hMass (sum_nonneg fun n _ => hν₀ n)
        (mul_nonneg (scale_log_pos N).le (Nat.cast_nonneg _))
    _ = _ := by field_simp [(scale_log_pos N).ne']; ring

private theorem scale_log_le_three_block_log {N : ℕ} (hL : 1 ≤ Real.log ((3 * N : ℕ) : ℝ)) :
    scaleLog N ≤ 3 * Real.log ((3 * N : ℕ) : ℝ) := by
  have hB : 0 < ((3 * N : ℕ) : ℝ) := by
    by_contra! hz
    have h := (Nat.cast_nonneg (α := ℝ) (3 * N)).antisymm hz
    rw [← h, Real.log_zero] at hL
    norm_num at hL
  have hOne : (1 : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => hB.ne' (by simp [h])))
  have hLog := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity)
    (show ((3 * N : ℕ) : ℝ) + 1 ≤ 2 * ((3 * N : ℕ) : ℝ) by linarith)
  rw [Real.log_mul (by norm_num) hB.ne'] at hLog
  unfold scaleLog
  linarith only [hL, hLog, Real.log_two_lt_d9]

private theorem eventually_scale_ratio_ge (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, B ≤ c * (N : ℝ) / scaleLog N ^ k := by
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hGrowth := (tendsto_rpow_atTop hHalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hGrowth.eventually_ge_atTop (B / c),
    eventually_scale_log_pow_le k hHalf zero_lt_one, eventually_ge_atTop (1 : ℕ)] with N hBig hDen hN
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hBig' : B / c ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hBig
  have hDen' : scaleLog N ^ k ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by simpa using hDen
  apply (le_div_iff₀ (pow_pos (scale_log_pos N) _)).mpr
  calc
    _ ≤ B * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hDen' hB
    _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * c) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hBig') (by positivity)
    _ = c * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

private theorem right_window_chen_residue_log_two_of_blocks (hBlocks : RoughLogBlockSaving)
    {r : ℕ} (hr : r = 1 ∨ r = 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c' * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightChensResidue N r).card : ℝ) := by
  obtain ⟨κ, c, K, G, hκ, _, hc, hK, hG, hBlock⟩ := hBlocks
  let e : ℝ := κ / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 4 * e := by dsimp [e]; linarith
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  let a : ℝ := c / (3 * K ^ 4)
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := a / (960 * G)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_linear_error_cap κ e hGap r, hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 he ha] with N hBlockN hLin hLogN hSmall
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hBlockN
  obtain ⟨hN, hLin⟩ := hLin
  let S := linearBand N r
  let w : ℕ → ℝ := fun n => ν n + m n
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := a * (N : ℝ) / D ^ 2
  have hD : 0 < D := scale_log_pos N
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L := (show 1 ≤ Real.log (N : ℝ) from hLogN).trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hH : 0 < H := by dsimp [H]; positivity
  have hLinSmall := hLin u w hOut (fun a ha' => (hPoint a ha').2) hFourier
  have hHGe : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (a * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = a * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hFloor : H ≤ c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
        dsimp only [H, a]
        push_cast
        field_simp [hKPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hRow (T : ℕ) (hTMem : T ∈ S) : H + pairValue T u w ≤ pairValue T ν ν := by
    obtain ⟨hT, hu, hThirty, _⟩ := linear_band_geometry hN hTMem
    have hBand := band_residue_mod_six r
    have hModel := hMain T (by omega) hu (by omega)
    change c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 + pairValue T v w ≤ pairValue T m m at hModel
    have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1) (fun a => (hPositive a).2) hMinor
    change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
    linarith only [hModel, hSieve, hFloor]
  have hEMinus : -((S.card : ℝ) * H / 2) ≤ ∑ T ∈ S, pairValue T u w := by
    have hLargeE : (∑ T ∈ S, |pairValue T u w|) ≤ (S.card : ℝ) * H / 2 :=
      hLinSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHGe (by positivity)) (by norm_num))
    calc
      _ ≤ -(∑ T ∈ S, |pairValue T u w|) := neg_le_neg hLargeE
      _ = ∑ T ∈ S, -|pairValue T u w| := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun T _ => neg_abs_le _
  have hSumOrder : (S.card : ℝ) * H + (∑ T ∈ S, pairValue T u w) ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ∑ T ∈ S, (H + pairValue T u w) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / 480 ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ((N : ℝ) / 240) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linear_band_size hN r) hH.le) (by norm_num)
      _ ≤ _ := by linarith only [hSumOrder, hEMinus]
  have hUpper := sum_convolution_le_right_mass N S hr (fun T hT =>
    ⟨(linear_band_geometry hN hT).1, (linear_band_geometry hN hT).2.2.1⟩)
    ν (fun n => (hPositive n).1)
    (fun n hn => by linarith only [(hOut n hn).2, (hPositive n).1, (hPositive n).2]) hChen hWeight hMass
  apply le_of_mul_le_mul_right _ (show 0 < 2 * G * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / 480 := by
      dsimp only [b, H, D]
      field_simp [hG.ne', hD.ne']
      ring
    _ ≤ 2 * G * (N : ℝ) * ((rightChensResidue N r).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

theorem right_window_sixteen_five_hits_log_two_of_blocks (hBlocks : RoughLogBlockSaving) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c' * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowSixteenFiveHits N).card : ℝ) := by
  obtain ⟨b, hb, N₀, hCount⟩ := right_window_chen_residue_log_two_of_blocks hBlocks (r := 1) (Or.inl rfl)
  refine ⟨b / 2, half_pos hb, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_scale_ratio_ge 2 hb 10 (by norm_num)] with N hN hMargin
  have hBoundary : ((rightChensResidue N 1).card : ℝ) ≤ ((RightWindowSixteenFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  rw [show (b / 2) * (N : ℝ) / scaleLog N ^ 2 = (b * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hCount N hN, hBoundary, hMargin]

/-- In every sufficiently large original right-hand window, the true fixed-five
representations in the sixteen modulo thirty class occur at the two-logarithm scale. -/
theorem right_window_sixteen_five_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowSixteenFiveHits N).card : ℝ) :=
  right_window_sixteen_five_hits_log_two_of_blocks rough_logarithmic_block

theorem right_window_five_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_sixteen_five_hits_log_two
  exact ⟨c, hc, N₀, fun N hN => (h N hN).trans (Nat.cast_le.mpr (card_le_card (filter_subset ..)))⟩

theorem right_window_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowHits N).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_five_hits_log_two
  exact ⟨c, hc, N₀, fun N hN => (h N hN).trans
    (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

/-- Targets in the actual right-hand window represented using the single right endpoint `q`. -/
noncomputable def RightWindowShiftHits (N s q : ℕ) : Finset ℕ :=
  (RightWindowHits N).filter (fun n => n % 30 = s ∧ q ≤ n ∧ LeftEndpoint (n - q))

private theorem right_chens_le_shift_hits_add (N r s q : ℕ)
    (hq : RightEndpoint q) (hqSix : q % 6 = 5)
    (hResidue : ∀ p : ℕ, p % 6 = 5 → p % 5 = r → (p + q) % 30 = s) :
    (rightChensResidue N r).card ≤ (RightWindowShiftHits N s q).card + q := by
  let P := rightChensResidue N r
  let A := P.filter (fun p => p + q ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + q ≤ 2 * N)
  have hA : A.card ≤ (RightWindowShiftHits N s q).card := by
    apply card_le_card_of_injOn (fun p => p + q)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpOld, hpFive⟩ := mem_filter.mp hpR
      obtain ⟨hpI, hpChen, hpSix⟩ := mem_filter.mp hpOld
      have hpLo := (mem_Icc.mp hpI).1
      have hSub : p + q - q = p := by omega
      change p + q ∈ RightWindowShiftHits N s q
      refine mem_filter.mpr ⟨?_, hResidue p hpSix hpFive, by omega, by rwa [hSub]⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, by omega, ?_⟩
      exact ⟨p, mem_range.mpr (by omega), hpChen, by rwa [show p + q - p = q by omega]⟩
    · intro p _ p' _ h
      change p + q = p' + q at h
      omega
  have hB : B.card ≤ q := by
    have hSubset : B ⊆ Icc (2 * N + 1 - q) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpR).1).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowShiftHits N s q).card + q
  omega

private theorem prime_has_at_most_two_factors {n : ℕ} (hn : n.Prime) : P2 n := by
  change n.primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime hn]
  simp

private theorem twenty_five_has_at_most_two_factors : P2 25 := by
  have h : (25 : ℕ).primeFactorsList.length =
      ((5 : ℕ).primeFactorsList ++ (5 : ℕ).primeFactorsList).length :=
    (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)).length_eq
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at h
  exact h.le

private theorem fixed_right_endpoint {q : ℕ} (h : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23) : RightEndpoint q := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 7) (by decide)⟩,
      by decide, prime_has_at_most_two_factors (n := 13) (by decide)⟩
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 13) (by decide)⟩,
      by decide, prime_has_at_most_two_factors (n := 19) (by decide)⟩
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 19) (by decide)⟩,
      by decide, twenty_five_has_at_most_two_factors⟩
  · exact ⟨⟨by decide, twenty_five_has_at_most_two_factors⟩,
      by decide, prime_has_at_most_two_factors (n := 31) (by decide)⟩

private theorem branch_assignment {s : ℕ} (hs : s < 30) (h6 : s % 6 = 4) :
    ∃ r q : ℕ, (r = 1 ∨ r = 2) ∧ q ∈ ({5, 11, 17, 23} : Finset ℕ) ∧ q ≤ 23 ∧
      RightEndpoint q ∧ q % 6 = 5 ∧ ∀ p : ℕ, p % 6 = 5 → p % 5 = r → (p + q) % 30 = s := by
  have hCases : s = 4 ∨ s = 10 ∨ s = 16 ∨ s = 22 ∨ s = 28 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 23, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨2, 23, Or.inr rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 5, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 11, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 17, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩

/-- Each of the five admissible modulo-thirty classes has the same two-logarithm lower bound,
    with an explicitly chosen single true right endpoint in each class. -/
theorem right_window_all_mod_thirty_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ s < 30, s % 6 = 4 →
      ∃ q ∈ ({5, 11, 17, 23} : Finset ℕ), RightEndpoint q ∧ ∀ N ≥ N₀,
        c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowShiftHits N s q).card : ℝ) := by
  obtain ⟨b₁, hb₁, N₁, hCount₁⟩ :=
    right_window_chen_residue_log_two_of_blocks rough_logarithmic_block (r := 1) (Or.inl rfl)
  obtain ⟨b₂, hb₂, N₂, hCount₂⟩ :=
    right_window_chen_residue_log_two_of_blocks rough_logarithmic_block (r := 2) (Or.inr rfl)
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  obtain ⟨N₃, hMargin⟩ := eventually_atTop.mp (eventually_scale_ratio_ge 2 hb 46 (by norm_num))
  refine ⟨b / 2, half_pos hb, max (max N₁ N₂) N₃, ?_⟩
  intro s hs h6
  obtain ⟨r, q, hr, hqMem, hqBound, hq, hqSix, hRes⟩ := branch_assignment hs h6
  refine ⟨q, hqMem, hq, ?_⟩
  intro N hN
  have hN₁ := ((le_max_left N₁ N₂).trans (le_max_left (max N₁ N₂) N₃)).trans hN
  have hN₂ := ((le_max_right N₁ N₂).trans (le_max_left (max N₁ N₂) N₃)).trans hN
  have hN₃ := (le_max_right (max N₁ N₂) N₃).trans hN
  have hLeft : b * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightChensResidue N r).card : ℝ) := by
    rcases hr with rfl | rfl
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (sq_nonneg _)).trans (hCount₁ N hN₁)
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        (sq_nonneg _)).trans (hCount₂ N hN₂)
  have hBoundary : ((rightChensResidue N r).card : ℝ) ≤
      ((RightWindowShiftHits N s q).card : ℝ) + 23 := by
    exact_mod_cast (right_chens_le_shift_hits_add N r s q hq hqSix hRes).trans (Nat.add_le_add_left hqBound _)
  rw [show (b / 2) * (N : ℝ) / scaleLog N ^ 2 = (b * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hLeft, hBoundary, hMargin N hN₃]

theorem right_window_all_mod_thirty_counts_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s < 30, s % 6 = 4 →
      c * (N : ℝ) / scaleLog N ^ 2 ≤ (((RightWindowHits N).filter (fun n => n % 30 = s)).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_all_mod_thirty_hits_log_two
  refine ⟨c, hc, N₀, fun N hN s hs h6 => ?_⟩
  obtain ⟨q, _, _, hQ⟩ := h s hs h6
  exact (hQ N hN).trans (Nat.cast_le.mpr (card_le_card (fun n hn => by
    obtain ⟨hIn, hR, _, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hIn, hR⟩)))

/-- One fixed right summand per residue, in the original window and with the shared
left summand exhibited in both equations. -/
theorem each_residue_fixed_right :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ r < 30, r % 6 = 4 →
      ∃ q ∈ ({5, 11, 17, 23} : Finset ℕ), IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        c * (X : ℝ) / (1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 2 ≤
        (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 30 = r ∧
          ∃ p : ℕ, IsChen p ∧ n = p + q ∧ n + 6 = p + (q + 6))).card : ℝ) := by
  obtain ⟨c, hc, X₀, hclasses⟩ := right_window_all_mod_thirty_hits_log_two
  refine ⟨c, hc, X₀, ?_⟩
  intro r hr h6
  obtain ⟨q, hset, hq, hall⟩ := hclasses r hr h6
  refine ⟨q, hset, hq.1, hq.2, fun X hX => (hall X hX).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro n hn
  obtain ⟨hHit, hmod, hle, hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨(mem_filter.mp hHit).1, hmod, n - q, hp, by omega, by omega⟩

/-- A literal statement for the original right window, with the shared summand exhibited. -/
theorem residue_sixteen_fixed_five :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / (1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 2 ≤
        (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 30 = 16 ∧
          ∃ p : ℕ, n = p + 5 ∧ n + 6 = p + 11 ∧ IsChen p ∧ IsChen 5 ∧ IsChen 11)).card : ℝ) := by
  obtain ⟨c, hc, X₀, hFixed⟩ := right_window_sixteen_five_hits_log_two
  refine ⟨c, hc, X₀, fun X hX => (hFixed X hX).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro n hn
  obtain ⟨hnFive, hMod⟩ := mem_filter.mp hn
  obtain ⟨hWindow, _, hFive, hp⟩ := mem_filter.mp hnFive
  refine mem_filter.mpr ⟨hWindow, hMod, n - 5, by omega, by omega, hp, ?_, ?_⟩
  · refine ⟨by decide, ?_⟩
    change (7 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]
    decide
  · refine ⟨by decide, ?_⟩
    change (13 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 13)]
    decide

end ChenRightWindowLogTwo

/-!
# Uniform counts in target progressions

The masked Chen sieve construction below follows the Goldbach project's
Apache-2.0 ChenPrescribedProgressions module. The extension keeps its modulus
loss explicit and chooses one certified Chen pair uniformly for a target class.
-/

namespace ChenRightWindowLogTwo.Progressions

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open ChenRightWindowLogTwo
open scoped BigOperators Classical Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.physical_presieve_mod
  ChenPrescribedProgressions.model_pair_lower_mod ChenPrescribedProgressions.square_density_mod
  ChenPrescribedProgressions.small_cut_mod_bound ChenPrescribedProgressions.coprime_of_prod
  ChenPrescribedProgressions.density_nonneg ChenPrescribedProgressions.debit_pair_mod
  ChenPrescribedProgressions.ind_nonneg ChenPrescribedProgressions.errorWeight_nonneg
  ChenPrescribedProgressions.tendsto_triple_nat
  ChenPrescribedProgressions.affine_admissible ChenPrescribedProgressions.admissible
  ChenPrescribedProgressions.pair_margin_mod ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.lower_sieve_pair_asym ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.fourier_mask from Conjectures.Goldbach.ChenPrescribedProgressions
open ChenPrescribedProgressions


set_option maxHeartbeats 800000 in
private theorem masked_logarithmic_block :
    ∃ κ c J G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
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
            5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
            T % 6 = 4 → T % d = (a + b) % d →
            c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
                (J * scaleLog N) ^ 4 +
              pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
              pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤
              pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m) := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨C₀, D, hC₀, hphys⟩ := ChenPrescribedProgressions.physical_presieve_mod 2
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let b := D + 3
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ (show 0 < 2 * C₀ by positivity) hA hj b s D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s
  let G := 5 * C ^ 3
  let a₀ := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a₀ := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left ..
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (q : ℝ) ^ s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k, hk, hk', hrows⟩ := fourier_rows (q := q) (b := b) (η := η) (τ := τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by
    unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier (q := q) (b := b) (η := η) (τ := τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenRightWindowLogTwo.Density.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := genuine_block_mass hα
  refine ⟨v, a₀ ^ 2 / 128, J, G₁, hv, hv', by positivity, hJ, hG₁, ?_⟩
  intro e he
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, ChenPrescribedProgressions.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    ChenPrescribedProgressions.tendsto_triple_nat.eventually hphys, ChenPrescribedProgressions.model_pair_lower_mod,
    ChenPrescribedProgressions.tendsto_triple_nat.eventually (ChenPrescribedProgressions.square_density_mod hε),
    ChenPrescribedProgressions.small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ), hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hcutm hN mass
  let B := 3 * N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1 < B := by dsimp only [B]; omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have hBplus : 2 * N + 2 ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a₀ * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let gm := fun n => m * roughWeight (2 * N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n - blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (rough_weight_bounds ..).1, ?_⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuine_bounds hL w n).1.trans_eq (show ν n = genuine B w n from ite_eq_left hn).symm
      · change 0 ≤ onBlock N (genuine B w) n; rw [onBlock, ite_eq_right hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · rw [show debit' n = debit B z w b q C δ n from ite_eq_left hn]
        unfold debit squares
        exact add_nonneg (mul_nonneg (by positivity) (ChenPrescribedProgressions.errorWeight_nonneg hδ ..)) (mul_nonneg hL (ChenPrescribedProgressions.ind_nonneg _))
      · change 0 ≤ onBlock N (debit B z w b q C δ) n; rw [onBlock, ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n ≠ 0 := by
      intro h; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, h', h]
    exact ⟨(genuine_support hg).1, (genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n = 0 := ite_eq_right hn
    have hgm : roughWeight (2 * N) w n = 0 := (rough_on_block N w n).trans (ite_eq_right hn)
    exact ⟨ite_eq_right hn, hν, by dsimp only [gm]; rw [hgm, mul_zero]⟩
  · intro n hn
    change |onBlock N _ n| ≤ _ ∧ _
    rw [onBlock, ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ L
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · refine (le_of_eq ?_).trans (mass w hw sm.cutoff sm.small_log)
    exact sum_congr rfl (fun n hn => ite_eq_left hn)
  · intro d a b' T hd hdN ha' hb' hcop hlow hhigh hT hTd
    obtain ⟨hca, hca2, hcb, hcb2⟩ := ChenPrescribedProgressions.coprime_of_prod hcop
    have hdB32 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) :=
      hdN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by norm_num))
    have hdB4 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      hdB32.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
    have hdz : d ≤ z := Nat.cast_le.mp ((hdB32.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16))).trans sb.z_min)
    obtain ⟨hcut2N, hcutB⟩ := hcutm d hd hdN
    let Vd := density (affineForbidden (forbidden T) a d) w
    have hV : 0 ≤ Vd := ChenPrescribedProgressions.density_nonneg _ _ (fun p hp => (ChenPrescribedProgressions.affine_admissible (forbidden T) a d (ChenPrescribedProgressions.admissible hT) p hp).2)
    have hmodel := hm₀ d a b' T w m hd hdN ha' hb' hcop hcut2N hlow hhigh hT hTd
    have hdebita := hb₀ d a T w b q ((partners B T w).filter (fun n => Nat.mod n d = a)) α δ
      hd hdB4 hca hca2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hdebitb := hb₀ d b' T w b q ((partners B T w).filter (fun n => Nat.mod n d = b')) α δ
      hd hdB4 hcb hcb2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hsquare := hs₀ d a T z w hd hdB32 hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := ChenPrescribedProgressions.pair_margin_mod (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      (d := d) (a := a) (b' := b') C C₀ G a₀ δ α m
      hBplus hBN hz hd hdz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebita hdebitb hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ density (forbidden T) w at hden
    have hden' : 1 / (J * scaleLog N) ^ 4 ≤ Vd :=
      hden.trans (ChenPrescribedProgressions.density_le_affine (forbidden T) a d w (fun p hp => (ChenPrescribedProgressions.admissible hT p hp).2))
    have hgain : a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4 ≤
        a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hden'
          (show 0 ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) by positivity)
    linarith only [hgain, hmargin]


private def upperBand (N d a : ℕ) : Finset ℕ :=
  (range (N / (4 * d))).image fun j => d * (3 * N / d + 1 + j) + (a + a) % d

private theorem upperBand_card {N d a : ℕ} (hd : 0 < d) :
    (upperBand N d a).card = N / (4 * d) := by
  unfold upperBand
  rw [card_image_of_injOn]
  · simp
  · intro j _ k _ heq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel heq))

private theorem upperBand_size {N d a : ℕ} (hd : 0 < d) (hN : 8 * d ≤ N) :
    (N : ℝ) / (8 * (d : ℝ)) ≤ ((upperBand N d a).card : ℝ) := by
  have hDiv := Nat.lt_mul_div_succ N (show 0 < 4 * d by positivity)
  have hBound : N ≤ 8 * d * (N / (4 * d)) := by nlinarith only [hDiv, hN]
  rw [upperBand_card hd, div_le_iff₀ (by positivity : 0 < 8 * (d : ℝ))]
  have hCast : (N : ℝ) ≤ (8 : ℝ) * (d : ℝ) * ((N / (4 * d) : ℕ) : ℝ) := by
    exact_mod_cast hBound
  simpa only [mul_comm (((N / (4 * d) : ℕ) : ℝ))] using hCast

private theorem upperBand_geometry {N d a T : ℕ} (hd : 0 < d) (hN : 8 * d ≤ N)
    (hT : T ∈ upperBand N d a) :
    3 * N < T ∧ 4 * T ≤ 7 * (2 * N) ∧ T % d = (a + a) % d := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hIdx := mem_range.mp hj
  have hLo := Nat.lt_mul_div_succ (3 * N) hd
  have hHi := Nat.mul_div_le (3 * N) d
  have hStep : (4 * d) * (j + 1) ≤ N :=
    (Nat.mul_le_mul_left (4 * d) (by omega : j + 1 ≤ N / (4 * d))).trans (Nat.mul_div_le N (4 * d))
  have hRem := Nat.mod_lt (a + a) hd
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hLo, Nat.zero_le (d * j), Nat.zero_le ((a + a) % d)]
  · nlinarith only [hHi, hStep, hRem, hN]
  · simp [Nat.add_mod]

private theorem masked_error_energy {N d a : ℕ} {κ e : ℝ} {S : Finset ℕ}
    (hS : S ⊆ range (4 * N + 1)) (hd : 0 < d) (ha : a < d)
    (u w : ℕ → ℝ)
    (hu : ∀ n ∉ Ioc N (2 * N), u n = 0)
    (hw : ∀ n ∉ Ioc N (2 * N), w n = 0)
    (hPt : ∀ n ∈ Ioc N (2 * N), 0 ≤ w n ∧ w n ≤ (N : ℝ) ^ e)
    (hF : FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ))) :
    (∑ T ∈ S, (pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a w)) ^ 2) ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2) := by
  have out (f : ℕ → ℝ) (hf : ∀ n ∉ Ioc N (2 * N), f n = 0) :
      ∀ n ∉ Ioc N (2 * N), ChenPrescribedProgressions.mask d a f n = 0 := by
    intro n hn
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hL2 := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a w) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (out u hu) (out w hw) (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hSum : (∑ n ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d a w n) ^ 2) ≤
      (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := by
        apply sum_le_sum
        intro n hn
        unfold ChenPrescribedProgressions.mask
        split_ifs
        · exact pow_le_pow_left₀ (hPt n hn).1 (hPt n hn).2 2
        · simpa using (sq_nonneg ((N : ℝ) ^ e))
      _ = _ := by
        have hCard : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
        simp [hCard]
  exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    (hL2.trans (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)))

private theorem sum_abs_le_quarter {N d : ℕ} {κ e : ℝ} {S : Finset ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ))
    (hGap : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e))
    (E : ℕ → ℝ)
    (hEnergy : (∑ T ∈ S, E T ^ 2) ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2)) :
    (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4 := by
  let x : ℝ := N
  let B : ℝ := x ^ (1 - e)
  let A : ℝ := (x ^ (1 - κ)) ^ 2 * (x * (x ^ e) ^ 2)
  let P : ℝ := x ^ (2 * κ - 4 * e)
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hB : 0 < B := Real.rpow_pos_of_pos hx _
  have hP : 0 < P := Real.rpow_pos_of_pos hx _
  have hAP : A * P = x * B ^ 2 := by
    dsimp only [A, P, B]
    simp only [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat]
    calc
      _ = x * (x ^ ((1 - κ) * 2) * x ^ (e * 2) * x ^ (2 * κ - 4 * e)) := by ring
      _ = x * x ^ ((1 - e) * 2) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 2
        ring
  have hPad : (∑ T ∈ S, E T ^ 2) ≤ (S.card : ℝ) * B ^ 2 / 16 := by
    calc
      _ ≤ A := hEnergy
      _ = x * B ^ 2 / P := (eq_div_iff hP.ne').mpr hAP
      _ ≤ x * B ^ 2 / (128 * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hGap
      _ = (x / (8 * (d : ℝ))) * B ^ 2 / 16 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (sq_nonneg _)) (by norm_num)
  have hCS : (∑ T ∈ S, |E T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
      (r := fun T => |E T|) (f := fun _ => 1) (g := fun T => E T ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun T _ => by simp [sq_abs])
  change (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * B / 4
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  calc
    _ ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * B ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hPad (by positivity)
    _ = _ := by ring

noncomputable def rightClassChens (N d a : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter fun p => IsChen p ∧ p % d = a

private theorem sum_convolution_le_right_class (N d a : ℕ) (S : Finset ℕ) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T) (ν : ℕ → ℝ)
    (hν₀ : ∀ n, 0 ≤ ν n) (hνOut : ∀ n, n ∉ Ioc N (2 * N) → ν n = 0)
    (hChen : ∀ n, ν n ≠ 0 → IsChen n ∧ n % d = a)
    (hWeight : ∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * ((rightClassChens N d a).card : ℝ) := by
  let I := Ioc N (2 * N)
  let R := rightClassChens N d a
  let rightWeight : ℕ → ℝ := fun n => if n ∈ R then ν n else 0
  have hNonneg (p : ℕ) : 0 ≤ rightWeight p := by
    dsimp [rightWeight]
    split_ifs <;> first | exact hν₀ p | exact le_rfl
  have hPair (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) :
      (if p + q ∈ S then ν p * ν q else 0) ≤ rightWeight p * ν q + ν p * rightWeight q := by
    by_cases hs : p + q ∈ S
    · rw [ite_eq_left hs]
      by_cases hpZero : ν p = 0
      · simp [rightWeight, hpZero]
      by_cases hqZero : ν q = 0
      · simp [rightWeight, hqZero]
      have hsum := hT (p + q) hs
      by_cases hpRight : N + N / 2 < p
      · have hmem : p ∈ R := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hp).2⟩, hChen p hpZero⟩
        rw [show rightWeight p = ν p from ite_eq_left hmem]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ p) (hNonneg q))
      · have hmem : q ∈ R := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hq).2⟩, hChen q hqZero⟩
        rw [show rightWeight q = ν q from ite_eq_left hmem]
        exact le_add_of_nonneg_left (mul_nonneg (hNonneg p) (hν₀ q))
    · rw [ite_eq_right hs]
      exact add_nonneg (mul_nonneg (hNonneg p) (hν₀ q)) (mul_nonneg (hν₀ p) (hNonneg q))
  have hReindex : (∑ T ∈ S, pairValue T ν ν) =
      ∑ p ∈ I, ∑ q ∈ I, if p + q ∈ S then ν p * ν q else 0 := by
    simp_rw [← ChenRightWindowLogTwo.convolution_as_pairs _ I ν ν hνOut hνOut]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    simp
  have hRightMass : (∑ p ∈ I, rightWeight p) ≤ scaleLog N * (R.card : ℝ) := by
    unfold rightWeight
    rw [← sum_filter]
    have hSubset : I.filter (· ∈ R) ⊆ R := fun p hp => (mem_filter.mp hp).2
    calc
      _ ≤ ∑ _p ∈ I.filter (· ∈ R), scaleLog N :=
        sum_le_sum fun p _ => (hWeight p).trans (scale_log_ge_block_log N)
      _ = ((I.filter (· ∈ R)).card : ℝ) * scaleLog N := by simp
      _ ≤ _ := by
        rw [mul_comm (scaleLog N)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSubset)) (scale_log_pos N).le
  calc
    _ = ∑ p ∈ I, ∑ q ∈ I, if p + q ∈ S then ν p * ν q else 0 := hReindex
    _ ≤ ∑ p ∈ I, ∑ q ∈ I, (rightWeight p * ν q + ν p * rightWeight q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hPair p q hp hq
    _ = 2 * ((∑ p ∈ I, rightWeight p) * ∑ q ∈ I, ν q) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    _ ≤ 2 * ((scaleLog N * (R.card : ℝ)) * (G * (N : ℝ) / scaleLog N)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hRightMass hMass (sum_nonneg fun n _ => hν₀ n)
        (mul_nonneg (scale_log_pos N).le (Nat.cast_nonneg _))
    _ = _ := by field_simp [(scale_log_pos N).ne']; ring

end ChenRightWindowLogTwo.Progressions

namespace ChenRightWindowLogTwo.UniformLeft

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open ChenRightWindowLogTwo ChenRightWindowLogTwo.Progressions ChenPrescribedProgressions
open scoped BigOperators Classical Topology


open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  from Conjectures.Goldbach.ChenPrescribedProgressions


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
  let S := ChenRightWindowLogTwo.Progressions.upperBand N d a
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
    have hDLe : D ≤ 3 * L := ChenRightWindowLogTwo.scale_log_le_three_block_log hL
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
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) := ChenRightWindowLogTwo.Progressions.upperBand_size hd hN
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hHi := (ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT).2.1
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
  have hErr₁ := ChenRightWindowLogTwo.Progressions.masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := ChenRightWindowLogTwo.Progressions.masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hQuarter₁ := ChenRightWindowLogTwo.Progressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₁ hErr₁
  have hQuarter₂ := ChenRightWindowLogTwo.Progressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₂ hErr₂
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
    obtain ⟨hFirst, hLast, hRem⟩ := ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT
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
  have hUpper := ChenRightWindowLogTwo.Progressions.sum_convolution_le_right_class N d a S
    (fun T hT => (ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT).1) (ChenPrescribedProgressions.mask d a ν) hMask₀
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
  obtain ⟨κ, c, J, G, hκ, _, hc, hJ, hG, hBlock⟩ := ChenRightWindowLogTwo.Progressions.masked_logarithmic_block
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

end ChenRightWindowLogTwo.UniformLeft

namespace ChenRightWindowLogTwo.Fixed

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Progressions
open scoped Classical Topology


/-- The distinct targets in the frozen right-hand window with the fixed endpoints `q` and `q+6`. -/
noncomputable def fixedRightHits (X d r q : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
    n % d = r ∧ n % 6 = 4 ∧
      ∃ p : ℕ, p + q = n ∧ IsChen p ∧ IsChen q ∧ IsChen (q + 6)

/-- A hit gives a witness of the exact form in the frozen task, with `n - p = q`. -/
theorem hit_gives_frozen_witness {X d r q n : ℕ} (h : n ∈ fixedRightHits X d r q) :
    ∃ p ∈ range (n + 1), n - p = q ∧
      (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
      ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
      (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2 := by
  obtain ⟨_, _, _, p, hp, hpChen, hq, hqAddSix⟩ := mem_filter.mp h
  refine ⟨p, mem_range.mpr (by omega), ?_⟩
  rw [show n - p = q by omega]
  exact ⟨rfl, hpChen, hq, hqAddSix⟩

/-- Shifting by `q` can lose at most `q` primes at the upper edge of the window. -/
private theorem card_le_hits_add_q {X d r q D A : ℕ} (hdD : d ∣ D) (h6D : 6 ∣ D)
    (hA : A < D) (hA6 : A % 6 = 5) (hAr : (A + q) % d = r)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hqAddSix : IsChen (q + 6)) :
    (rightClassChens X D A).card ≤ (fixedRightHits X d r q).card + q := by
  let R := rightClassChens X D A
  let kept := R.filter fun p => p + q ≤ 2 * X
  let tail := R.filter fun p => ¬p + q ≤ 2 * X
  have hPart : kept.card + tail.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun p => p + q ≤ 2 * X)
  have hKept : kept.card ≤ (fixedRightHits X d r q).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p + q)
    · intro p hp
      change p + q ∈ fixedRightHits X d r q
      obtain ⟨hpR, hUpper⟩ := mem_filter.mp hp
      obtain ⟨hWindow, hpChen, hpD⟩ := mem_filter.mp hpR
      have hpA : p ≡ A [MOD D] := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hA] using hpD
      have hp6 : p % 6 = 5 := calc
        _ = A % 6 := hpA.of_dvd h6D
        _ = _ := hA6
      have hResidue : (p + q) % d = r := calc
        _ = (A + q) % d := (hpA.of_dvd hdD).add_right q
        _ = _ := hAr
      have hSix : (p + q) % 6 = 4 := by rw [Nat.add_mod, hp6, hq6]
      have hLower := (mem_Icc.mp hWindow).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hUpper⟩,
        hResidue, hSix, p, rfl, hpChen, hq, hqAddSix⟩
    · intro p _ p' _ hEq
      exact Nat.add_right_cancel hEq
  have hTail : tail.card ≤ q := by
    calc
      _ ≤ (Ioc (2 * X - q) (2 * X)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hpR, hBeyond⟩ := mem_filter.mp hp
        obtain ⟨hLower, hUpper⟩ := mem_Icc.mp (mem_filter.mp hpR).1
        exact mem_Ioc.mpr ⟨by omega, hUpper⟩
      _ ≤ q := by rw [Nat.card_Ioc]; omega
  change R.card ≤ _
  omega

end ChenRightWindowLogTwo.Fixed

namespace ChenRightWindowLogTwo.Cover

open Finset ChenRightWindowLogTwo.Targets

def endpoints : Finset ℕ := {5, 11, 17, 23, 41, 47, 107}

private def baseChoices : Finset ℕ := {5, 11, 17, 23, 41}
private def sevenChoices : Finset ℕ := {5, 17, 107}
private def otherChoices : Finset ℕ := {5, 17, 47}

/-- The left summand and its shift by two both avoid the prime `ell`. -/
def Avoids (n ell q : ℕ) : Prop := q % ell ≠ n % ell ∧ q % ell ≠ (n + 2) % ell

instance (n ell q : ℕ) : Decidable (Avoids n ell q) := inferInstanceAs (Decidable (_ ∧ _))

private theorem prime_has_P2 {p : ℕ} (hp : p.Prime) : P2 p := by
  change p.primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime hp]
  simp

private theorem two_primes_have_P2 {p r : ℕ} (hp : p.Prime) (hr : r.Prime) : P2 (p * r) := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hr] at h
  exact h.le

theorem endpoints_bound {q : ℕ} (hq : q ∈ endpoints) : q ≤ 107 := by
  simp only [endpoints, mem_insert, mem_singleton] at hq
  omega

theorem endpoints_verified {q : ℕ} (hq : q ∈ endpoints) : RightEndpoint q ∧ q % 6 = 5 := by
  simp only [endpoints, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 7) (by decide)⟩,
      by decide, prime_has_P2 (p := 13) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 13) (by decide)⟩,
      by decide, prime_has_P2 (p := 19) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 19) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 5) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, two_primes_have_P2 (p := 5) (r := 5) (by decide) (by decide)⟩,
      by decide, prime_has_P2 (p := 31) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 43) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 7) (r := 7) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, two_primes_have_P2 (p := 7) (r := 7) (by decide) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 11) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 109) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 23) (by decide) (by decide)⟩, by decide⟩

private theorem base_differences {a b : ℕ} (ha : a ∈ baseChoices) (hb : b ∈ baseChoices) (hab : a < b) :
    b - a ∣ 360 := by
  simp only [baseChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

private theorem other_differences {a b : ℕ} (ha : a ∈ otherChoices) (hb : b ∈ otherChoices) (hab : a < b) :
    b - a ∣ 420 := by
  simp only [otherChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | decide | omega

private theorem injOn_mod_of_differences {S : Finset ℕ} {ell D : ℕ} (h : ¬ ell ∣ D)
    (hDiff : ∀ ⦃a b : ℕ⦄, a ∈ S → b ∈ S → a < b → b - a ∣ D) :
    Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ) := by
  intro a ha b hb hEq
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact (h ((Nat.modEq_iff_dvd' hlt.le).mp hEq |>.trans (hDiff ha hb hlt))).elim
  · exact heq
  · exact (h ((Nat.modEq_iff_dvd' hgt.le).mp hEq.symm |>.trans (hDiff hb ha hgt))).elim

private theorem prime_ge_seven {ell : ℕ} (hp : ell.Prime) (h₅ : 5 ≤ ell) (hne : ell ≠ 5) : 7 ≤ ell := by
  have h₆ : ell ≠ 6 := fun h => (by decide : ¬ (6 : ℕ).Prime) (h ▸ hp)
  omega

private theorem prime_not_dvd_360 {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) : ¬ ell ∣ 360 := by
  intro h
  change ell ∣ (2 ^ 3 * 3 ^ 2) * 5 at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega

private theorem prime_not_dvd_420 {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) (hne : ell ≠ 7) : ¬ ell ∣ 420 := by
  intro h
  change ell ∣ 60 * 7 at h
  rcases hp.dvd_mul.mp h with h | h
  · exact prime_not_dvd_360 hp h₇ (h.trans (by decide))
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega

private theorem base_injOn {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) :
    Set.InjOn (fun q : ℕ => q % ell) (baseChoices : Set ℕ) :=
  injOn_mod_of_differences (prime_not_dvd_360 hp h₇) (fun _ _ ha hb hab => base_differences ha hb hab)

private theorem seven_injOn : Set.InjOn (fun q : ℕ => q % 7) (sevenChoices : Set ℕ) := by
  intro a ha b hb he
  change a % 7 = b % 7 at he
  simp only [mem_coe, sevenChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

private def badChoices (S : Finset ℕ) (n ell : ℕ) : Finset ℕ := S.filter (fun q => ¬ Avoids n ell q)

private theorem card_bad_choices_le_two (S : Finset ℕ) (n ell : ℕ)
    (hinj : Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ)) : (badChoices S n ell).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun q : ℕ => q % ell) (t := {n % ell, (n + 2) % ell}) ?_ ?_).trans card_le_two
  · intro q hq
    have hBad := (mem_filter.mp hq).2
    simp only [Avoids, not_and_or, not_not] at hBad
    change q % ell ∈ ({n % ell, (n + 2) % ell} : Finset ℕ)
    simpa only [mem_insert, mem_singleton] using hBad
  · intro q hq r hr he
    exact hinj (mem_filter.mp hq).1 (mem_filter.mp hr).1 he

private theorem choose_outside_bads (n : ℕ) (S L : Finset ℕ) (hCard : 2 * L.card < S.card)
    (hinj : ∀ ell ∈ L, Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ)) :
    ∃ q ∈ S, ∀ ell ∈ L, Avoids n ell q := by
  let B := L.biUnion (badChoices S n)
  have hB : B.card ≤ 2 * L.card := calc
    _ ≤ ∑ ell ∈ L, (badChoices S n ell).card := card_biUnion_le
    _ ≤ ∑ _ell ∈ L, (2 : ℕ) := sum_le_sum (fun ell he => card_bad_choices_le_two S n ell (hinj ell he))
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨q, hq, hNot⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hCard)
  refine ⟨q, hq, fun ell he => ?_⟩
  by_contra h
  exact hNot (mem_biUnion.mpr ⟨ell, he, mem_filter.mpr ⟨hq, h⟩⟩)

private theorem base_safe_five_card {n : ℕ} (hn : n % 5 ≠ 1) :
    2 < (baseChoices.filter (Avoids n 5)).card := by
  have hAdd : (n + 2) % 5 = (n % 5 + 2) % 5 := by omega
  have hCases : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have hFilter : baseChoices.filter (Avoids n 5) = baseChoices.filter (Avoids (n % 5) 5) := by
    ext q
    simp only [mem_filter, Avoids, Nat.mod_mod, hAdd]
  rw [hFilter]
  rcases hCases with hr | hr | hr | hr <;> rw [hr] <;> decide

private theorem mixed_safe_five {n q : ℕ} (hn : n % 5 = 1) (hq : q ∈ sevenChoices ∨ q ∈ otherChoices) :
    Avoids n 5 q := by
  have hAdd : (n + 2) % 5 = 3 := by omega
  simp only [Avoids, hn, hAdd]
  simp only [sevenChoices, otherChoices, mem_insert, mem_singleton] at hq
  rcases hq with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide

/-- A single true right endpoint avoids every large prime from a set of at most two. -/
theorem choose_avoiding_primes (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell ∈ L, ell.Prime ∧ 5 ≤ ell) (hCard : L.card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ ∀ ell ∈ L, Avoids n ell q := by
  have hBase : baseChoices ⊆ endpoints := by decide
  by_cases hFive : 5 ∈ L
  · let L' := L.erase 5
    have hOne : L'.card ≤ 1 := by
      rw [show L'.card = L.card - 1 from card_erase_of_mem hFive]
      omega
    have hBig (ell : ℕ) (hell : ell ∈ L') : ell.Prime ∧ 7 ≤ ell := by
      obtain ⟨hne, he⟩ := mem_erase.mp hell
      exact ⟨(hPrimes ell he).1, prime_ge_seven (hPrimes ell he).1 (hPrimes ell he).2 hne⟩
    have hChoose : ∃ q ∈ endpoints, Avoids n 5 q ∧ ∀ ell ∈ L', Avoids n ell q := by
      by_cases hRes : n % 5 = 1
      · by_cases hSeven : 7 ∈ L'
        · have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (sevenChoices : Set ℕ) := by
            rw [card_le_one] at hOne
            rw [hOne ell hell 7 hSeven]
            exact seven_injOn
          obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n sevenChoices L'
            (by
              have h : sevenChoices.card = 3 := by decide
              omega) hInj
          have hS : sevenChoices ⊆ endpoints := by decide
          exact ⟨q, hS hq, mixed_safe_five hRes (Or.inl hq), hAvoid⟩
        · have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (otherChoices : Set ℕ) := by
            have hne : ell ≠ 7 := fun h => hSeven (h ▸ hell)
            exact injOn_mod_of_differences (prime_not_dvd_420 (hBig ell hell).1 (hBig ell hell).2 hne)
              (fun _ _ ha hb hab => other_differences ha hb hab)
          obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n otherChoices L'
            (by
              have h : otherChoices.card = 3 := by decide
              omega) hInj
          have hS : otherChoices ⊆ endpoints := by decide
          exact ⟨q, hS hq, mixed_safe_five hRes (Or.inr hq), hAvoid⟩
      · let S := baseChoices.filter (Avoids n 5)
        have hBound : 2 < S.card := base_safe_five_card hRes
        have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ) :=
          (base_injOn (hBig ell hell).1 (hBig ell hell).2).mono fun _ h => (mem_filter.mp h).1
        obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n S L' (by omega) hInj
        exact ⟨q, hBase (mem_filter.mp hq).1, (mem_filter.mp hq).2, hAvoid⟩
    obtain ⟨q, hq, h₅, hRest⟩ := hChoose
    refine ⟨q, hq, (endpoints_verified hq).1, (endpoints_verified hq).2, fun ell hell => ?_⟩
    by_cases he : ell = 5
    · simpa [he] using h₅
    · exact hRest ell (mem_erase.mpr ⟨he, hell⟩)
  · have hInj (ell : ℕ) (hell : ell ∈ L) : Set.InjOn (fun q : ℕ => q % ell) (baseChoices : Set ℕ) := by
      have hne : ell ≠ 5 := fun h => hFive (h ▸ hell)
      exact base_injOn (hPrimes ell hell).1 (prime_ge_seven (hPrimes ell hell).1 (hPrimes ell hell).2 hne)
    have hBaseCard : baseChoices.card = 5 := by decide
    obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n baseChoices L (by omega) hInj
    exact ⟨q, hBase hq, (endpoints_verified (hBase hq)).1, (endpoints_verified (hBase hq)).2, hAvoid⟩

theorem choose_for_two_primes (n : ℕ) {ell₁ ell₂ : ℕ} (h₁ : ell₁.Prime) (h₂ : ell₂.Prime)
    (h₁₅ : 5 ≤ ell₁) (h₂₅ : 5 ≤ ell₂) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ Avoids n ell₁ q ∧ Avoids n ell₂ q := by
  have hp (ell : ℕ) (he : ell ∈ ({ell₁, ell₂} : Finset ℕ)) : ell.Prime ∧ 5 ≤ ell := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨h₁, h₁₅⟩
    · exact ⟨h₂, h₂₅⟩
  obtain ⟨q, hq, hRight, hSix, hAvoid⟩ := choose_avoiding_primes n {ell₁, ell₂} hp card_le_two
  exact ⟨q, hq, hRight, hSix, hAvoid ell₁ (by simp), hAvoid ell₂ (by simp)⟩

private theorem not_dvd_left_product {n q ell : ℕ} (hq : q ≤ n) (hp : ell.Prime)
    (hAvoid : Avoids n ell q) : ¬ ell ∣ (n - q) * (n - q + 2) := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · apply hAvoid.1
    simpa only [Nat.sub_add_cancel hq, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm
  · apply hAvoid.2
    have hSum : n - q + 2 + q = n + 2 := by omega
    simpa only [hSum, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm

/-- The actual left complement has no prohibited prime divisor, with no squarefreeness needed on `d`. -/
theorem choose_large_target_coprime {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4) (hBig : 107 ≤ n)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ q ≤ n ∧ ((n - q) * (n - q + 2)).Coprime d := by
  let L := d.primeFactors.filter (fun ell => 5 ≤ ell)
  have hPrimes (ell : ℕ) (hell : ell ∈ L) : ell.Prime ∧ 5 ≤ ell :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hell).1, (mem_filter.mp hell).2⟩
  obtain ⟨q, hq, hRight, hSix, hAvoid⟩ := choose_avoiding_primes n L hPrimes hCard
  have hLe := (endpoints_bound hq).trans hBig
  refine ⟨q, hq, hRight, hSix, hLe, ?_⟩
  apply Nat.coprime_of_dvd'
  intro ell hp hDvd hDivD
  by_cases hLarge : 5 ≤ ell
  · have hIn : ell ∈ L := mem_filter.mpr ⟨hp.mem_primeFactors hDivD hd.ne', hLarge⟩
    exact (not_dvd_left_product hLe hp (hAvoid ell hIn) hDvd).elim
  · have hFour : ell ≠ 4 := fun h => (by decide : ¬ (4 : ℕ).Prime) (h ▸ hp)
    have hSmall : ell = 2 ∨ ell = 3 := by have := hp.two_le; omega
    have hLeft : (n - q) % 6 = 5 := by omega
    rcases hp.dvd_mul.mp hDvd with hDvd | hDvd <;> rw [Nat.dvd_iff_mod_eq_zero] at hDvd <;>
      rcases hSmall with rfl | rfl <;> omega

/-- A left representative compatible with both the target residue and the class five modulo six. -/
theorem choose_admissible_left {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧
      ∃ a : ℕ, a % 6 = 5 ∧ (a + q) % d = n % d ∧ (a * (a + 2)).Coprime d := by
  let m := n + 642 * d
  have hBig : 107 ≤ m := by dsimp [m]; omega
  have hm₆ : m % 6 = 4 := by dsimp [m]; omega
  have hm : m % d = n % d := by simp [m, Nat.mul_comm]
  obtain ⟨q, hq, hRight, hSix, hLe, hCo⟩ := choose_large_target_coprime hd hm₆ hBig hCard
  refine ⟨q, hq, hRight, hSix, m - q, by omega, ?_, hCo⟩
  rwa [Nat.sub_add_cancel hLe]

/-- Select a fixed genuine right endpoint and a compatible reduced representative. -/
theorem choose_target_residue {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧
      ∃ a < d, (a + q) % d = n % d ∧ (a * (a + 2)).Coprime d := by
  obtain ⟨q, hq, hRight, hSix, a₀, _, hTarget, hCo⟩ := choose_admissible_left hd hn hCard
  let a := a₀ % d
  have ha : a ≡ a₀ [MOD d] := Nat.mod_modEq _ _
  have hSum : a + q ≡ n [MOD d] := (ha.add_right q).trans hTarget
  have hCoprime : (a * (a + 2)).Coprime d := by
    unfold Nat.Coprime
    rw [(ha.mul (ha.add_right 2)).gcd_eq]
    exact hCo
  exact ⟨q, hq, hRight, hSix, a, Nat.mod_lt _ hd, hSum, hCoprime⟩


end ChenRightWindowLogTwo.Cover

namespace ChenRightWindowLogTwo.Uniform

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Progressions ChenRightWindowLogTwo.Fixed
open scoped Classical Topology

private theorem eventually_absorb (C : ℝ) (hC : 0 < C) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) →
      2 * (B : ℝ) ≤ C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) := by
  let L := 2 * (B : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  filter_upwards [eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hC hL)] with X hX hsmall
  intro d hd hdX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) ^ 2 * scaleLog X ^ 2 := mul_pos (sq_pos_of_pos hdp) (sq_pos_of_pos (scale_log_pos X))
  have hpow : (d : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hdp.le hdX _
      _ = _ := by rw [← Real.rpow_mul_natCast hXp.le]; norm_num
  have hs : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hXp]; norm_num
  have hboth : (d : ℝ) ^ 2 * scaleLog X ^ 2 ≤ C / L * (X : ℝ) := by
    calc
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (C / L * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hpow hsmall (sq_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [mul_left_comm, hs]
  have hscaled := mul_le_mul_of_nonneg_left hboth hL.le
  have heq : L * (C / L * (X : ℝ)) = C * X := by field_simp
  rw [heq] at hscaled
  exact (show 2 * (B : ℝ) ≤ L by dsimp [L]; linarith).trans ((le_div_iff₀ hden).mpr hscaled)

/-- Uniform in all indicated moduli, admissible left residues and bounded true right endpoints. -/
theorem bounded_shifts_of_uniform_left {θ C : ℝ} (hθ : θ ≤ 1 / 4) (hC : 0 < C) (X₀ : ℕ)
    (hleft : ∀ X ≥ X₀, ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d →
      C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤ ((rightClassChens X d a).card : ℝ)) (B : ℕ) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁, ∀ d a q : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → q ≤ B → q % 6 = 5 →
      IsChen q → IsChen (q + 6) →
      (C / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 1, eventually_absorb C hC B] with X hX hXpos hMargin
  intro d a q hd h6d hdX ha ha6 hcop hB hq6 hq hq'
  have hXone : 1 ≤ (X : ℝ) := by exact_mod_cast hXpos
  have hCap := hMargin d hd (hdX.trans (Real.rpow_le_rpow_of_exponent_le hXone hθ))
  have hCount := hleft X hX d a hd h6d hdX ha ha6 hcop
  have hTail : ((rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenRightWindowLogTwo.Fixed.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hBR : (q : ℝ) ≤ B := by exact_mod_cast hB
  rw [show (C / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) =
      (C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hCap, hCount, hTail, hBR]

/-- A single positive power range and constant apply to every admissible class
and every right endpoint up to the fixed bound B. -/
theorem genuine_covered_rows (B : ℕ) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → q ≤ B → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθupper, hC, X₀, hleft⟩ := ChenRightWindowLogTwo.UniformLeft.right_chens_log_two_uniform
  obtain ⟨X₁, hbound⟩ := bounded_shifts_of_uniform_left (by linarith : θ ≤ 1 / 4) hC X₀ hleft B
  exact ⟨θ, C / 2, hθ, hθupper, half_pos hC, X₁, hbound⟩

private theorem prime_support_lcm_six (d : ℕ) (hd : 0 < d) :
    ((d.lcm 6).primeFactors.filter (fun p => 5 ≤ p)) ⊆ d.primeFactors.filter (fun p => 5 ≤ p) := by
  intro p hp
  obtain ⟨hmem, h5⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hprod := (Nat.dvd_of_mem_primeFactors hmem).trans (Nat.lcm_dvd_mul d 6)
  have hp6 : ¬ p ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h
    rcases (show p = 5 ∨ p = 6 by omega) with rfl | rfl
    · exact (by decide : ¬ 5 ∣ 6) h
    · exact (by decide : ¬ Nat.Prime 6) hprime
  exact mem_filter.mpr ⟨hprime.mem_primeFactors ((hprime.dvd_mul.mp hprod).resolve_right hp6) hd.ne', h5⟩

/-- Every eligible class with at most two distinct prime divisors of its modulus above three
contains many actual targets throughout a uniform power range. The chosen q depends only on
the modulus and class and is fixed before the scale X is selected. -/
theorem positive_in_every_two_prime_class :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      ∃ q ∈ ChenRightWindowLogTwo.Cover.endpoints, IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ) ^ θ →
        C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((fixedRightHits X d (n % d) q).card : ℝ) := by
  obtain ⟨θ, K, hθ, _, hK, X₁, hbound⟩ := genuine_covered_rows 107
  have ht : 0 < θ / 2 := half_pos hθ
  have hGrow := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₂, hthreshold⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop 6)
  refine ⟨θ / 2, K / 36, ht, by positivity, max (max X₁ X₂) 1, ?_⟩
  intro d n hd hn hcard
  let D := d.lcm 6
  have hdD : d ∣ D := Nat.dvd_lcm_left d 6
  have h6D : 6 ∣ D := Nat.dvd_lcm_right d 6
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hcardD := (card_le_card (prime_support_lcm_six d hd)).trans hcard
  obtain ⟨q, hqSet, hq, hq6, a, ha, hres, hacop⟩ :=
    ChenRightWindowLogTwo.Cover.choose_target_residue (d := D) hD hn hcardD
  have haq : a + q ≡ n [MOD D] := hres
  have haSix : a % 6 = 5 := by
    have he := haq.of_dvd h6D
    change (a + q) % 6 = n % 6 at he
    omega
  refine ⟨q, hqSet, hq.1, hq.2, ?_⟩
  intro X hX hdX
  have hX₁ : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX
  have hX₂ : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by have := (le_max_right (max X₁ X₂) 1).trans hX; omega)
  have hmod : (D : ℝ) ≤ 6 * d := by
    have ht' := Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0 < 6)) (Nat.lcm_dvd_mul d 6)
    dsimp [D]
    exact_mod_cast (show d.lcm 6 ≤ 6 * d by simpa only [Nat.mul_comm] using ht')
  have hBig : (6 : ℝ) ≤ (X : ℝ) ^ (θ / 2) := hthreshold X hX₂
  have hdRange : (D : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ 6 * (d : ℝ) := hmod
      _ ≤ (X : ℝ) ^ (θ / 2) * (X : ℝ) ^ (θ / 2) :=
        mul_le_mul hBig hdX (Nat.cast_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [← Real.rpow_add hXp, show θ / 2 + θ / 2 = θ by ring]
  have hCount := hbound X hX₁ D a q hD h6D hdRange ha haSix hacop
    (ChenRightWindowLogTwo.Cover.endpoints_bound hqSet) hq6 hq.1 hq.2
  rw [hres] at hCount
  have hsub : fixedRightHits X D (n % D) q ⊆ fixedRightHits X d (n % d) q := by
    intro z hz
    obtain ⟨hZ, hZr, hrest⟩ := mem_filter.mp hz
    have he : z ≡ n [MOD D] := hZr
    exact mem_filter.mpr ⟨hZ, he.of_dvd hdD, hrest⟩
  have hdb : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsquare := pow_le_pow_left₀ hDb.le hmod 2
  have hden := mul_le_mul_of_nonneg_right hsquare (sq_nonneg (scaleLog X))
  calc
    _ = K * (X : ℝ) / ((6 * (d : ℝ)) ^ 2 * scaleLog X ^ 2) := by
      field_simp [hdb.ne', (scale_log_pos X).ne']
      ring
    _ ≤ K * (X : ℝ) / ((D : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hDb) (sq_pos_of_pos (scale_log_pos X))) hden
    _ ≤ _ := hCount.trans (Nat.cast_le.mpr (card_le_card hsub))

end ChenRightWindowLogTwo.Uniform

namespace ChenRightWindowLogTwo.LocalMass

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenRightWindowLogTwo
open scoped Classical Topology

open private ChenSquareSample.RoughModel.affine_card ChenSquareSample.RoughModel.affine_density
  ChenSquareSample.RoughModel.interval_upper_zero from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem density_after_omitting {R : (p : ℕ) → Finset (ZMod p)} (w : ℕ) {d k : ℕ}
    (hd : 0 < d) (hk : d.primeFactors.card ≤ k)
    (hAdmissible : ∀ p, p.Prime → localMass R p ≤ 4 / 5) :
    (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ d), (1 - localMass R p)) ≤
      (5 : ℝ) ^ k * density R w := by
  let S := w.primesLE.filter (fun p => p ∣ d)
  let T := w.primesLE.filter (fun p => ¬ p ∣ d)
  let f p := 1 - localMass R p
  have hS : S ⊆ d.primeFactors := fun p hp =>
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hd.ne'
  have hPos (p : ℕ) (hp : p ∈ w.primesLE) : 0 ≤ f p := by
    dsimp [f]
    linarith only [hAdmissible p (Nat.prime_of_mem_primesLE hp)]
  have hT : 0 ≤ ∏ p ∈ T, f p := prod_nonneg fun p hp => hPos p (mem_filter.mp hp).1
  have hFull : (∏ p ∈ S, f p) * (∏ p ∈ T, f p) = density R w := prod_filter_mul_prod_filter_not ..
  have hFloor : 1 ≤ ∏ p ∈ S, f p * 5 := by
    apply one_le_prod₀
    intro p hp
    dsimp [f]
    linarith only [hAdmissible p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)]
  rw [prod_mul_distrib, prod_const] at hFloor
  have hMissing := mul_le_mul_of_nonneg_right hFloor hT
  rw [one_mul, mul_right_comm, hFull, mul_comm] at hMissing
  have hDen : 0 ≤ density R w := prod_nonneg hPos
  exact hMissing.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) ((card_le_card hS).trans hk)) hDen)

private theorem sifted_progression_bounded_primes (R : (p : ℕ) → Finset (ZMod p)) (w X a : ℕ)
    {d k : ℕ} (hd : 0 < d) (hk : d.primeFactors.card ≤ k)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) :
    (((sifted R w 0 X).filter (fun n => Nat.ModEq d n a)).card : ℝ) ≤
      4 * ((X : ℝ) / d + 1) * ((5 : ℝ) ^ k * density R w) + ((w : ℝ) ^ 1040) ^ 2 := by
  let S := (sifted R w 0 X).filter (fun n => Nat.ModEq d n a)
  let A := a % d
  let R' := affineForbidden R A d
  have hn {n : ℕ} (h : Nat.ModEq d n a) : A + d * (n / d) = n := by
    have h' : n % d = A := h
    rw [← h']
    exact Nat.mod_add_div n d
  have hinj : Set.InjOn (fun n => n / d) S := by
    intro n hm j hj he
    exact (hn (mem_filter.mp hm).2).symm.trans ((congrArg (fun t => A + d * t) he).trans (hn (mem_filter.mp hj).2))
  have hsub : S.image (fun n => n / d) ⊆ sifted R' w 0 (X / d) := by
    intro t ht
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp ht
    obtain ⟨hs, he⟩ := mem_filter.mp hnS
    obtain ⟨hI, hgood⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (mem_Icc.mp hI).2⟩, ?_⟩
    intro p hp hbad
    have hprime := (mem_filter.mp hp).2
    let _ : Fact p.Prime := ⟨hprime⟩
    simp only [R', affineForbidden, dite_eq_left hprime] at hbad
    by_cases hpd : p ∣ d
    · simp only [ite_eq_left hpd, notMem_empty] at hbad
    rw [ite_eq_right hpd] at hbad
    obtain ⟨v, hv, hv'⟩ := mem_image.mp hbad
    apply hgood p hp
    have h₀ : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
    have h₁ := (div_eq_iff h₀).mp hv'
    have h₂ := congrArg (fun t : ℕ => (t : ZMod p)) (hn he)
    simp only [Nat.cast_add, Nat.cast_mul] at h₂
    have heq : (n : ZMod p) = v := by linear_combination -h₁ - h₂
    rwa [heq]
  have hlocal (p : ℕ) (hp : p.Prime) : (R' p).card ≤ 4 ∧ localMass R' p ≤ 4 / 5 := by
    have hh := ChenSquareSample.RoughModel.affine_card R A d hp
    by_cases hpd : p ∣ d
    · simp only [ite_eq_left hpd] at hh
      norm_num [localMass, R', hh]
    · rw [ite_eq_right hpd] at hh
      simpa only [localMass, R', hh] using hr p hp
  have hu := ChenSquareSample.RoughModel.interval_upper_zero R' w (X / d) hlocal
  rw [show density R' w = _ from ChenSquareSample.RoughModel.affine_density R A d w] at hu
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  refine (Nat.cast_le.mpr hcard).trans (hu.trans ?_)
  rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow]
  refine add_le_add ?_ le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl) (by norm_num))
    (density_after_omitting w hd hk (fun p hp => (hr p hp).2))
    (prod_nonneg fun p hp => by linarith only [(hr p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).2])
    (by positivity)

private theorem clean_pair_residue_card_le (N w a : ℕ) {d k : ℕ} (hd : 0 < d) (ha : a < d)
    (hk : d.primeFactors.card ≤ k) :
    (((Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)).card : ℝ) ≤
      4 * ((2 * (N : ℝ)) / d + 1) * ((5 : ℝ) ^ k * density ChenRightWindowLogTwo.twinRoots w) + ((w : ℝ) ^ 1040) ^ 2 := by
  let S := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)
  have hS : S ⊆ (sifted ChenRightWindowLogTwo.twinRoots w 0 (2 * N)).filter (fun n => Nat.ModEq d n a) := by
    intro n hn
    obtain ⟨hI, hFirst, hSecond, hResidue⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hI).2⟩, ?_⟩, ?_⟩
    · intro p hp hBad
      rw [ChenRightWindowLogTwo.primes_eq] at hp
      simp only [ChenRightWindowLogTwo.twinRoots, mem_insert, mem_singleton] at hBad
      rcases hBad with h | h
      · exact hFirst p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
      · have hz : ((n + 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
        exact hSecond p hp ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    · change n % d = a % d
      exact hResidue.trans (Nat.mod_eq_of_lt ha).symm
  refine (Nat.cast_le.mpr (card_le_card hS)).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using sifted_progression_bounded_primes
    ChenRightWindowLogTwo.twinRoots w (2 * N) a hd hk ChenRightWindowLogTwo.twin_roots_admissible

/-- Distinct large prime factors contribute at most two more factors beyond two and three. -/
theorem prime_factors_card_le_four {d : ℕ}
    (h : (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2) : d.primeFactors.card ≤ 4 := by
  have hSmall : d.primeFactors.filter (fun p => ¬ 5 ≤ p) ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hP, hLt⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hP
    have h₂ := hprime.two_le
    have h₄ : p ≠ 4 := fun he => (by decide : ¬ (4 : ℕ).Prime) (he ▸ hprime)
    simp only [mem_insert, mem_singleton]
    omega
  have hBound := (card_le_card hSmall).trans (show ({2, 3} : Finset ℕ).card ≤ 2 from card_le_two)
  have hPart := card_filter_add_card_filter_not (s := d.primeFactors) (fun p => 5 ≤ p)
  omega

/-- A genuine rough left weight has mass (O(N/(d\log N))) in each single residue
class of a power-size modulus with at most `k` distinct prime factors. -/
theorem genuine_residue_mass {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ w d a : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * N) 131072 →
      ρ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      0 < d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → a < d → d.primeFactors.card ≤ k →
      (∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % d = a), genuine (3 * N) w n) ≤
        C * (N : ℝ) / ((d : ℝ) * scaleLog N) := by
  let C : ℝ := 96 * (5 : ℝ) ^ k / ρ ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hLogN hPower w d a hw hCut hRough hd hdN ha hk
  let D := scaleLog N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hD : 0 < D := scale_log_pos N
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hBLog : 1 ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    (show 1 ≤ Real.log (N : ℝ) from hLogN).trans (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hCutR : (w : ℝ) ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hBase : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hBasePos := zero_lt_one.trans_le hBase
    calc
      _ ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← pow_mul]
        refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hCutR _).trans ?_
        rw [← Real.rpow_mul_natCast hBasePos.le]
        exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
      _ ≤ _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) / ((d : ℝ) * D ^ 2) := by
    apply (le_div_iff₀ (show 0 < (d : ℝ) * D ^ 2 by positivity)).mpr
    have hHalf : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    have hFull : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
      rw [← Real.rpow_add hx]; norm_num
    calc
      _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by
        exact mul_le_mul hErr₁ (mul_le_mul hdN hPower (sq_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [hHalf, hFull]
  have hShort : (ρ / 2) * D ≤ Real.log ((w : ℝ) + 1) := by
    have hW : (w : ℝ) ≤ (w : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hGrow := hRough.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) hW)
    have hLong := mul_le_mul_of_nonneg_left (ChenRightWindowLogTwo.scale_log_le_twice_long_log hBLog) (half_pos hρ).le
    linarith only [hGrow, hLong]
  have hDensity : density ChenRightWindowLogTwo.twinRoots w ≤ 2 / ((ρ / 2) * D) ^ 2 := by
    refine (ChenRightWindowLogTwo.twin_density_le w hw).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by positivity))
      (pow_le_pow_left₀ (by positivity) hShort _)
  have hDensity₀ : 0 ≤ density ChenRightWindowLogTwo.twinRoots w := prod_nonneg fun p hp => by
    linarith only [(ChenRightWindowLogTwo.twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  have hOne : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hdp).mpr (by
    rw [one_mul]
    exact hdN.trans ((Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  have hSize : 4 * (2 * (N : ℝ) / (d : ℝ) + 1) ≤ 12 * ((N : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc]
    linarith only [hOne]
  let A := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)
  have hCard : (A.card : ℝ) ≤ C * (N : ℝ) / ((d : ℝ) * D ^ 2) := by
    calc
      _ ≤ 4 * (2 * (N : ℝ) / d + 1) * ((5 : ℝ) ^ k * density ChenRightWindowLogTwo.twinRoots w) + ((w : ℝ) ^ 1040) ^ 2 :=
        clean_pair_residue_card_le N w a hd ha hk
      _ ≤ 12 * ((N : ℝ) / d) * ((5 : ℝ) ^ k * (2 / ((ρ / 2) * D) ^ 2)) + (N : ℝ) / ((d : ℝ) * D ^ 2) := by
        apply add_le_add _ hErr
        exact mul_le_mul hSize (mul_le_mul_of_nonneg_left hDensity (by positivity))
          (mul_nonneg (by positivity) hDensity₀) (by positivity)
      _ = _ := by
        dsimp [C]
        field_simp [hdp.ne', hρ.ne', hD.ne']
        ring
  let U := (Ioc N (2 * N)).filter (fun n => n % d = a)
  have hRestrict : (∑ n ∈ A, genuine (3 * N) w n) = ∑ n ∈ U, genuine (3 * N) w n := by
    apply sum_subset
    · intro n hn
      obtain ⟨hnI, _, _, hnD⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnI, hnD⟩
    · intro n hn hNo
      by_contra hNonzero
      obtain ⟨_, _, hR₁, hR₂⟩ := genuine_support hNonzero
      obtain ⟨hI, hDa⟩ := mem_filter.mp hn
      exact hNo (mem_filter.mpr ⟨hI, hR₁, hR₂, hDa⟩)
  change (∑ n ∈ U, genuine (3 * N) w n) ≤ _
  rw [← hRestrict]
  have hL : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ _n ∈ A, Real.log ((3 * N : ℕ) : ℝ) := sum_le_sum fun n _ => (genuine_bounds hL w n).2
    _ = Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := by simp [mul_comm]
    _ ≤ D * (C * (N : ℝ) / ((d : ℝ) * D ^ 2)) :=
      mul_le_mul (scale_log_ge_block_log N) hCard (by positivity) hD.le
    _ = _ := by
      change D * (C * (N : ℝ) / ((d : ℝ) * D ^ 2)) = C * (N : ℝ) / ((d : ℝ) * D)
      field_simp [hdp.ne', hD.ne']


end ChenRightWindowLogTwo.LocalMass

namespace ChenRightWindowLogTwo.LocalHits

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open ChenRightWindowLogTwo ChenRightWindowLogTwo.Progressions ChenPrescribedProgressions
open scoped BigOperators Classical Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.physical_presieve_mod
  ChenPrescribedProgressions.model_pair_lower_mod ChenPrescribedProgressions.square_density_mod
  ChenPrescribedProgressions.small_cut_mod_bound ChenPrescribedProgressions.coprime_of_prod
  ChenPrescribedProgressions.density_nonneg ChenPrescribedProgressions.debit_pair_mod
  ChenPrescribedProgressions.ind_nonneg ChenPrescribedProgressions.errorWeight_nonneg
  ChenPrescribedProgressions.tendsto_triple_nat
  ChenPrescribedProgressions.affine_admissible ChenPrescribedProgressions.admissible
  ChenPrescribedProgressions.pair_margin_mod ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.lower_sieve_pair_asym ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.fourier_mask from Conjectures.Goldbach.ChenPrescribedProgressions


private def LocalLogarithmicBlock (κ c J G e : ℝ) (N : ℕ) : Prop :=
    ∃ ν m u v : ℕ → ℝ,
      (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
      (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
      (∀ n, m n + u n - v n ≤ ν n) ∧
      (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
      (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
      (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
      (∀ d a : ℕ, 0 < d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → a < d → d.primeFactors.card ≤ 4 →
        (∑ n ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask d a ν n) ≤ G * (N : ℝ) / ((d : ℝ) * scaleLog N)) ∧
      ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 → T % d = (a + b) % d →
        c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
            (J * scaleLog N) ^ 4 +
          pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
          pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤ pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m)

set_option maxHeartbeats 800000 in
private theorem local_masked_logarithmic_block :
    ∃ κ c J G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, LocalLogarithmicBlock κ c J G e N := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨C₀, D, hC₀, hphys⟩ := ChenPrescribedProgressions.physical_presieve_mod 2
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let b := D + 3
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ (show 0 < 2 * C₀ by positivity) hA hj b s D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s
  let G := 5 * C ^ 3
  let a₀ := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a₀ := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left ..
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (q : ℝ) ^ s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k, hk, hk', hrows⟩ := fourier_rows (q := q) (b := b) (η := η) (τ := τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by
    unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier (q := q) (b := b) (η := η) (τ := τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenRightWindowLogTwo.Density.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := ChenRightWindowLogTwo.LocalMass.genuine_residue_mass hα 4
  refine ⟨v, a₀ ^ 2 / 128, J, G₁, hv, hv', by positivity, hJ, hG₁, ?_⟩
  intro e he
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, ChenPrescribedProgressions.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    ChenPrescribedProgressions.tendsto_triple_nat.eventually hphys, ChenPrescribedProgressions.model_pair_lower_mod,
    ChenPrescribedProgressions.tendsto_triple_nat.eventually (ChenPrescribedProgressions.square_density_mod hε),
    ChenPrescribedProgressions.small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ), hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hcutm hN mass
  let B := 3 * N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1 < B := by dsimp only [B]; omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have hBplus : 2 * N + 2 ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a₀ * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let gm := fun n => m * roughWeight (2 * N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n - blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (rough_weight_bounds ..).1, ?_⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuine_bounds hL w n).1.trans_eq (show ν n = genuine B w n from ite_eq_left hn).symm
      · change 0 ≤ onBlock N (genuine B w) n; rw [onBlock, ite_eq_right hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · rw [show debit' n = debit B z w b q C δ n from ite_eq_left hn]
        unfold debit squares
        exact add_nonneg (mul_nonneg (by positivity) (ChenPrescribedProgressions.errorWeight_nonneg hδ ..)) (mul_nonneg hL (ChenPrescribedProgressions.ind_nonneg _))
      · change 0 ≤ onBlock N (debit B z w b q C δ) n; rw [onBlock, ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n ≠ 0 := by
      intro h; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, h', h]
    exact ⟨(genuine_support hg).1, (genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n = 0 := ite_eq_right hn
    have hgm : roughWeight (2 * N) w n = 0 := (rough_on_block N w n).trans (ite_eq_right hn)
    exact ⟨ite_eq_right hn, hν, by dsimp only [gm]; rw [hgm, mul_zero]⟩
  · intro n hn
    change |onBlock N _ n| ≤ _ ∧ _
    rw [onBlock, ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ L
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · intro d a hd hdN ha hPrimes
    calc
      _ = ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % d = a), genuine B w n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n hn
        simp only [ChenPrescribedProgressions.mask, ν, onBlock, ite_eq_left hn]
        rfl
      _ ≤ _ := mass w d a hw sm.cutoff sm.small_log hd hdN ha hPrimes
  · intro d a b' T hd hdN ha' hb' hcop hlow hhigh hT hTd
    obtain ⟨hca, hca2, hcb, hcb2⟩ := ChenPrescribedProgressions.coprime_of_prod hcop
    have hdB32 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) :=
      hdN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by norm_num))
    have hdB4 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      hdB32.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
    have hdz : d ≤ z := Nat.cast_le.mp ((hdB32.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16))).trans sb.z_min)
    obtain ⟨hcut2N, hcutB⟩ := hcutm d hd hdN
    let Vd := density (affineForbidden (forbidden T) a d) w
    have hV : 0 ≤ Vd := ChenPrescribedProgressions.density_nonneg _ _ (fun p hp => (ChenPrescribedProgressions.affine_admissible (forbidden T) a d (ChenPrescribedProgressions.admissible hT) p hp).2)
    have hmodel := hm₀ d a b' T w m hd hdN ha' hb' hcop hcut2N hlow hhigh hT hTd
    have hdebita := hb₀ d a T w b q ((partners B T w).filter (fun n => Nat.mod n d = a)) α δ
      hd hdB4 hca hca2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hdebitb := hb₀ d b' T w b q ((partners B T w).filter (fun n => Nat.mod n d = b')) α δ
      hd hdB4 hcb hcb2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hsquare := hs₀ d a T z w hd hdB32 hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := ChenPrescribedProgressions.pair_margin_mod (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      (d := d) (a := a) (b' := b') C C₀ G a₀ δ α m
      hBplus hBN hz hd hdz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebita hdebitb hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ density (forbidden T) w at hden
    have hden' : 1 / (J * scaleLog N) ^ 4 ≤ Vd :=
      hden.trans (ChenPrescribedProgressions.density_le_affine (forbidden T) a d w (fun p hp => (ChenPrescribedProgressions.admissible hT p hp).2))
    have hgain : a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4 ≤
        a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hden'
          (show 0 ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) by positivity)
    linarith only [hgain, hmargin]

set_option maxHeartbeats 800000 in
private theorem right_chens_log_two_local_finite {N d a : ℕ} {κ c J G e : ℝ}
    (hData : LocalLogarithmicBlock κ c J G e N) (hc : 0 < c) (hJPos : 0 < J) (hG : 0 < G)
    (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d) (ha6 : a % 6 = 5)
    (hcop : (a * (a + 2)).Coprime d) (hPrimes : d.primeFactors.card ≤ 4)
    (hN : 8 * d ≤ N) (hLogN : 1 ≤ Real.log (N : ℝ))
    (hModN : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ))
    (hErrorsN : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e))
    (hSmall : scaleLog N ^ 2 ≤ c / (3 * (d : ℝ) * J ^ 4) * (N : ℝ) ^ e) :
    (c / (96 * J ^ 4 * G)) * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤
      ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨ν, m, u, v, hPos, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hData
  let S := ChenRightWindowLogTwo.Progressions.upperBand N d a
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
    have hDLe : D ≤ 3 * L := ChenRightWindowLogTwo.scale_log_le_three_block_log hL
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
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) := ChenRightWindowLogTwo.Progressions.upperBand_size hd hN
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hHi := (ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT).2.1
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
  have hErr₁ := ChenRightWindowLogTwo.Progressions.masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := ChenRightWindowLogTwo.Progressions.masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hQuarter₁ := ChenRightWindowLogTwo.Progressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₁ hErr₁
  have hQuarter₂ := ChenRightWindowLogTwo.Progressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₂ hErr₂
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
    obtain ⟨hFirst, hLast, hRem⟩ := ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT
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
  have hQuarter : (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hModN.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hNPos) (by norm_num))
  have hMassRow : (∑ n ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask d a ν n) ≤
      (G / (d : ℝ)) * (N : ℝ) / D := by
    calc
      _ ≤ G * (N : ℝ) / ((d : ℝ) * scaleLog N) := hMass d a hd hQuarter ha hPrimes
      _ = _ := by rw [div_mul_eq_mul_div, div_div]
  have hUpper := ChenRightWindowLogTwo.Progressions.sum_convolution_le_right_class N d a S
    (fun T hT => (ChenRightWindowLogTwo.Progressions.upperBand_geometry hd hN hT).1) (ChenPrescribedProgressions.mask d a ν) hMask₀
    (fun n hn => by simp [ChenPrescribedProgressions.mask, (hOut n hn).2.1]) hMaskChen
    (fun n => (hMaskLe n).trans (hWeight n)) hMassRow
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (G / (d : ℝ)) * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / (16 * (d : ℝ)) := by
      dsimp only [H, b, D]
      field_simp [hdR.ne', (scale_log_pos N).ne', hJPos.ne', hG.ne']
      ring
    _ ≤ 2 * (G / (d : ℝ)) * (N : ℝ) * ((rightClassChens N d a).card : ℝ) := hMainLo.trans hUpper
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
theorem right_chens_log_two_uniform_local :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (N : ℝ) ^ θ →
        a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → d.primeFactors.card ≤ 4 →
        C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤ ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨κ, c, J, G, hκ, _, hc, hJ, hG, hBlock⟩ := local_masked_logarithmic_block
  change ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, LocalLogarithmicBlock κ c J G e N at hBlock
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
  intro d a hd h6d hdN ha ha6 hcop hPrimes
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
  exact right_chens_log_two_local_finite hData hc hJPos hG hd h6d ha ha6 hcop hPrimes
    hSizeD hLogN hModD hErrorD hSmallD


open ChenRightWindowLogTwo.Fixed ChenRightWindowLogTwo.Targets

/-- Uniform in all indicated moduli, admissible left residues and bounded true right endpoints. -/
theorem bounded_shifts_of_uniform_left_local {θ C : ℝ} (hθ : θ ≤ 1 / 4) (hC : 0 < C) (X₀ : ℕ)
    (hleft : ∀ X ≥ X₀, ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → d.primeFactors.card ≤ 4 →
      C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤ ((rightClassChens X d a).card : ℝ)) (B : ℕ) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁, ∀ d a q : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → d.primeFactors.card ≤ 4 → q ≤ B → q % 6 = 5 →
      IsChen q → IsChen (q + 6) →
      (C / 2) * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 1, ChenRightWindowLogTwo.Uniform.eventually_absorb C hC B] with X hX hXpos hMargin
  intro d a q hd h6d hdX ha ha6 hcop hPrimes hB hq6 hq hq'
  have hXone : 1 ≤ (X : ℝ) := by exact_mod_cast hXpos
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hPow : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_left hdR.le (Nat.one_le_cast.mpr hd : (1 : ℝ) ≤ d)
  have hCap := (hMargin d hd (hdX.trans (Real.rpow_le_rpow_of_exponent_le hXone hθ))).trans
    (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hdR (sq_pos_of_pos (scale_log_pos X))) (mul_le_mul_of_nonneg_right hPow (sq_nonneg _)))
  have hCount := hleft X hX d a hd h6d hdX ha ha6 hcop hPrimes
  have hTail : ((rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenRightWindowLogTwo.Fixed.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hBR : (q : ℝ) ≤ B := by exact_mod_cast hB
  rw [show (C / 2) * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) =
      (C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hCap, hCount, hTail, hBR]

/-- A single positive power range and constant apply to every admissible class
and every right endpoint up to the fixed bound B. -/
theorem genuine_covered_rows_local (B : ℕ) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → d.primeFactors.card ≤ 4 → q ≤ B → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      K * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθupper, hC, X₀, hleft⟩ := right_chens_log_two_uniform_local
  obtain ⟨X₁, hbound⟩ := bounded_shifts_of_uniform_left_local (by linarith : θ ≤ 1 / 4) hC X₀ hleft B
  exact ⟨θ, C / 2, hθ, hθupper, half_pos hC, X₁, hbound⟩

/-- Every eligible class with at most two distinct prime divisors of its modulus above three
contains many actual targets throughout a uniform power range. The chosen q depends only on
the modulus and class and is fixed before the scale X is selected. -/
theorem positive_in_every_two_prime_class_local :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      ∃ q ∈ ChenRightWindowLogTwo.Cover.endpoints, IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ) ^ θ →
        C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
          ((fixedRightHits X d (n % d) q).card : ℝ) := by
  obtain ⟨θ, K, hθ, _, hK, X₁, hbound⟩ := genuine_covered_rows_local 107
  have ht : 0 < θ / 2 := half_pos hθ
  have hGrow := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₂, hthreshold⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop 6)
  refine ⟨θ / 2, K / 6, ht, by positivity, max (max X₁ X₂) 1, ?_⟩
  intro d n hd hn hcard
  let D := d.lcm 6
  have hdD : d ∣ D := Nat.dvd_lcm_left d 6
  have h6D : 6 ∣ D := Nat.dvd_lcm_right d 6
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hcardD := (card_le_card (ChenRightWindowLogTwo.Uniform.prime_support_lcm_six d hd)).trans hcard
  obtain ⟨q, hqSet, hq, hq6, a, ha, hres, hacop⟩ :=
    ChenRightWindowLogTwo.Cover.choose_target_residue (d := D) hD hn hcardD
  have haq : a + q ≡ n [MOD D] := hres
  have haSix : a % 6 = 5 := by
    have he := haq.of_dvd h6D
    change (a + q) % 6 = n % 6 at he
    omega
  refine ⟨q, hqSet, hq.1, hq.2, ?_⟩
  intro X hX hdX
  have hX₁ : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX
  have hX₂ : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by have := (le_max_right (max X₁ X₂) 1).trans hX; omega)
  have hmod : (D : ℝ) ≤ 6 * d := by
    have ht' := Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0 < 6)) (Nat.lcm_dvd_mul d 6)
    dsimp [D]
    exact_mod_cast (show d.lcm 6 ≤ 6 * d by simpa only [Nat.mul_comm] using ht')
  have hBig : (6 : ℝ) ≤ (X : ℝ) ^ (θ / 2) := hthreshold X hX₂
  have hdRange : (D : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ 6 * (d : ℝ) := hmod
      _ ≤ (X : ℝ) ^ (θ / 2) * (X : ℝ) ^ (θ / 2) :=
        mul_le_mul hBig hdX (Nat.cast_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [← Real.rpow_add hXp, show θ / 2 + θ / 2 = θ by ring]
  have hCount := hbound X hX₁ D a q hD h6D hdRange ha haSix hacop
    (ChenRightWindowLogTwo.LocalMass.prime_factors_card_le_four hcardD) (ChenRightWindowLogTwo.Cover.endpoints_bound hqSet) hq6 hq.1 hq.2
  rw [hres] at hCount
  have hsub : fixedRightHits X D (n % D) q ⊆ fixedRightHits X d (n % d) q := by
    intro z hz
    obtain ⟨hZ, hZr, hrest⟩ := mem_filter.mp hz
    have he : z ≡ n [MOD D] := hZr
    exact mem_filter.mpr ⟨hZ, he.of_dvd hdD, hrest⟩
  have hdb : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hden := mul_le_mul_of_nonneg_right hmod (sq_nonneg (scaleLog X))
  calc
    _ = K * (X : ℝ) / ((6 * (d : ℝ)) * scaleLog X ^ 2) := by
      field_simp [hdb.ne', (scale_log_pos X).ne']
    _ ≤ K * (X : ℝ) / ((D : ℝ) * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hDb (sq_pos_of_pos (scale_log_pos X))) hden
    _ ≤ _ := hCount.trans (Nat.cast_le.mpr (card_le_card hsub))


/-- The frozen target class in the original physical window. -/
def targetClass (X d r : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ n % d = r)

noncomputable def failedClass (X d r : ℕ) : Finset ℕ :=
  (targetClass X d r).filter (fun n => ¬ HasRepresentation n)

/-- A uniform lower bound for the number removed from the full local failed count. -/
theorem failures_in_every_two_prime_class :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d n : ℕ,
      0 < d → n % 6 = 4 → (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      (d : ℝ) ≤ (X : ℝ) ^ θ →
      ((failedClass X d (n % d)).card : ℝ) ≤
        ((targetClass X d (n % d)).card : ℝ) - C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) := by
  obtain ⟨θ, C, hθ, hC, X₀, hRows⟩ := positive_in_every_two_prime_class_local
  refine ⟨θ, C, hθ, hC, X₀, ?_⟩
  intro X hX d n hd hn hPrimes hdPower
  obtain ⟨q, _, _, _, hCount⟩ := hRows d n hd hn hPrimes
  let T := targetClass X d (n % d)
  let G := T.filter HasRepresentation
  have hSub : fixedRightHits X d (n % d) q ⊆ G := by
    intro z hz
    obtain ⟨hI, hRes, hSix, _⟩ := mem_filter.mp hz
    obtain ⟨p, hp, _, hpChen, hqChen, hqSix⟩ := ChenRightWindowLogTwo.Fixed.hit_gives_frozen_witness hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI, hSix, hRes⟩,
      ⟨p, hp, hpChen, hqChen, hqSix⟩⟩
  have hG := (hCount X hX hdPower).trans (Nat.cast_le.mpr (card_le_card hSub))
  have hPart : (G.card : ℝ) + ((failedClass X d (n % d)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) HasRepresentation
  linarith only [hG, hPart]


end ChenRightWindowLogTwo.LocalHits

namespace ChenRightWindowLogTwo.TrillionPair

open Mathlib.Tactic.Primality (lucasCheck prime_of_lucasCheck)

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ)

private def rows : List Row :=
  [ (3, 2, [(2, 1)])
  , (5, 2, [(2, 2)])
  , (7, 3, [(2, 1), (3, 1)])
  , (11, 2, [(2, 1), (5, 1)])
  , (13, 2, [(2, 2), (3, 1)])
  , (17, 3, [(2, 4)])
  , (19, 2, [(2, 1), (3, 2)])
  , (29, 2, [(2, 2), (7, 1)])
  , (37, 2, [(2, 2), (3, 2)])
  , (43, 3, [(2, 1), (3, 1), (7, 1)])
  , (59, 2, [(2, 1), (29, 1)])
  , (71, 7, [(2, 1), (5, 1), (7, 1)])
  , (101, 2, [(2, 2), (5, 2)])
  , (163, 2, [(2, 1), (3, 4)])
  , (197, 2, [(2, 2), (7, 2)])
  , (233, 3, [(2, 3), (29, 1)])
  , (467, 2, [(2, 1), (233, 1)])
  , (607, 3, [(2, 1), (3, 1), (101, 1)])
  , (709, 2, [(2, 2), (3, 1), (59, 1)])
  , (2699, 2, [(2, 1), (19, 1), (71, 1)])
  , (5399, 7, [(2, 1), (2699, 1)])
  , (88651, 3, [(2, 1), (3, 2), (5, 2), (197, 1)])
  , (94693, 5, [(2, 2), (3, 1), (13, 1), (607, 1)])
  , (187441, 13, [(2, 4), (3, 1), (5, 1), (11, 1), (71, 1)])
  , (1124647, 3, [(2, 1), (3, 1), (187441, 1)])
  , (166666687283, 2, [(2, 1), (163, 1), (5399, 1), (94693, 1)])
  , (1000000123691, 2, [(2, 1), (5, 1), (37, 1), (43, 1), (709, 1), (88651, 1)])
  , (1000000123693, 2, [(2, 2), (3, 1), (163, 1), (5399, 1), (94693, 1)])
  , (1000000123697, 3, [(2, 4), (7, 1), (17, 1), (467, 1), (1124647, 1)])
  , (1000000123699, 2, [(2, 1), (3, 1), (166666687283, 1)]) ]

private def check (row : Row) : Bool :=
  lucasCheck row.1 row.2.1 row.2.2 &&
    row.2.2.all (fun f =>
      decide (f.1 < row.1) && (f.1 == 2 || rows.any (fun child => child.1 == f.1)))

private theorem rows_checked : rows.all check = true := by decide +kernel

private theorem prime_of_row (p : ℕ) :
    ∀ row ∈ rows, row.1 = p → p.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro row hrow hvalue
    have h := List.all_eq_true.mp rows_checked row hrow
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨hLucas, hFactors⟩ := h
    rw [← hvalue]
    refine prime_of_lucasCheck ?_ hLucas
    intro f hf
    have hFactor := List.all_eq_true.mp hFactors f hf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hFactor
    obtain ⟨hLess, hChild⟩ := hFactor
    have hlt : f.1 < p := by simpa only [hvalue] using (of_decide_eq_true hLess)
    rcases hChild with htwo | hsome
    · simpa only [beq_iff_eq.mp htwo] using Nat.prime_two
    · obtain ⟨child, hmem, heq⟩ := List.any_eq_true.mp hsome
      exact ih f.1 hlt child hmem (beq_iff_eq.mp heq)

private theorem prime_of_node (p : ℕ) (h : (rows.any (fun row => row.1 == p)) = true) :
    p.Prime := by
  obtain ⟨row, hrow, heq⟩ := List.any_eq_true.mp h
  exact prime_of_row p row hrow (beq_iff_eq.mp heq)

theorem four_primes :
    Nat.Prime 1000000123691 ∧ Nat.Prime 1000000123693 ∧
      Nat.Prime 1000000123697 ∧ Nat.Prime 1000000123699 :=
  ⟨prime_of_node 1000000123691 (by decide),
    prime_of_node 1000000123693 (by decide),
    prime_of_node 1000000123697 (by decide),
    prime_of_node 1000000123699 (by decide)⟩

end ChenRightWindowLogTwo.TrillionPair

namespace ChenRightWindowLogTwo.Least

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open scoped Classical Topology

def WitnessAt (n q : ℕ) : Prop :=
  ∃ p : ℕ, p + q = n ∧ IsChen p ∧ IsChen q ∧ IsChen (q + 6)

noncomputable def leastHits (X q : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ WitnessAt n q ∧
    ∀ s < q, ¬ WitnessAt n s)

/-- The congruence n = q-1 modulo q! makes any smaller candidate left summand composite. -/
theorem no_smaller_right {n q : ℕ} (hN : 2 * q < n) (hn : n % 6 = 4) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD q.factorial]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hs₂ : s ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 8) hsSix.1
  have hs₃ : s ≠ 3 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hsSix.1
  have hsBig : 3 < s := by have := hsChen.1.two_le; omega
  have hpBig : q < p := by omega
  have hsMod := (ChenRightWindowLogTwo.prime_pair_mod_six hsum hn hp.1 hsChen.1 (by omega) hsBig).2
  let k := q - 1 - s
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkRange : k ≤ q := by dsimp [k]; omega
  have hkDiv : k ∣ q.factorial := Nat.dvd_factorial (by omega) hkRange
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  have he : p + s ≡ k + s [MOD k] := by rw [hsum, hkSum]; exact hrow.of_dvd hkDiv
  have hpZero := (Nat.ModEq.add_right_cancel' s he).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k))
  have hd := Nat.modEq_zero_iff_dvd.mp hpZero
  exact Nat.not_prime_of_dvd_of_lt hd hk (by omega) hp.1

private theorem fixed_class_count {q d a : ℕ} (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d)
    (ha6 : a % 6 = 5) (hcop : (a * (a + 2)).Coprime d)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hq' : IsChen (q + 6)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, K, ht, _, hK, X₁, hCount⟩ := ChenRightWindowLogTwo.Uniform.genuine_covered_rows q
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨K / (25 * (d : ℝ) ^ 2), by positivity, eventually_atTop.mp ?_⟩
  have hPower := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop 1, hPower.eventually_ge_atTop (d : ℝ),
    hLog.eventually_ge_atTop 1] with X hX hOne hdX hLX
  change 1 ≤ Real.log (X : ℝ) at hLX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hOne
  have hLpos := zero_lt_one.trans_le hLX
  have hLogBound : scaleLog X ≤ 5 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (show 0 < 3 * (X : ℝ) + 1 by positivity)
      (show 3 * (X : ℝ) + 1 ≤ 4 * (X : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    unfold scaleLog
    push_cast
    linarith only [h, hLX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hSq := pow_le_pow_left₀ (scale_log_pos X).le hLogBound 2
  calc
    _ = K * (X : ℝ) / ((d : ℝ) ^ 2 * (5 * Real.log (X : ℝ)) ^ 2) := by
      field_simp [hdR.ne', hLpos.ne']
      ring
    _ ≤ K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hdR) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
    _ ≤ _ := hCount X hX d a q hd h6d hdX ha ha6 hcop (le_refl _) hq6 hq hq'

/-- For a given true right pair the lower bound holds in every sufficiently large original
window, even when only targets having q as their very least right summand are counted. -/
theorem least_right_log_sq {q : ℕ} (hqMod : q % 6 = 5) (hq : IsChen q) (hqSix : IsChen (q + 6)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((leastHits X q).card : ℝ) := by
  let D := q.factorial
  let a := D - 1
  have hD : 0 < D := Nat.factorial_pos q
  have hqD : q ≤ D := Nat.self_le_factorial q
  have h6D : 6 ∣ D := Nat.factorial_dvd_factorial (show 3 ≤ q by omega)
  have ha6 : a % 6 = 5 := by dsimp [a]; have := Nat.mod_eq_zero_of_dvd h6D; omega
  have hcop : (a * (a + 2)).Coprime D := by
    have hfirst : a.Coprime (a + 1) := by simp
    have hNext : a + 1 = D := by dsimp [a]; omega
    have hsecond : (D + 1).Coprime D := by simp
    rw [hNext] at hfirst
    rw [Nat.coprime_mul_iff_left, show a + 2 = D + 1 by omega]
    exact ⟨hfirst, hsecond⟩
  have hrow : (a + q) % D = (q - 1) % D := by
    rw [show a + q = q - 1 + D by dsimp [a]; omega]
    simp
  have ha : a < D := by dsimp [a]; omega
  obtain ⟨c, hc, X₀, hcount⟩ := fixed_class_count hD h6D ha ha6 hcop hqMod hq hqSix
  rw [hrow] at hcount
  refine ⟨c, hc, max X₀ (2 * q), ?_⟩
  intro X hX
  have hLarge := (le_max_right X₀ (2 * q)).trans hX
  have hsub : fixedRightHits X D ((q - 1) % D) q ⊆ leastHits X q := by
    intro n hn
    obtain ⟨hwin, hnD, h6, hwitness⟩ := mem_filter.mp hn
    have hl := (mem_Icc.mp hwin).1
    have hCong : n ≡ q - 1 [MOD q.factorial] := hnD
    exact mem_filter.mpr ⟨hwin, h6, hwitness, no_smaller_right (by omega) h6 hqMod hCong⟩
  exact (hcount X ((le_max_left _ _).trans hX)).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- Different least right endpoints give disjoint families of targets. -/
theorem least_hits_disjoint {X q s : ℕ} (hs : q ≠ s) : Disjoint (leastHits X q) (leastHits X s) := by
  apply Finset.disjoint_left.mpr
  intro n hq hsr
  obtain ⟨_, _, hqw, hqMin⟩ := mem_filter.mp hq
  obtain ⟨_, _, hsw, hsMin⟩ := mem_filter.mp hsr
  rcases lt_or_gt_of_ne hs with h | h
  · exact hsMin q h hqw
  · exact hqMin s h hsw

/-- In every sufficiently large original window, many targets have this particular
trillion-scale right endpoint as the least right endpoint of any genuine representation. -/
theorem trillion_minimum :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((leastHits X 1000000123691).card : ℝ) := by
  obtain ⟨h₀, h₂, h₆, h₈⟩ := ChenRightWindowLogTwo.TrillionPair.four_primes
  have of_primes {p : ℕ} (hp : p.Prime) (hp₂ : (p + 2).Prime) : IsChen p := by
    refine ⟨hp, ?_⟩
    rw [Nat.primeFactorsList_prime hp₂]
    simp
  exact least_right_log_sq (by decide) (of_primes h₀ h₂) (of_primes h₆ h₈)

theorem hits_require_more_than_a_trillion :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
          WitnessAt n 1000000123691 ∧ ∀ s ≤ 1000000000000, ¬ WitnessAt n s)).card : ℝ) := by
  obtain ⟨c, hc, X₀, h⟩ := trillion_minimum
  refine ⟨c, hc, X₀, fun X hX => (h X hX).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro n hn
  obtain ⟨hWin, h6, hPair, hFirst⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hWin, h6, hPair, fun s hs => hFirst s (by omega)⟩

end ChenRightWindowLogTwo.Least

namespace ChenRightWindowLogTwo.GrowingShift

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open scoped Classical Topology

private theorem shift_margin (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) →
      2 * (d : ℝ) ≤ C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hC)] with X hX hsmall
  intro d hd hdx
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdCube : (d : ℝ) ^ 3 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hdR.le hdx _
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hsquare : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hx]; norm_num
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hdR) (sq_pos_of_pos (scale_log_pos X)))).mpr
  have hprod := mul_le_mul hdCube hsmall (sq_nonneg _) (Real.rpow_nonneg hx.le _)
  calc
    _ = 2 * ((d : ℝ) ^ 3 * scaleLog X ^ 2) := by ring
    _ ≤ 2 * ((X : ℝ) ^ (1 / 2 : ℝ) * (C / 2 * (X : ℝ) ^ (1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by rw [mul_left_comm ((X : ℝ) ^ (1 / 2 : ℝ)), hsquare]; ring

/-- All constants, including the lower scale, are uniform in the genuine right endpoint q. -/
theorem growing_right_hits :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → q ≤ d → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, K, ht, htCap, hK, X₁, hLeft⟩ := ChenRightWindowLogTwo.UniformLeft.right_chens_log_two_uniform
  refine ⟨θ, K / 2, ht, htCap, half_pos hK, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop 1, shift_margin K hK] with X hX hOne hmargin
  intro d a q hd h6d hdx ha ha6 hc hqd hq6 hq hq'
  have hOneR : 1 ≤ (X : ℝ) := by exact_mod_cast hOne
  have hm := hmargin d hd (hdx.trans (Real.rpow_le_rpow_of_exponent_le hOneR (by linarith : θ ≤ 1 / 6)))
  have hstart := hLeft X hX d a hd h6d hdx ha ha6 hc
  have htail : ((Progressions.rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenRightWindowLogTwo.Fixed.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hqR := (Nat.cast_le (α := ℝ)).mpr hqd
  rw [show (K / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) =
      (K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hm, hstart, htail, hqR]

end ChenRightWindowLogTwo.GrowingShift

namespace ChenRightWindowLogTwo.LeastPrimorial

open Finset ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open ChenRightWindowLogTwo.Least
open scoped Classical

/-- A primorial residue excludes every smaller right endpoint. -/
theorem no_smaller_right_primorial {n q : ℕ} (hN : q ≤ n) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD primorial q]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hNear₁ : s + 1 ≠ q := by
    intro he
    have hDvd : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h <;> omega
  have hNear₂ : s + 2 ≠ q := by
    intro he
    have hDvd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h
    · omega
    · have hNine : s + 6 = 9 := by omega
      exact (by decide : ¬ Nat.Prime 9) (hNine ▸ hsSix.1)
  let k := q - 1 - s
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkq : k ≤ q := by dsimp [k]; omega
  have hkp : k < p := by dsimp [k]; omega
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  let ell := k.minFac
  have hEll : ell.Prime := Nat.minFac_prime (by omega)
  have hEllk : ell ≤ k := Nat.minFac_le (by omega)
  have hEllDvd : ell ∣ primorial q := hEll.dvd_primorial_iff.mpr (hEllk.trans hkq)
  have hCong : p + s ≡ k + s [MOD ell] := by
    rw [hsum, hkSum]
    exact hrow.of_dvd hEllDvd
  have hKZero : k ≡ 0 [MOD ell] := Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd k)
  have hPZero := (Nat.ModEq.add_right_cancel' s hCong).trans hKZero
  exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hPZero)
    hEll.two_le (hEllk.trans_lt hkp) hp.1

/-- The growing-row bound gives a least-right-endpoint bound throughout the
entire range where the primorial fits inside the available moduli. -/
theorem least_right_primorial :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (primorial q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((primorial q : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := ChenRightWindowLogTwo.GrowingShift.growing_right_hits
  refine ⟨θ, C, hθ, hθ', hC, max T 1, ?_⟩
  intro X hX q hRange hqMod hq hqSix
  let D := primorial q
  let a := D - 1
  have hD : 0 < D := primorial_pos q
  have hqD : q ≤ D := Nat.le_of_dvd hD hq.1.dvd_primorial
  have h6D : 6 ∣ D := by
    have h2 := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ q by omega)
    have h3 := Nat.prime_three.dvd_primorial_iff.mpr (show 3 ≤ q by omega)
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have ha : a < D := by dsimp [a]; omega
  have haMod : a % 6 = 5 := by
    dsimp [a]
    have := Nat.mod_eq_zero_of_dvd h6D
    omega
  have haCop : (a * (a + 2)).Coprime D := by
    have hfirst : a.Coprime (a + 1) := by simp
    have hNext : a + 1 = D := by dsimp [a]; omega
    have hsecond : (D + 1).Coprime D := by simp
    rw [hNext] at hfirst
    rw [Nat.coprime_mul_iff_left, show a + 2 = D + 1 by omega]
    exact ⟨hfirst, hsecond⟩
  have haRow : (a + q) % D = (q - 1) % D := by
    rw [show a + q = q - 1 + D by dsimp [a]; omega]
    simp
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_right T 1).trans hX
  have hDle : (D : ℝ) ≤ X := hRange.trans
    ((Real.rpow_le_rpow_of_exponent_le hXR (hθ'.trans (by norm_num))).trans_eq (Real.rpow_one _))
  have hqX : q ≤ X := hqD.trans (Nat.cast_le.mp hDle)
  have hsub : fixedRightHits X D ((a + q) % D) q ⊆ leastHits X q := by
    intro n hn
    obtain ⟨hwin, hnD, hmod, hrep⟩ := mem_filter.mp hn
    have hLower := (mem_Icc.mp hwin).1
    have hCong : n ≡ q - 1 [MOD primorial q] := (show n % D = (a + q) % D from hnD).trans haRow
    exact mem_filter.mpr ⟨hwin, hmod, hrep, no_smaller_right_primorial (by omega) hqMod hCong⟩
  exact (hcount X ((le_max_left T 1).trans hX) D a q hD h6D hRange ha haMod
    haCop hqD hqMod hq hqSix).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- A single logarithmic range and a single count constant work for all the
genuine right pairs in the range. -/
theorem least_right_logarithmic_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ c * Real.log (X : ℝ) → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      C * (X : ℝ) / ((16 : ℝ) ^ q * scaleLog X ^ 2) ≤ ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, _, hC, T, hcount⟩ := least_right_primorial
  let c := θ / Real.log 4
  have hLog₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c, C, div_pos hθ hLog₄, hC, max T 1, ?_⟩
  intro X hX q hqRange hqMod hq hqSix
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hD4 : (primorial q : ℝ) ≤ (4 : ℝ) ^ q := by
    exact_mod_cast primorial_le_four_pow q
  have hEq : (4 : ℝ) ^ (c * Real.log (X : ℝ)) = (X : ℝ) ^ θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hx]
    congr 1
    dsimp [c]
    field_simp [hLog₄.ne']
  have hRange : (primorial q : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ (4 : ℝ) ^ q := hD4
      _ = (4 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (4 : ℝ) ^ (c * Real.log (X : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hqRange
      _ = _ := hEq
  have hSq : (primorial q : ℝ) ^ 2 ≤ (16 : ℝ) ^ q := by
    calc
      _ ≤ ((4 : ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD4 2
      _ = _ := by rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
  have hD : 0 < (primorial q : ℝ) := Nat.cast_pos.mpr (primorial_pos q)
  calc
    _ ≤ C * (X : ℝ) / ((primorial q : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_right hSq (sq_nonneg _))
    _ ≤ _ := hcount X ((le_max_left T 1).trans hX) q hRange hqMod hq hqSix

end ChenRightWindowLogTwo.LeastPrimorial

namespace ChenRightWindowLogTwo.LeastSparse

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open ChenRightWindowLogTwo.Least
open scoped Classical Topology

noncomputable def smallerEndpoints (q : ℕ) : Finset ℕ :=
  (range q).filter fun s => IsChen s ∧ IsChen (s + 6)

noncomputable def sparseModulus (q : ℕ) : ℕ :=
  6 * q * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac

private theorem difference_ge_two {s q : ℕ} (hq : q % 6 = 5)
    (hs : s ∈ smallerEndpoints q) : 2 ≤ q - 1 - s := by
  obtain ⟨hsRange, hsChen, hsSix⟩ := mem_filter.mp hs
  have hslt := mem_range.mp hsRange
  have hNear₁ : s + 1 ≠ q := by
    intro he
    have hDvd : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h <;> omega
  have hNear₂ : s + 2 ≠ q := by
    intro he
    have hDvd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h
    · omega
    · have hNine : s + 6 = 9 := by omega
      exact (by decide : ¬ Nat.Prime 9) (hNine ▸ hsSix.1)
  omega

theorem sparseModulus_pos {q : ℕ} (hq : 0 < q) : 0 < sparseModulus q :=
  Nat.mul_pos (Nat.mul_pos (by decide) hq) (prod_pos fun s _ => Nat.minFac_pos _)

theorem six_dvd_sparseModulus (q : ℕ) : 6 ∣ sparseModulus q := by
  refine ⟨q * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac, ?_⟩
  exact Nat.mul_assoc _ _ _

theorem le_sparseModulus {q : ℕ} (hq : 0 < q) : q ≤ sparseModulus q := by
  apply Nat.le_of_dvd (sparseModulus_pos hq)
  refine ⟨6 * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac, ?_⟩
  unfold sparseModulus
  rw [Nat.mul_comm 6 q, Nat.mul_assoc]

/-- The modulus grows with the number of genuine earlier endpoints. -/
theorem sparseModulus_le (q : ℕ) (hq : q % 6 = 5) :
    sparseModulus q ≤ 6 * q ^ (1 + (smallerEndpoints q).card) := by
  have hProd : (∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac) ≤
      ∏ _s ∈ smallerEndpoints q, q := by
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro s hs
    have hk := difference_ge_two hq hs
    exact (Nat.minFac_le (by omega)).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  unfold sparseModulus
  calc
    _ ≤ (6 * q) * (∏ _s ∈ smallerEndpoints q, q) := Nat.mul_le_mul_left _ hProd
    _ = _ := by rw [prod_const, pow_add, pow_one, Nat.mul_assoc]

/-- The sparse modulus excludes every genuine smaller endpoint in the indicated row. -/
theorem no_smaller_right_sparse {n q : ℕ} (hN : q ≤ n) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD sparseModulus q]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hsMem : s ∈ smallerEndpoints q := mem_filter.mpr ⟨mem_range.mpr hs, hsChen, hsSix⟩
  let k := q - 1 - s
  have hk : 2 ≤ k := difference_ge_two hq hsMem
  have hkp : k < p := by dsimp [k]; omega
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  let ell := k.minFac
  have hEll : ell.Prime := Nat.minFac_prime (by omega)
  have hEllk : ell ≤ k := Nat.minFac_le (by omega)
  have hEllProd : ell ∣ ∏ t ∈ smallerEndpoints q, (q - 1 - t).minFac :=
    dvd_prod_of_mem (fun t => (q - 1 - t).minFac) hsMem
  have hProdDvd : (∏ t ∈ smallerEndpoints q, (q - 1 - t).minFac) ∣ sparseModulus q :=
    ⟨6 * q, Nat.mul_comm _ _⟩
  have hCong : p + s ≡ k + s [MOD ell] := by
    rw [hsum, hkSum]
    exact hrow.of_dvd (hEllProd.trans hProdDvd)
  have hKZero : k ≡ 0 [MOD ell] := Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd k)
  have hPZero := (Nat.ModEq.add_right_cancel' s hCong).trans hKZero
  exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hPZero)
    hEll.two_le (hEllk.trans_lt hkp) hp.1

/-- The count is uniform across genuine right pairs whose sparse moduli fit
the available range. -/
theorem least_right_sparse :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (sparseModulus q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := ChenRightWindowLogTwo.GrowingShift.growing_right_hits
  refine ⟨θ, C, hθ, hθ', hC, max T 1, ?_⟩
  intro X hX q hRange hqMod hq hqSix
  let D := sparseModulus q
  let a := D - 1
  have hD : 0 < D := sparseModulus_pos hq.1.pos
  have hqD : q ≤ D := le_sparseModulus hq.1.pos
  have h6D : 6 ∣ D := six_dvd_sparseModulus q
  have ha : a < D := by dsimp [a]; omega
  have haMod : a % 6 = 5 := by
    dsimp [a]
    have := Nat.mod_eq_zero_of_dvd h6D
    omega
  have haCop : (a * (a + 2)).Coprime D := by
    have hfirst : a.Coprime (a + 1) := by simp
    have hNext : a + 1 = D := by dsimp [a]; omega
    have hsecond : (D + 1).Coprime D := by simp
    rw [hNext] at hfirst
    rw [Nat.coprime_mul_iff_left, show a + 2 = D + 1 by omega]
    exact ⟨hfirst, hsecond⟩
  have haRow : (a + q) % D = (q - 1) % D := by
    rw [show a + q = q - 1 + D by dsimp [a]; omega]
    simp
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_right T 1).trans hX
  have hDle : (D : ℝ) ≤ X := hRange.trans
    ((Real.rpow_le_rpow_of_exponent_le hXR (hθ'.trans (by norm_num))).trans_eq (Real.rpow_one _))
  have hqX : q ≤ X := hqD.trans (Nat.cast_le.mp hDle)
  have hsub : fixedRightHits X D ((a + q) % D) q ⊆ leastHits X q := by
    intro n hn
    obtain ⟨hwin, hnD, hmod, hrep⟩ := mem_filter.mp hn
    have hLower := (mem_Icc.mp hwin).1
    have hCong : n ≡ q - 1 [MOD sparseModulus q] := (show n % D = (a + q) % D from hnD).trans haRow
    exact mem_filter.mpr ⟨hwin, hmod, hrep, no_smaller_right_sparse (by omega) hqMod hCong⟩
  exact (hcount X ((le_max_left T 1).trans hX) D a q hD h6D hRange ha haMod
    haCop hqD hqMod hq hqSix).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- The same estimate with the ordinary logarithm in the denominator. -/
theorem least_right_sparse_log_sq :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (sparseModulus q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * Real.log (X : ℝ) ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := least_right_sparse
  refine ⟨θ, C / 4, hθ, hθ', by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (1 + Real.log 4)] with X hX hOne hLarge
  intro q hRange hqMod hq hqSix
  change 1 + Real.log 4 ≤ Real.log (X : ℝ) at hLarge
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hOne
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hXR
  have hLX : 0 < Real.log (X : ℝ) := by
    linarith only [hLarge, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hLog₄ := Real.log_le_log (show 0 < 3 * (X : ℝ) + 1 by positivity)
    (show 3 * (X : ℝ) + 1 ≤ 4 * (X : ℝ) by linarith only [hXR])
  rw [Real.log_mul (by norm_num) hx.ne'] at hLog₄
  have hScale : scaleLog X ≤ 2 * Real.log (X : ℝ) := by
    unfold scaleLog
    push_cast
    linarith only [hLarge, hLog₄]
  have hSq := pow_le_pow_left₀ (scale_log_pos X).le hScale 2
  have hd : 0 < (sparseModulus q : ℝ) := Nat.cast_pos.mpr (sparseModulus_pos hq.1.pos)
  calc
    _ = C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * (2 * Real.log (X : ℝ)) ^ 2) := by
      field_simp [hd.ne', hLX.ne']
      ring
    _ ≤ C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
    _ ≤ _ := hcount X hX q hRange hqMod hq hqSix

end ChenRightWindowLogTwo.LeastSparse

namespace ChenRightWindowLogTwo.GapSixUpper

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenRightWindowLogTwo
open scoped Classical Topology
open private ChenSquareSample.RoughModel.interval_upper_zero from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def primePairs (N : ℕ) : Finset ℕ :=
  (range N).filter (fun s => s.Prime ∧ (s + 6).Prime)

private def gapRoots (p : ℕ) : Finset (ZMod p) := {0, -6}

private theorem same_card {p : ℕ} (hp : p.Prime) (h₃ : p ≠ 3) :
    (gapRoots p).card = (ChenRightWindowLogTwo.twinRoots p).card := by
  by_cases h₂ : p = 2
  · subst p
    decide
  have hNe : (0 : ZMod p) ≠ -6 := by
    intro h
    have hz : ((6 : ℕ) : ZMod p) = 0 := by linear_combination h
    have hd := (ZMod.natCast_eq_zero_iff 6 p).mp hz
    rw [show 6 = 2 * 3 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  rw [gapRoots, card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton,
    ChenRightWindowLogTwo.twin_roots_card_two hp h₂]

private theorem admissible (p : ℕ) (hp : p.Prime) :
    (gapRoots p).card ≤ 4 ∧ localMass gapRoots p ≤ 4 / 5 := by
  by_cases h₃ : p = 3
  · subst p
    have h : (gapRoots 3).card = 1 := by decide
    norm_num [h, localMass]
  simpa only [localMass, same_card hp h₃] using ChenRightWindowLogTwo.twin_roots_admissible p hp

private theorem density_le {w : ℕ} (hw : 3 ≤ w) :
    density gapRoots w ≤ 4 / Real.log ((w : ℝ) + 1) ^ 2 := by
  let f := fun p => 1 - localMass ChenRightWindowLogTwo.twinRoots p
  have hProd : density gapRoots w = (∏ p ∈ w.primesLE, (if p = 3 then (2 : ℝ) else 1) * f p) := by
    apply prod_congr rfl
    intro p hp
    by_cases h₃ : p = 3
    · subst p
      have hS : (gapRoots 3).card = 1 := by decide
      have hT : (ChenRightWindowLogTwo.twinRoots 3).card = 2 := by decide
      norm_num [f, localMass, hS, hT]
    · simp only [h₃, ite_false, one_mul, f, localMass, same_card (Nat.prime_of_mem_primesLE hp) h₃]
  have h₃ : (3 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, Nat.prime_three⟩
  have hExc : (∏ p ∈ w.primesLE, (if p = 3 then (2 : ℝ) else 1)) = 2 := by simp [h₃]
  rw [hProd, prod_mul_distrib, hExc]
  change 2 * density ChenRightWindowLogTwo.twinRoots w ≤ _
  calc
    _ ≤ 2 * (2 / Real.log ((w : ℝ) + 1) ^ 2) := by
      exact mul_le_mul_of_nonneg_left (ChenRightWindowLogTwo.twin_density_le w (by omega)) (by norm_num)
    _ = _ := by ring

private theorem finite_upper (N w : ℕ) (hw : 3 ≤ w) :
    ((primePairs N).card : ℝ) ≤ w + 1 + 4 * ((N : ℝ) + 1) *
      (4 / Real.log ((w : ℝ) + 1) ^ 2) + ((w : ℝ) ^ 1040) ^ 2 := by
  have hs : primePairs N ⊆ range (w + 1) ∪ sifted gapRoots w 0 N := by
    intro s hs
    obtain ⟨hsN, hP, hS⟩ := mem_filter.mp hs
    by_cases hsw : s ≤ w
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hsN).le⟩, ?_⟩
    intro p hp hbad
    rw [ChenRightWindowLogTwo.primes_eq] at hp
    obtain ⟨hpw, hpP⟩ := Nat.mem_primesLE.mp hp
    simp only [gapRoots, mem_insert, mem_singleton] at hbad
    rcases hbad with hz | hz
    · have he := (Nat.prime_dvd_prime_iff_eq hpP hP).mp ((ZMod.natCast_eq_zero_iff s p).mp hz)
      omega
    · have he : ((s + 6 : ℕ) : ZMod p) = 0 := by push_cast; rw [hz]; ring
      have hEq := (Nat.prime_dvd_prime_iff_eq hpP hS).mp ((ZMod.natCast_eq_zero_iff _ _).mp he)
      omega
  have hNat := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hNat
  have hR : ((primePairs N).card : ℝ) ≤ (w : ℝ) + 1 + ((sifted gapRoots w 0 N).card : ℝ) := by
    exact_mod_cast hNat
  have hU := ChenSquareSample.RoughModel.interval_upper_zero gapRoots w N admissible
  rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow] at hU
  have hd := mul_le_mul_of_nonneg_left (density_le hw) (show 0 ≤ 4 * ((N : ℝ) + 1) by positivity)
  linarith only [hR, hU, hd]

/-- A fixed separation of six admits the usual two-dimensional prime-pair upper sieve. -/
theorem gap_six_capacity :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ((primePairs N).card : ℝ) * Real.log (N : ℝ) ^ 2 ≤ K * N := by
  let e : ℝ := 1 / 8192
  have he : 0 < e := by norm_num [e]
  refine ⟨3 + 32 / e ^ 2, by positivity, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop he).comp hn
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop 3,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)] with N hN hCut hLogSmall
  let w : ℕ := ⌊(N : ℝ) ^ e⌋₊
  have hx₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0 : ℝ) < N := zero_lt_one.trans_le hx₁
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw : 3 ≤ w := Nat.le_floor hCut
  have hwr : (w : ℝ) ≤ (N : ℝ) ^ e := Nat.floor_le (by positivity)
  have hShort : e * Real.log (N : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx e) (Nat.lt_floor_add_one ((N : ℝ) ^ e)).le
    simpa only [Real.log_rpow hx] using h
  have hHalf : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
    rw [← Real.rpow_add hx]; norm_num
  have hNlog : Real.log (N : ℝ) ≤ scaleLog N := by
    exact (Real.log_le_log hx (by exact_mod_cast (show N ≤ 3 * N by omega))).trans (scale_log_ge_block_log N)
  have hSQ : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [one_mul] using (pow_le_pow_left₀ hL.le hNlog 2).trans hLogSmall
  have hErr₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hwr _).trans ?_
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [e])
  have hErr₂ : (w : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hwr.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [e]))
  have hOne : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hx₁ (by norm_num)
  have hSmall : ((w : ℝ) + 1 + ((w : ℝ) ^ 1040) ^ 2) * Real.log (N : ℝ) ^ 2 ≤ 3 * N := by
    calc
      _ ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul (by linarith only [hErr₁, hErr₂, hOne]) hSQ (sq_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, hHalf]
  have hDense := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (sq_pos_of_pos (mul_pos he hL)) (pow_le_pow_left₀ (mul_nonneg he.le hL.le) hShort 2)
  have hMain : (4 * ((N : ℝ) + 1) * (4 / Real.log ((w : ℝ) + 1) ^ 2)) * Real.log (N : ℝ) ^ 2 ≤
      (32 / e ^ 2) * N := by
    calc
      _ ≤ (4 * (2 * (N : ℝ)) * (4 / (e * Real.log (N : ℝ)) ^ 2)) * Real.log (N : ℝ) ^ 2 := by
        have hh : 4 * ((N : ℝ) + 1) ≤ 4 * (2 * (N : ℝ)) := by linarith only [hx₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hh hDense (by positivity) (by positivity)) (sq_nonneg _)
      _ = _ := by field_simp [he.ne', hL.ne']; ring
  have hTotal := mul_le_mul_of_nonneg_right (finite_upper N w hw) (sq_nonneg (Real.log (N : ℝ)))
  linarith only [hTotal, hSmall, hMain]

end ChenRightWindowLogTwo.GapSixUpper

namespace ChenRightWindowLogTwo.LeastGrowing

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Least
open ChenRightWindowLogTwo.LeastSparse ChenRightWindowLogTwo.GapSixUpper
open scoped Classical Topology

/-- The logarithmic cost of killing all earlier genuine right endpoints. -/
theorem sparse_modulus_cost :
    ∃ H : ℝ, 0 < H ∧ ∀ q : ℕ, q % 6 = 5 →
      Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ H * q := by
  obtain ⟨K, hK, hpairs⟩ := gap_six_capacity
  let A := Real.log 6 + 1 + K
  have hSix : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by dsimp [A]; linarith
  have hEvent : ∀ᶠ q : ℕ in atTop, q % 6 = 5 →
      Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ A * q := by
    filter_upwards [hpairs, eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)] with q hPair hLog hq
    have hq₀ : 0 < q := by omega
    have hx : (0 : ℝ) < q := Nat.cast_pos.mpr hq₀
    have hL : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
    have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos hq₀)
    have hSub : smallerEndpoints q ⊆ primePairs q := by
      intro s hs
      obtain ⟨hsq, h₁, h₂⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hsq, h₁.1, h₂.1⟩
    have hNum := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub) :
      ((smallerEndpoints q).card : ℝ) ≤ ((primePairs q).card : ℝ)) (sq_nonneg (Real.log (q : ℝ)))
    have hSize : (sparseModulus q : ℝ) ≤ 6 * (q : ℝ) ^ (1 + (smallerEndpoints q).card) := by
      exact_mod_cast sparseModulus_le q hq
    have hCost := Real.log_le_log hD hSize
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'), Real.log_pow, Nat.cast_add, Nat.cast_one] at hCost
    have hPlus := mul_le_mul_of_nonneg_right hCost hL
    have hNlog : Real.log (q : ℝ) ≤ scaleLog q :=
      (Real.log_le_log hx (by exact_mod_cast (show q ≤ 3 * q by omega))).trans (scale_log_ge_block_log q)
    have hSq : Real.log (q : ℝ) ^ 2 ≤ q := by
      simpa only [Real.rpow_one, one_mul] using (pow_le_pow_left₀ hL hNlog 2).trans hLog
    have hSingle := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one)) hSix
    dsimp only [A]
    linarith only [hPlus, hSingle, hSq, hNum, hPair]
  obtain ⟨T, hT⟩ := eventually_atTop.mp hEvent
  let F : ℕ → ℝ := fun q => max 0 (Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ))
  let H := max A (∑ t ∈ range T, F t)
  have hH : 0 < H := hA.trans_le (le_max_left _ _)
  refine ⟨H, hH, ?_⟩
  intro q hq
  by_cases hLarge : T ≤ q
  · exact (hT q hLarge hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg q))
  have hOne : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  calc
    _ ≤ F q := le_max_right _ _
    _ ≤ ∑ t ∈ range T, F t := single_le_sum (s := range T) (f := F)
      (fun i _ => le_max_left _ _) (mem_range.mpr (lt_of_not_ge hLarge) : q ∈ range T)
    _ ≤ H := le_max_right _ _
    _ ≤ H * q := le_mul_of_one_le_right hH.le hOne

private theorem fits_modulus {H b : ℝ} (hH : 0 < H) (hb : 0 < b)
    (hcost : ∀ q : ℕ, q % 6 = 5 → Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ H * q) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q % 6 = 5 →
      (q : ℝ) ≤ (b / (2 * H)) * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) →
      (sparseModulus q : ℝ) ≤ (X : ℝ) ^ b := by
  have hLogAt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hHalfAt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hLogAt
  filter_upwards [eventually_ge_atTop (2 : ℕ), hHalfAt.eventually_ge_atTop (H / b)]
    with X hX hBase q hq hRange
  let L := Real.log (X : ℝ)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hQL : 1 ≤ Real.log (q : ℝ) := by
    have hfour : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
    have hTwo := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hfour
    linarith
  have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  have hDLog : 0 ≤ Real.log (sparseModulus q : ℝ) := Real.log_natCast_nonneg _
  have hTotal := hcost q hq
  have hUpper : Real.log (sparseModulus q : ℝ) ≤ b * L := by
    by_cases hLow : (q : ℝ) ≤ L ^ (1 / 2 : ℝ)
    · have hC : H ≤ b * L ^ (1 / 2 : ℝ) := by
        rw [mul_comm b]
        exact (div_le_iff₀ hb).mp hBase
      have hSquare : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
        rw [← Real.rpow_add hL]; norm_num
      calc
        _ ≤ Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) := le_mul_of_one_le_right hDLog hQL
        _ ≤ H * (q : ℝ) := hTotal
        _ ≤ (b * L ^ (1 / 2 : ℝ)) * (L ^ (1 / 2 : ℝ)) :=
          mul_le_mul hC hLow (Nat.cast_nonneg _) (by positivity)
        _ = b * L := by rw [mul_assoc, hSquare]
    · have hLower := Real.log_le_log (Real.rpow_pos_of_pos hL (1 / 2)) (le_of_not_ge hLow)
      rw [Real.log_rpow hL] at hLower
      have h₁ := mul_le_mul_of_nonneg_left hRange hH.le
      have h₂ := mul_le_mul_of_nonneg_left hLower (mul_nonneg hb.le hL.le)
      have hEq : H * (b / (2 * H) * L * Real.log L) = b * L * ((1 / 2 : ℝ) * Real.log L) := by
        field_simp [hH.ne']
      change H * (q : ℝ) ≤ H * (b / (2 * H) * L * Real.log L) at h₁
      rw [hEq] at h₁
      exact le_of_mul_le_mul_right (hTotal.trans (h₁.trans h₂)) (zero_lt_one.trans_le hQL)
  apply (Real.log_le_log_iff hD (Real.rpow_pos_of_pos hx b)).mp
  simpa only [Real.log_rpow hx] using hUpper

/-- For any fixed positive loss in the exponent, a uniform supply of targets
has the prescribed least right endpoint up to order log X times log log X. -/
theorem least_right_almost_linear (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ c * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) →
      q % 6 = 5 → IsChen q → IsChen (q + 6) →
      (X : ℝ) ^ (1 - ε) ≤ ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, ht, _, hC, T, hCount⟩ := least_right_sparse
  obtain ⟨H, hH, hcost⟩ := sparse_modulus_cost
  let b := min θ (ε / 4)
  have hb : 0 < b := lt_min ht (by positivity)
  have hGap : 0 < ε - 2 * b := by linarith only [min_le_right θ (ε / 4), hε]
  refine ⟨b / (2 * H), div_pos hb (by positivity), eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max T 2), fits_modulus hH hb hcost,
    eventually_scale_log_pow_le 2 hGap hC] with X hX hFit hLog
  intro q hRange hq hP hS
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx₁
  have hd := hFit q hq hRange
  have hθRange := hd.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (min_le_left θ (ε / 4)))
  have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  refine le_trans ?_ (hCount X ((le_max_left T 2).trans hX) q hθRange hq hP hS)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (scale_log_pos X)))).mpr
  have hSq : (sparseModulus q : ℝ) ^ 2 ≤ (X : ℝ) ^ (b * 2) := by
    simpa using (pow_le_pow_left₀ hD.le hd 2).trans_eq (Real.rpow_mul_natCast hx.le b 2).symm
  calc
    _ ≤ (X : ℝ) ^ (1 - ε) * ((X : ℝ) ^ (b * 2) * (C * (X : ℝ) ^ (ε - 2 * b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSq hLog (sq_nonneg _) (by positivity)) (by positivity)
    _ = C * ((X : ℝ) ^ (1 - ε) * (X : ℝ) ^ (b * 2) * (X : ℝ) ^ (ε - 2 * b)) := by ring
    _ = C * X := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf; simp

end ChenRightWindowLogTwo.LeastGrowing
