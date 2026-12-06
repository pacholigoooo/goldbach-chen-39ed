import Chen39TripleBVAssembly
import Chen39TripleBVHighBudget
import Chen39TripleBVLowBudget
import Chen39TripleBVSecondMoment

/-! Unconditional remainder for the actual two-block reverse sieve of 39ed. -/

namespace Chen39TripleBVClosed

open Finset Filter
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV Chen39TripleBVApplication Chen39TripleBVAssembly
open Chen39TripleBVCompression (SieveRow rowModulus rowResidues rowSupported blockModulus
  smallFactorCount)
open Chen39TripleBVHighBudget Chen39TripleBVLowBudget Chen39TripleBVSecondMoment
open scoped Classical Topology

theorem reverse_sieve_remainder_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Z Y n w D₁ D₂ : ℕ,
      (X : ℝ) ^ (1 / 4 : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) → Y ≤ X → 7 < Y → w < Y →
      (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
      (∀ R ∈ Rows, ∀ p ∈ R.2, p < Y) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * rowStockRemainder X Z Y n R| ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  let B := 2 * A + 25
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨Cₕ, hCₕ, hHigh⟩ := high_stock_budget_eventually B hB
  obtain ⟨Cₗ, hCₗ, hLow⟩ := low_window_bv_eventually B (B + 6) 2 (1 / 4)
    hB (by linarith) (by norm_num) (by norm_num)
  obtain ⟨Cₘ, hCₘ, hMoment⟩ := actual_secondMoment_eventually
  have hC : 0 < Real.sqrt ((Cₕ + Cₗ / 2) * (2 * Cₘ)) := by positivity
  refine ⟨_, hC, ?_⟩
  filter_upwards [hHigh, hLow, hMoment, eventually_ge_atTop (480 : ℕ)] with X hHX hLX hMX hX
  intro Z Y n w D₁ D₂ hY hYX hY₇ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight
  obtain ⟨P, Q, hP, hQX, hQ, hH⟩ := hHX
  let mods := Rows.image rowModulus
  have hRange : mods ⊆ Icc 1 Q :=
    actual_moduli_in_range Rows hRows hSize hD₁ hD₂ hQ (by omega)
  have hHC := high_primes_coprime_actual_moduli (X := X) Rows hRows hCut hw hY₇
  obtain ⟨_, hLU, hUX⟩ := switch_endpoints hX
  have hL := hLX P Z Y (lowerShift X) (upperShift X) Q hP hY hLU hUX hQX mods hRange hHC
  have hH' (u : ℕ) (hu : u ∈ ({lowerShift X, upperShift X} : Finset ℕ)) :
      (∑ q ∈ Icc 1 Q,
        Chen39TripleBVPrimitive.highStockAbs P u (pairedStock Z Y X * highPrimeStock Y X) q /
          (q.totient : ℝ)) ≤ Cₕ * (X : ℝ) / Real.log (X : ℝ) ^ B := by
    simp only [mem_insert, mem_singleton] at hu
    have huX : u ≤ X := by
      rcases hu with rfl | rfl
      · exact hLU.trans hUX
      · exact hUX
    exact hH Z Y u hY huX
  have hFirst₀ := conductorEnvelope_sum_le mods hRange hH' hL
  have hFirst : (∑ q ∈ mods, conductorEnvelope P X Z Y q) ≤
      (Cₕ + Cₗ / 2) * (X : ℝ) / Real.log (X : ℝ) ^ B := by
    apply hFirst₀.trans_eq
    ring
  have hM := hMX w Rows hRows (fun R hR p hp => by
    rcases mem_union.mp hp with hp | hp
    · exact (((hRows R hR).1 p hp).2.2.trans (hw.le)).trans hYX
    · exact ((hCut R hR p hp).le).trans hYX)
  let cap (q : ℕ) := 2 * (X : ℝ) / (q.totient : ℝ)
  have hSecond : (∑ q ∈ mods, ((5 : ℝ) ^ smallFactorCount w q) ^ 2 * cap q) ≤
      (2 * Cₘ) * (X : ℝ) * Real.log (X : ℝ) ^ (25 : ℝ) := by
    calc
      _ = (2 * (X : ℝ)) * actualSecondMoment Rows w := by
        unfold actualSecondMoment
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        rw [pow_two, ← mul_pow, show (5 : ℝ) * 5 = 25 by norm_num]
        dsimp [cap]
        ring
      _ ≤ (2 * (X : ℝ)) * (Cₘ * Real.log (X : ℝ) ^ (25 : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have hPoint (q : ℕ) (hq : q ∈ mods) (a : ℕ) :
      |switchError X Z Y q a| ≤ cap q :=
    abs_switchError_le_two_div_totient hX Z Y (mem_Icc.mp (hRange hq)).1
      ((mem_Icc.mp (hRange hq)).2.trans hQX)
  have h := signed_reverse_sieve_le (n := n) (A := A) (K := (25 : ℝ))
    hX Rows hRows weight hWeight cap
    (fun _ _ => by dsimp [cap]; positivity) (fun q hq a _ _ => hPoint q hq a)
    (by positivity : 0 ≤ Cₕ + Cₗ / 2) (by positivity : 0 ≤ 2 * Cₘ) hFirst hSecond
  have hSum : (∑ R ∈ Rows, weight R * rowStockRemainder X Z Y n R) =
      ∑ R ∈ Rows, weight R * ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a := by
    apply sum_congr rfl
    intro R hR
    rw [rowStockRemainder_eq (hRows R hR)]
  rw [hSum]
  exact h

/-- Uniform little-o at the exact reverse window and sieve levels, with the
target, the supports and both sieve weights allowed to vary with X. -/
theorem actual_reverse_sieve_remainder_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
      ∀ n w D₁ D₂ : ℕ, w < S →
      (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
      (∀ R ∈ Rows, ∀ p ∈ R.2, p < S) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * rowStockRemainder X Z Y n R| ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  obtain ⟨C, hC, hRest⟩ := reverse_sieve_remainder_log_saving 7 (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrowth := Real.tendsto_log_atTop.comp hNat
  have hYcut := high_cutoff_eventually (η := 1 / 4) (by norm_num) (by norm_num)
  have hYGrowth := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp hNat
  filter_upwards [hRest, hYcut, hGrowth.eventually_ge_atTop (C / ε),
    hYGrowth.eventually_ge_atTop (8 : ℝ), eventually_ge_atTop (1 : ℕ)] with X hX hY hLog hY8 hPos
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hPos
  have hYX : Y ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (1 / 3 : ℝ) ≤ 1 by norm_num))
  have hY₇ : 7 < Y := by
    have h := (show (8 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) from hY8).trans (Nat.le_ceil _)
    have : 8 ≤ Y := by exact_mod_cast h
    omega
  have hSY : S ≤ Y :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
  dsimp only
  intro n w D₁ D₂ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight
  have hr := hX ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊ Y n w D₁ D₂ hY hYX hY₇
    (hw.trans_le hSY) hD₁ hD₂ Rows hRows hSize
    (fun R hR p hp => (hCut R hR p hp).trans_le hSY) weight hWeight
  apply hr.trans
  let ell := Real.log (X : ℝ)
  change C / ε ≤ ell at hLog
  have hell : 0 < ell := (div_pos hC hε).trans_le hLog
  have hC' : C ≤ ε * ell := by
    have h := (div_le_iff₀ hε).mp hLog
    simpa only [mul_comm] using h
  change C * (X : ℝ) / ell ^ (7 : ℝ) ≤ ε * (X : ℝ) / ell ^ (6 : ℝ)
  rw [show (7 : ℝ) = 6 + 1 by norm_num, Real.rpow_add hell, Real.rpow_one, ← div_div]
  have h₆ := Real.rpow_pos_of_pos hell (6 : ℝ)
  apply (div_le_iff₀ hell).mpr
  calc
    _ ≤ (ε * ell) * (X : ℝ) / ell ^ (6 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) h₆.le
    _ = _ := by ring

#print axioms reverse_sieve_remainder_log_saving
#print axioms actual_reverse_sieve_remainder_small

end Chen39TripleBVClosed
