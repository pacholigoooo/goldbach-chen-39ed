import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# Pointwise height of the actual structured Chen debit

The height estimate uses the same fixed sieve parameters as the verified
`ChenMinor.block_saving` construction and its Apache-2.0 divisor caps.
-/

namespace Chen39DebitHeight

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open scoped Classical Topology

open private ChenSquareSample.ChenMinor.small_heights ChenSquareSample.ChenMinor.tendsto_triple_nat
  ChenSquareSample.ChenMinor.scaled_power_slack ChenSquareSample.ChenMinor.error_cap
  ChenSquareSample.ChenMinor.errorWeight_nonneg ChenSquareSample.ChenMinor.ind_nonneg
  ChenSquareSample.ChenMinor.ind_le_one from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

theorem actual_debit_height {q b : ℕ} {C δ e : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ W z n : ℕ, SmallBounds N (3 * N) q b W →
      |onBlock N (debit (3 * N) z (smallCut (3 * N) q) b q C δ) n| ≤ (N : ℝ) ^ e := by
  let α := e / 32
  let G := 16 * C ^ 3 + 1
  have hα : 0 < α := by dsimp [α]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hαe : α * 9 < e := by dsimp [α]; linarith
  filter_upwards [ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
      (ChenSquareSample.ChenMinor.small_heights hα),
    ChenSquareSample.ChenMinor.scaled_power_slack (mul_nonneg hα.le (by norm_num)) hαe G hG,
    eventually_ge_atTop (5 : ℕ)] with N hh hs hN
  intro W z n sm
  by_cases hn : n ∈ Ioc N (2 * N)
  · let B := 3 * N
    let w := smallCut B q
    let R := (B : ℝ) ^ α
    change |onBlock N (debit B z w b q C δ) n| ≤ _
    rw [onBlock, ite_eq_left hn]
    have hR : 1 ≤ R := hh.1
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hL : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
    have hLR : Real.log (B : ℝ) ≤ R := hh.2.1
    have hw : 2 ≤ w := by
      have hLow := (le_max_right W 3).trans sm.lower
      change 3 ≤ w at hLow
      omega
    have hwB : w ≤ B := (sm.before.trans (by dsimp [B]; omega : N ≤ B))
    have hW := hh.2.2.1 w (by omega) hwB
    obtain ⟨hnLo, hnHi⟩ := mem_Ioc.mp hn
    have hn₁ := hh.2.2.2 n (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hn₂ := hh.2.2.2 (n + 2) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hErr := ChenSquareSample.ChenMinor.error_cap hw (by omega) b q hδ hδ' hR hW hn₁ hn₂
    have hErr₀ := ChenSquareSample.ChenMinor.errorWeight_nonneg hδ w b q n
    have hSq₀ : 0 ≤ squares B z n := mul_nonneg hL (ChenSquareSample.ChenMinor.ind_nonneg _)
    have hSq : squares B z n ≤ Real.log (B : ℝ) := by
      exact (mul_le_mul_of_nonneg_left (ChenSquareSample.ChenMinor.ind_le_one _) hL).trans_eq (mul_one _)
    have hReal₀ : 0 ≤ (16 : ℝ) * C ^ 3 * Real.log (B : ℝ) := by positivity
    rw [debit, abs_of_nonneg (add_nonneg (mul_nonneg hReal₀ hErr₀) hSq₀)]
    have hTerm : 16 * C ^ 3 * Real.log (B : ℝ) * errorWeight w b q δ n ≤ 16 * C ^ 3 * R * R ^ 8 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLR (by positivity)) hErr hErr₀ (by positivity)
    have hGrow : R ≤ R ^ 9 := (pow_one R).ge.trans (pow_le_pow_right₀ hR (by decide))
    have hBpow : R ^ 9 = (B : ℝ) ^ (α * 9) := by
      dsimp only [R]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg B)]
      norm_num
    calc
      _ ≤ 16 * C ^ 3 * R * R ^ 8 + R ^ 9 := add_le_add hTerm (hSq.trans (hLR.trans hGrow))
      _ = G * R ^ 9 := by dsimp only [G]; ring
      _ = G * (B : ℝ) ^ (α * 9) := by rw [hBpow]
      _ ≤ _ := hs B (by dsimp [B]; omega)
  · simpa [onBlock, hn] using Real.rpow_nonneg (Nat.cast_nonneg N) e

#print axioms actual_debit_height

end Chen39DebitHeight
