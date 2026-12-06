import ChenModThreeSemiprime
import ChenBalancedSemiprimeDebit

namespace ChenModThreeDebitBounds

open Finset ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open ChenModThreeSemiprime ChenForcedFiveLambdaTwo
open scoped Classical

/-- The actual semiprime debit on a balanced band, preserving the other
right-hand weight on the same candidate. -/
theorem balanced_same_q_debit_le {R : (p : ℕ) → Finset (ZMod p)} {n w L : ℕ}
    (hwL : w < L) (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted R w 0 n) (keep : ℕ → Prop) (A : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hCap : ∀ q ∈ balanced S (· + 6) L keep, A q * lambdaTwo (q + 8) ≤ M) :
    (∑ q ∈ balanced S (· + 6) L keep, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      (M * (Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2)) *
        (4 * (n : ℝ) * density R w * (∑ r ∈ primeBand L (n + 6) keep, 1 / (r : ℝ)) +
          ((n + 6).sqrt : ℝ) * (4 * density R w + (w : ℝ) ^ 4128)) := by
  have hB (q : ℕ) (hq : q ∈ balanced S (· + 6) L keep) : q + 6 ≤ n + 6 :=
    Nat.add_le_add_right (mem_Icc.mp (mem_filter.mp (hS (mem_filter.mp hq).1)).1).2 _
  refine (weighted_debit_le_card _ A hM hCap hB).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact balanced_semiprime_card_le (by decide : 0 < 6) hwL hLocal hS (· + 6)
    (fun _ _ => dvd_refl _) keep

private theorem puncturedDensity_mul_eq_right {R : (p : ℕ) → Finset (ZMod p)} {w r d : ℕ}
    (hr : r.Prime) (hw : w < r) : puncturedDensity R w (r * d) = puncturedDensity R w d := by
  unfold puncturedDensity
  congr 1
  apply filter_congr
  intro p hp
  have hpr := Nat.prime_of_mem_primesLE hp
  have hNo : ¬ p ∣ r := fun hd => (not_lt_of_ge (Nat.mem_primesLE.mp hp).1)
    ((Nat.prime_dvd_prime_iff_eq hpr hr).mp hd ▸ hw)
  rw [hpr.dvd_mul]
  simp only [hNo, false_or]

/-- On a large-factor slice for `q+6`, a tagged small factor of `q+8`
costs a single local term and keeps its `log d` weight. -/
theorem tagged_balanced_same_q_debit_le {R : (p : ℕ) → Finset (ZMod p)} {n w r d : ℕ}
    (hr : r.Prime) (hd : d.Prime) (hR : w < r) (hD : d ≤ w)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    (hSmall : ∀ p ≤ 7, R p = ∅)
    {S : Finset ℕ} (hS : S ⊆ sifted (puncturedRoots R (r * d)) w 0 n)
    (hRDiv : ∀ q ∈ S, r ∣ q + 6) (hDDiv : ∀ q ∈ S, d ∣ q + 8)
    (A : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hCap : ∀ q ∈ S, A q * lambdaTwo (q + 8) ≤ 2 * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) * M) :
    (∑ q ∈ S, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      (M * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) ^ 3) *
        (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * density R w) + (w : ℝ) ^ 4128) := by
  let B := n + 8
  let U := 2 * Real.log (d : ℝ) * Real.log (B : ℝ) * M
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hB (q : ℕ) (hq : q ∈ S) : q + 6 ≤ B := by
    have hqN := (mem_Icc.mp (mem_filter.mp (hS hq)).1).2
    dsimp [B]
    omega
  have hCard := punctured_two_shift_slice_card_le hr hd (by omega) hLocal hS hRDiv hDDiv
  rw [puncturedDensity_mul_eq_right hr hR] at hCard
  have hCount := hCard.trans (add_le_add
    (mul_le_mul_of_nonneg_left (puncturedDensity_prime_le hd hSmall hLocal) (by positivity)) le_rfl)
  calc
    _ ≤ U * (Real.log (B : ℝ) ^ 2 / 2) * (S.card : ℝ) := weighted_debit_le_card S A hU hCap hB
    _ ≤ U * (Real.log (B : ℝ) ^ 2 / 2) * _ := mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = _ := by dsimp only [U, B]; ring

end ChenModThreeDebitBounds
