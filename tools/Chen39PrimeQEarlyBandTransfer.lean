import Chen39PrimeQEarlyBandP2
import Chen39ChosenWheelTransfer
import Chen39PrimeQForwardTransfer

/-! Transfer the paid early-band deletion, preserving its improved cutoff
on the exact same true-left Chen representation and 1050 row.
-/

set_option autoImplicit false

namespace Chen39PrimeQEarlyBandTransfer

open Finset Filter ChenSquareSample
open Chen39PrimeQEarlyBand Chen39PrimeQEarlyBandP2 Chen39PrimeQForwardTransfer
open Chen39PrimeQForwardPositive (cutoff_le_scale)
open Chen39PrimeQReverseNormalize (anchored)
open Chen39ReverseFareyBrun (sharedCut)
open Chen39PrimeQWholeWindow Chen39CofactorChenCore Chen39CofactorCommonDensity
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open ChenSquareSample.ChenMinor (powerFloor)
open ChenSquareSample.BrunCut (Clean)
open scoped Classical Topology

noncomputable section

open private Chen39PrimeQForwardTransfer.candidate_into_right_row
  Chen39PrimeQForwardTransfer.right_square_bad_card from Chen39PrimeQForwardTransfer
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree

private theorem candidate_into_improved_row {K X n q : ℕ} (hX : 480 ≤ X) (hw : 8 ≤ sharedCut K X)
    (hn : n∈ChenPowerRows.window X) (hA : anchored K X n q) (ht : Squarefree (q+6))
    (ht₂ : (q+6).primeFactorsList.length≤2) (hBad : q∉rightSquareBad X (sharedCut K X))
    (hHigh : Clean (powerFloor X (921/10000)) (q+6)) :
    q ∈ (roughFiber X n (powerFloor X (companionExponent K))
      (rights (companionBound K) (921/10000) (companionExponent K) (fun _ _ => True)
        X (powerFloor X (companionExponent K)))).filter (fun s => s%1050=rightWheel n) := by
  obtain ⟨h₀,hRow⟩ := mem_filter.mp (Chen39PrimeQForwardTransfer.candidate_into_right_row hX hw hn hA ht ht₂ hBad)
  obtain ⟨h₁,hqn,hpC,hp,hp₂⟩ := mem_filter.mp h₀
  obtain ⟨hqC,d⟩ := mem_filter.mp h₁
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hqC,?_⟩,hqn,hpC,hp,hp₂⟩,hRow⟩
  exact ⟨d.window,d.wheel,d.prime,d.cleanQ,d.cleanV,d.cleanT,d.cleanU,hHigh,d.highV,d.highU,
    d.squarefree,d.tFactors,d.vFactors,d.uFactors,d.residual⟩

/-- True right supply with the larger .0921 cutoff, on every target. -/
theorem exists_improved_row_supply :
    ∃ K : ℕ, RowSupply (companionExponent K) (companionBound K) (921/10000)
      (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,c,hc,hCount⟩ := relative_improved_p2
  obtain ⟨v,hv,hDensity⟩ := commonDensity_inverse_log_lower
  let κ := companionExponent K
  let a := c/2
  have ha : 0<a := half_pos hc
  refine ⟨K,a,ha,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLg := Real.tendsto_log_atTop.comp hNat
  have hPow := (tendsto_rpow_atTop (exponent_pos K)).comp hNat
  have hTail := Chen39FixedCofactorSquarefree.absorb (exponent_pos K) (by norm_num : 0<(8:ℝ))
    (show 0<a*v by positivity)
  filter_upwards [hCount,hTail,cutoff_le_scale K,hLg.eventually_ge_atTop (1:ℝ),
    hPow.eventually_ge_atTop (8:ℝ),eventually_ge_atTop (480:ℕ)] with X hCount hTail hwX hLog hCut hX n hn
  let w := sharedCut K X
  let A := prunedP2 K X n (excisedPrimes X)
  let B := rightSquareBad X w
  have hw : 8≤w := Nat.le_floor hCut
  have hD := hDensity X n w (by omega) hwX hLog
  have hDebit : (B.card:ℝ) ≤ a*(X:ℝ)*commonDensity n w := by
    calc
      _ ≤ 8*(X:ℝ)^(1-κ) := Chen39PrimeQForwardTransfer.right_square_bad_card (by omega) hCut
      _ ≤ (a*v)*(X:ℝ)/Real.log (X:ℝ)^6 := hTail
      _ = (a*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hGone : ((A∩B).card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hCards : ((A\B).card:ℝ)+ (A∩B).card = A.card := by exact_mod_cast card_sdiff_add_card_inter A B
  have hN := (hCount n hn).1
  have hArith : a*(X:ℝ)*commonDensity n w ≤ ((A\B).card:ℝ) := by
    change c*(X:ℝ)*commonDensity n w ≤ (A.card:ℝ) at hN
    dsimp only [a] at hDebit ⊢
    linarith only [hDebit,hGone,hCards,hN]
  refine hArith.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨hqA,hqB⟩ := mem_sdiff.mp hq
  obtain ⟨hA,hT,hΩ,hHigh⟩ := (hCount n hn).2 q hqA
  exact candidate_into_improved_row hX hw hn hA hT hΩ hqB hHigh

theorem true_left_and_prime_q_improved :
    ∃ (K : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, n∉E →
          ∃ S : Finset ℕ, c*(X:ℝ)/Real.log X^6≤(S.card:ℝ) ∧
            ∀ q ∈ S, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
              q%1050=rightWheel n ∧
              RightData (companionBound K) X (powerFloor X (companionExponent K)) q
                (921/10000) (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,hK⟩ := exists_improved_row_supply
  obtain ⟨c,ρ,hc,hρ,hρ₁,hh⟩ := Chen39ChosenWheelTransfer.exact_wheel_transfer
    (exponent_pos K) ((exponent_le K).trans (by norm_num)) hK
  exact ⟨K,c,ρ,hc,hρ,hρ₁,hh⟩

end

end Chen39PrimeQEarlyBandTransfer

#print axioms Chen39PrimeQEarlyBandTransfer.exists_improved_row_supply
#print axioms Chen39PrimeQEarlyBandTransfer.true_left_and_prime_q_improved

