import Chen39PositiveMomentScale
import Chen39PrimeQEarlyBandTransfer

namespace Chen39PrimeQMomentBridge

open Finset Filter Sol39Chen Chen39PositiveMomentDetector Chen39PositiveMomentScale
open Chen39PrimeQWholeWindow Chen39PrimeQForwardTransfer
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open ChenSquareSample.ChenMinor (powerFloor)
open scoped Classical Topology
noncomputable section

/-- The complete, deterministically specified stock on the improved 1050 row. -/
def stock (K X n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun q => ChenPrime (n-q) ∧ Squarefree (fullProduct n q) ∧
    q%1050=rightWheel n ∧ RightData (companionBound K) X (powerFloor X (companionExponent K)) q
      (921/10000) (companionExponent K) (fun _ _ => True))

theorem stock_carrier (K X n : ℕ) : carrier n (n+8) (stock K X n) := by
  intro q hq
  obtain ⟨hqN,hp,_,_,hr⟩ := mem_filter.mp hq
  have hqn := mem_range.mp hqN
  have hs := hr.squarefree
  change Squarefree ((q*(q+2))*((q+6)*(q+8))) at hs
  refine ⟨by omega,hp,hr.prime,by omega,?_,?_,?_⟩
  · exact hs.squarefree_of_dvd ⟨q*((q+6)*(q+8)),by ring⟩
  · exact hs.squarefree_of_dvd ⟨(q*(q+2))*(q+8),by ring⟩
  · exact hs.squarefree_of_dvd ⟨(q*(q+2))*(q+6),by ring⟩

theorem stock_supply :
    ∃ (K : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n∈ChenPowerRows.window X, n∉E →
          c*(X:ℝ)/Real.log X^6 ≤ ((stock K X n).card:ℝ) := by
  obtain ⟨K,c,ρ,hc,hρ,hρ₁,h⟩ := Chen39PrimeQEarlyBandTransfer.true_left_and_prime_q_improved
  refine ⟨K,c,ρ,hc,hρ,hρ₁,?_⟩
  filter_upwards [h] with X hX
  obtain ⟨E,hE,hF⟩ := hX
  refine ⟨E,hE,?_⟩
  intro n hn he
  obtain ⟨S,hS,hs⟩ := hF n hn he
  refine hS.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨heq,hp,hprod,hrow,hr⟩ := hs q hq
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hprod,hrow,hr⟩

/-- Only a one-sided positive moment estimate on this actual stock remains. -/
theorem frozen_of_stock_score (K : ℕ) {δ C : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C)
    (h : ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤C*(X:ℝ)^(1-δ) ∧
      ∀ n∈ChenPowerRows.window X, n∉E →
        (1/(2*((n+8:ℕ):ℝ)))^2 ≤ ∑ q∈stock K X n,score (depth (n+8)) q) : FrozenRightBound := by
  apply frozen_of_moment hδ hδ' hC
  filter_upwards [h] with X hX
  obtain ⟨E,hE,hF⟩ := hX
  exact ⟨E,hE,fun n hn h6 he => ⟨n+8,stock K X n,by omega,stock_carrier K X n,
    hF n (mem_filter.mpr ⟨hn,h6⟩) he⟩⟩

#print axioms stock_supply
#print axioms stock_carrier
#print axioms frozen_of_stock_score

end
end Chen39PrimeQMomentBridge
