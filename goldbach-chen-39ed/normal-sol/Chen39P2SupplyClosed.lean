import Chen39P2ForwardNetComplete
import Chen39P2BasicRowBudget
import Chen39CofactorParityP2

/-! The fixed-five P₂ supply and its same-point genuine-left transfer. -/

namespace Chen39P2SupplyClosed

open Filter
open Chen39P2ForwardNetComplete Chen39P2ForwardNetSupply
open Chen39CofactorChenCore
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open scoped Topology

private theorem actual_basic_observed (K : ℕ) : BasicObservedBudget K := by
  exact Chen39P2BasicRowBudget.basic_row_budget K 7

theorem actual_forward_net : ∃ K : ℕ, ForwardNetInput K :=
  exists_forward_net_of_basic actual_basic_observed

/-- The original physical window in the fixed-five branch supplies a
prime cofactor u and a squarefree P₂ value t on the same right endpoint. -/
theorem fixed_five_p2_supply : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
    Chen39CofactorParityP2.P2Supply β :=
  exists_p2_supply_of_basic actual_basic_observed

def TrueLeftP2Count (β : ℝ) : Prop :=
  ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ᶠ X : ℕ in atTop,
      let w := smallCut (3 * scale X) Q
      let Z := powerFloor X β
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
        ∀ T ∈ hardTargets X, T ∉ E →
          c * (X : ℝ) * density (rightRoots T) w ≤
            ((Chen39CofactorParityP2.fullP2Chen X T Z w).card : ℝ)

theorem fixed_five_p2_with_true_left : ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ TrueLeftP2Count β := by
  obtain ⟨β, hβ, hβ₁, hSupply⟩ := fixed_five_p2_supply
  obtain ⟨Q, c, ρ, hQ, hc, hρ, hρ₁, hCount⟩ :=
    Chen39CofactorParityP2.squarefree_chen_p2_of_supply hβ hβ₁ hSupply
  refine ⟨β, hβ, hβ₁, Q, c, ρ, hQ, hc, hρ, hρ₁, ?_⟩
  filter_upwards [hCount] with X hX
  obtain ⟨_, _, E, hE, hT⟩ := hX
  exact ⟨E, hE, fun T hT₀ hT' => (hT T hT₀ hT').1⟩

#print axioms actual_forward_net
#print axioms fixed_five_p2_supply
#print axioms fixed_five_p2_with_true_left

end Chen39P2SupplyClosed
