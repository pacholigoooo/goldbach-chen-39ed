import Chen39FixedCofactorSquarefree
import Chen39CofactorP4Transfer

namespace Chen39FourFactorSquarefree

open Finset Filter Chen39CofactorChenCore Chen39CofactorRoughTransfer Chen39CofactorP4Transfer
open Chen39FixedCofactorSquarefree Chen39CofactorP4Hybrid ChenSquareSample.ChenMinor
open ChenSquareSample.RoughModel ChenSquareSample.BrunCut QuantRowsToJoint39FourMoment
open scoped Classical Topology
noncomputable section

def row (K X T w : ℕ) := squarefreePart T (chenRow (p4Right K X) X T w)

private theorem row_subset (K X T w : ℕ) :
    chenRow (p4Right K X) X T w ⊆ chenRow (fixedPrimeRight X (lowCut X K)) X T w := by
  intro q hq
  obtain ⟨hr,hp⟩ := mem_filter.mp hq
  obtain ⟨hS,hT,hI,hJ,h₀,h₂⟩ := mem_rough_row.mp hr
  exact mem_filter.mpr ⟨mem_rough_row.mpr ⟨(mem_p4_right.mp hS).1,hT,hI,hJ,h₀,h₂⟩,hp⟩

theorem mem_row_properties {K X T w q : ℕ} (hX : 480 ≤ X) (hq : q ∈ row K X T w) :
    q ≤ T ∧ ChenSquareSample.IsChen (T-q) ∧ Squarefree (ChenNearRightProductSquarefree.fullProduct T q) ∧
      (q+6).primeFactorsList.length ≤ 4 ∧
      (∀ p ∈ (q+6).primeFactorsList, hybridBase X ^ 5 ≤ p) ∧
      ∃ u ∈ Chen39CofactorPrimeSieve.cofactorWindow X, u.Prime ∧ q+8=5*u := by
  obtain ⟨hS,hSF⟩ := mem_filter.mp hq
  obtain ⟨hT,_,_,hChen,_,_,_,_,_,u,hU,_,hp,_,hEq⟩ :=
    mem_prime_cofactor_chen_row hX (row_subset K X T w hS)
  obtain ⟨hRight, _⟩ := mem_rough_row.mp (mem_filter.mp hS).1
  have hFour := (mem_p4_right.mp hRight).2
  exact ⟨hT,hChen,hSF,hFour.1,hFour.2,u,hU,hp,hEq⟩

theorem unconditional_squarefree_four_factor :
    ∃ (K Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3*scale X) Q
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ lowCut X K ∧
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
          ∀ T ∈ hardTargets X, T∉E →
            (c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ ((row K X T w).card:ℝ)) ∧
            (((chenRow (p4Right K X) X T w).card:ℝ)/2 ≤ ((row K X T w).card:ℝ)) := by
  obtain ⟨K,Q,c,ρ,hQ,hc,hρ,hρ',hLarge⟩ := almost_all_hard_p4_with_chen_left
  refine ⟨K,Q,c/2,ρ,hQ,by positivity,hρ,hρ',?_⟩
  filter_upwards [hLarge,eventually_squarefree_subfamily hQ hc] with X hLarge hSF w
  obtain ⟨hw,hwZ,E,hE,hCounts⟩ := hLarge
  refine ⟨hw,hwZ,E,hE,?_⟩
  intro T hT hTE
  have hTarget := mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1
  exact hSF _ (by omega : 0<T) hTarget.2 hw hwZ (row_subset ..) (hCounts T hT hTE)

#print axioms mem_row_properties
#print axioms unconditional_squarefree_four_factor

end
end Chen39FourFactorSquarefree
