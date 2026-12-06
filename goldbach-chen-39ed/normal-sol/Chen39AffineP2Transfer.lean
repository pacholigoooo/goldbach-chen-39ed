import Chen39CofactorChenTransfer

namespace Chen39AffineP2Transfer

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open Chen39CofactorPrimeSieve Chen39CofactorChenCore Chen39CofactorChenTransfer
open scoped Classical Topology

/-- The fixed prime-cofactor support with a genuine `P₂` constraint on `q + 6`. -/
noncomputable def p2Right (X Z : ℕ) : Finset ℕ :=
  (cofactorRight X Z).filter fun q => (q + 6).primeFactorsList.length ≤ 2

theorem mem_p2Right {X Z q : ℕ} :
    q ∈ p2Right X Z ↔
      q ∈ Ioc (scale X) (2 * scale X) ∧
        Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
        (q + 6).primeFactorsList.length ≤ 2 ∧
        Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
        ∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u := by
  constructor
  · intro h
    obtain ⟨hOld, hP2⟩ := mem_filter.mp h
    obtain ⟨hBlock, h₀, h₂, h₆, _, hSq, hU⟩ := mem_filter.mp hOld
    exact ⟨hBlock, h₀, h₂, h₆, hP2, hSq, hU⟩
  · rintro ⟨hBlock, h₀, h₂, h₆, hP2, hSq, hU⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hBlock, h₀, h₂, h₆,
      hP2.trans (by decide), hSq, hU⟩, hP2⟩

/-- The paper count in the `u` coordinate injects into the exact rough input fiber. -/
theorem card_le_roughFiber_of_prime_cofactor_p2 {X T Z : ℕ}
    (hX : 480 ≤ X) (hT : T ∈ hardTargets X) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ∈ cofactorWindow X ∧ Z < u ∧ u % 30 = 11 ∧ u.Prime ∧
      let q := rightOf u
      Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
        (q + 6).primeFactorsList.length ≤ 2 ∧
        Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
        Clean Z (T - q) ∧ Clean Z (T - q + 2)) :
    U.card ≤ (roughFiber X T Z (p2Right X Z)).card := by
  apply card_le_card_of_injOn rightOf
  · intro u hu
    obtain ⟨huJ, huZ, huMod, huPrime, h₀, h₂, h₆, hP2, hSq, hLeft₀, hLeft₂⟩ := hU u hu
    obtain ⟨hqT, hqBlock, hpBlock, huEq, _⟩ := cofactor_physical hX (mem_filter.mp hT).1 huJ
    exact mem_filter.mpr ⟨mem_p2Right.mpr ⟨hqBlock, h₀, h₂, h₆, hP2, hSq,
      u, huJ, huZ, huMod, huPrime, huEq⟩, hqT, hpBlock, hLeft₀, hLeft₂⟩
  · intro u hu v hv huv
    have huLower := (mem_Ioc.mp (hU u hu).1).1
    have hvLower := (mem_Ioc.mp (hU v hv).1).1
    unfold rightOf at huv
    omega

/-- The left Chen transfer applies when the rough supply already has a `P₂` shift. -/
theorem p2_chen_fibers_of_relative_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hSupply : RelativeRoughSupply ε₀ hardTargets p2Right) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) * density (rightRoots T) w ≤ ((chenFiber X T w (p2Right X Z)).card : ℝ) := by
  exact chen_fibers_of_relative_supply hε₀ hε₁
    (fun _ _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
    (fun X Z _ hq => cofactor_right_block X Z (mem_filter.mp hq).1)
    (fun _ _ _ _ hw hq => right_clean_of_cofactor hw (mem_filter.mp hq).1) hSupply

#print axioms mem_p2Right
#print axioms card_le_roughFiber_of_prime_cofactor_p2
#print axioms p2_chen_fibers_of_relative_supply

end Chen39AffineP2Transfer
