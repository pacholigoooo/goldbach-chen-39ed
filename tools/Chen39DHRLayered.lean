import Chen39DHRSevenTransfer

/-! The same physical fiber retains the named factor bounds established by
the layered DHR/Selberg supply. The analytic input is the relative supply,
proved on paper using the fixed prime cofactor. -/

namespace Chen39DHRLayered

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open Chen39CofactorChenCore Chen39CofactorPrimeSieve Chen39DHRSevenTransfer
open ChenNearRightProductSquarefree
open scoped Classical Topology

noncomputable section

def rightSupport (X Z : ℕ) : Finset ℕ :=
  (cofactorRight X Z).filter fun q =>
    Clean (powerFloor X (1 / 25)) (q + 2) ∧
    Clean (powerFloor X (7 / 100)) (q + 6) ∧
    (q + 2).primeFactorsList.length ≤ 6

def LayeredSupply (κ : ℝ) : Prop := RelativeRoughSupply κ hardTargets rightSupport

def witnesses (X T Z w : ℕ) : Finset ℕ :=
  squarefreeFiber X T w (rightSupport X Z)

/-- The left endpoint is genuinely Chen and the full six-form product is
squarefree on at least half the transferred fiber. -/
theorem squarefree_three_six_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSupply : LayeredSupply κ) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := witnesses X T Z w
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (rightSupport X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) := by
  apply squarefree_transfer hκ hκ₁ _ _ _ hSupply
  · intro X Z q hq
    exact (mem_filter.mp (mem_filter.mp hq).1).1
  · intro _ _ _ _ hw hq
    exact right_clean_of_cofactor hw (mem_filter.mp hq).1
  · intro _ _ _ hq
    obtain ⟨_, _, _, _, _, hSF, _⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact hSF

theorem witness_shape {X T Z w q : ℕ} (hq : q ∈ witnesses X T Z w) :
    let p := T - q
    p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
    IsChen p ∧ Clean w p ∧ Clean w (p + 2) ∧ Clean Z q ∧ q % 6 = 5 ∧
    (∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u) ∧
    Squarefree (fullProduct T q) ∧
    Clean (powerFloor X (1 / 25)) (q + 2) ∧ Clean (powerFloor X (7 / 100)) (q + 6) ∧
    (q + 6).primeFactorsList.length ≤ 3 ∧ (q + 2).primeFactorsList.length ≤ 6 := by
  obtain ⟨hqChen, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqF, hqT, hp, hChen, hp₀, hp₂⟩ := mem_filter.mp hqChen
  obtain ⟨hqBase, hClean₂, hClean₆, hvCap⟩ := mem_filter.mp hqF
  obtain ⟨hqW, hqClean, _, _, htCap, _, hCofactor⟩ := mem_filter.mp hqBase
  have hSix : q % 6 = 5 := by
    obtain ⟨u, _, _, hu, _, hqu⟩ := hCofactor
    omega
  exact ⟨Nat.sub_add_cancel hqT, hp, hqW, hChen, hp₀, hp₂, hqClean, hSix,
    hCofactor, hSF, hClean₂, hClean₆, htCap, hvCap⟩

/-- A weaker quadratic threshold already gives positive numerical margin.
This form counts ordered distinct marks and divides by two. -/
theorem quadratic_threshold {α : Type*} (s : Finset α) (z : α → ℝ) {M S : ℝ}
    (hM : 0 ≤ M) (hMS : M ≤ S) (hz : ∀ r ∈ s, 0 ≤ z r ∧ z r ≤ M)
    (hS : S ≤ ∑ r ∈ s, z r) :
    S * (S - M) / 2 ≤ (∑ rs ∈ s.offDiag, z rs.1 * z rs.2) / 2 := by
  classical
  have hSq : (∑ r ∈ s, z r ^ 2) ≤ (∑ r ∈ s, z r) * M := calc
    _ ≤ ∑ r ∈ s, z r * M := by
      apply Finset.sum_le_sum
      intro r hr
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hz r hr).2 (hz r hr).1
    _ = _ := (Finset.sum_mul ..).symm
  have hprod : (∑ rs ∈ s ×ˢ s, z rs.1 * z rs.2) = (∑ r ∈ s, z r)^2 := by
    rw [Finset.sum_product, pow_two, Finset.sum_mul_sum]
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s)] at hprod
  have hdiag : (∑ rs ∈ s.diag, z rs.1 * z rs.2) = ∑ r ∈ s, z r ^ 2 := by
    simp [Finset.diag, Function.diag, pow_two]
  rw [hdiag] at hprod
  have hMono := mul_le_mul hS (sub_le_sub_right hS M) (sub_nonneg.mpr hMS)
    (hM.trans (hMS.trans hS))
  nlinarith only [hSq, hprod, hMono]

theorem numeric_quadratic_threshold {α : Type*} (s : Finset α) (z : α → ℝ)
    (hz : ∀ r ∈ s, 0 ≤ z r ∧ z r ≤ 207 / 247)
    (hS : (729 / 247 : ℝ) ≤ ∑ r ∈ s, z r) :
    (190269 / 61009 : ℝ) ≤ (∑ rs ∈ s.offDiag, z rs.1 * z rs.2) / 2 := by
  simpa only [show (729 / 247 : ℝ) * (729 / 247 - 207 / 247) / 2 = 190269 / 61009 by
    norm_num] using quadratic_threshold s z (by norm_num) (by norm_num) hz hS

#print axioms squarefree_three_six_transfer
#print axioms witness_shape
#print axioms quadratic_threshold
#print axioms numeric_quadratic_threshold

end
end Chen39DHRLayered
