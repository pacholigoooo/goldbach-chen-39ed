import Chen39CofactorP3Budget
import Chen39CofactorP3RowContext
import Chen39CofactorP3Lower
import Chen39CofactorP3Upper
import Chen39CofactorP3Mertens

namespace Chen39CofactorP3Assembly

open Finset FareyBrun GoldbachRoughFifth Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorP4Hybrid Chen39CofactorP4Rank Chen39CofactorP3Radii Chen39CofactorP3Weights
open Chen39CofactorP3Lower Chen39CofactorP3Budget Chen39CofactorP3RowContext Chen39LinearSieveAudit
open scoped Classical
noncomputable section

open private Chen39CofactorP4Supply.accepts Chen39CofactorP4Supply.rowLength
  Chen39CofactorP4Supply.totalError from Chen39CofactorP4Supply
open private Chen39CofactorRoughSupply.unitProduct Chen39CofactorRoughSupply.unitProduct_nonneg
  from Chen39CofactorRoughSupply

set_option maxHeartbeats 1800000 in
/-- The actual affine row has this signed lower bound whenever the real
baseline and marked densities leave the stated relative margin. -/
theorem exists_fixed_band_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ {B y X n a K D : ℕ}, B₀ ≤ B → 7 ≤ y → y < B →
      480 ≤ X → a < 210 → a.Coprime 210 →
      210 * y ^ (8 * (K + 2)) * lowerLevel B ≤ D →
      ∀ m : ℝ, 0 ≤ m → m * bandDensity y (lowerCut B) ≤
        (amplitude * (Real.log 2 / 3) - ε) * bandDensity y (lowerCut B) -
          (Real.exp Real.eulerMascheroniConstant + ε) * markedMain y B →
      let H := Chen39CofactorP4Supply.rowLength X
      let V := Chen39CofactorRoughSupply.unitProduct n y
      let J := Chen39CofactorP4Supply.totalError X (B ^ 36) D
      let e := lowRankError K
      (m * bandDensity y (lowerCut B) - (Real.exp e - 1 + e * Real.exp e)) * (H * V) -
        (8 + 2 * (blockCount y : ℝ)) * J ≤
        chargedMass B (survivors y (lowerCut B) (wheelRow 210 a (X / 6) (7 * X / 40)) (Chen39CofactorP4Supply.accepts n y)) := by
  obtain ⟨L₀, hLower⟩ := cofactor_band_lower_at_three hε
  obtain ⟨U₀, hUpper⟩ := Chen39CofactorP3Upper.cofactor_upper_two hε
  refine ⟨max 2 (max L₀ U₀), ?_⟩
  intro B y X n a K D hB₀ hy hyB hX ha haC hLevel m hm hMargin H V J e
  let A := wheelRow 210 a (X / 6) (7 * X / 40)
  let l := amplitude * (Real.log 2 / 3) - ε
  let v := Real.exp Real.eulerMascheroniConstant + ε
  have hB : 2 ≤ B := (le_max_left _ _).trans hB₀
  have hL₀ : L₀ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB₀)
  have hU₀ : U₀ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB₀)
  obtain ⟨upper, M, hI, hw, hMV, hM, hGap, hLowerError, hUpperError⟩ :=
    finite_p3_row_context (K := K) (n := n) hB hy hyB hX ha haC hLevel
  let w := fun u => bvPrimeWeight u * upper u
  have hLow : l * M * bandDensity y (lowerCut B) - J ≤
      ∑ u ∈ A, if Nat.Coprime (bandProduct y (lowerCut B)) (5 * u - 2) then w u else 0 :=
    (sub_le_sub_left hLowerError _).trans (hLower B hL₀ y A w M hw hM)
  have hRow (i : Fin 5) (r : ℕ) (_hr : r ∈ marks B i) :
      upperObserved y B i A w r ≤
        v * M * progressionDensity r * bandDensity y (upperCut B i) +
          upperRemainder y B i A w M r := by
    have hCut : B ≤ upperCut B i := by
      unfold upperCut
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < B by omega) (upper_exp_pos i)
    have hProd : 0 ≤ M * progressionDensity r :=
      mul_nonneg hM (by change 0 ≤ ((r.totient : ℝ))⁻¹; positivity)
    have h := hUpper (upperCut B i) (hU₀.trans hCut) y (A.filter (fun u => r ∣ 5 * u - 2))
      w (M * progressionDensity r) hw hProd
    have hOrder : M * progressionDensity r * (v * bandDensity y (upperCut B i)) =
        v * M * progressionDensity r * bandDensity y (upperCut B i) := by ring
    change _ ≤ M * progressionDensity r * (v * bandDensity y (upperCut B i)) + _ at h
    rw [hOrder] at h
    exact h
  have hJ : 0 ≤ J := by
    unfold J Chen39CofactorP4Supply.totalError
    exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (classError_nonneg ..))
  have hMass := finite_charged_budget hB A upper (Chen39CofactorP4Supply.accepts n y) hI hJ
    (fun i r => upperRemainder y B i A w M r) hLow hRow hUpperError
  have hMain : m * bandDensity y (lowerCut B) * (H * V) ≤
      l * M * bandDensity y (lowerCut B) - v * M * markedMain y B := calc
    _ ≤ m * bandDensity y (lowerCut B) * M :=
      mul_le_mul_of_nonneg_left hMV
        (mul_nonneg hm (Chen39CofactorP3Mertens.bandDensity_pos y (lowerCut B)).le)
    _ ≤ (l * bandDensity y (lowerCut B) - v * markedMain y B) * M :=
      mul_le_mul_of_nonneg_right hMargin hM
    _ = l * M * bandDensity y (lowerCut B) - v * M * markedMain y B := by ring
  have hGap' : smallGap A bvPrimeWeight upper (Chen39CofactorP4Supply.accepts n y) ≤
      H * V * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (blockCount y : ℝ)) * J := hGap
  change (m * bandDensity y (lowerCut B) - (Real.exp e - 1 + e * Real.exp e)) * (H * V) -
      (8 + 2 * (blockCount y : ℝ)) * J ≤
        chargedMass B (survivors y (lowerCut B) A (Chen39CofactorP4Supply.accepts n y))
  linear_combination (norm := ring_nf) hMass + hMain + hGap'
  exact le_rfl

#print axioms exists_fixed_band_budget

end
end Chen39CofactorP3Assembly
