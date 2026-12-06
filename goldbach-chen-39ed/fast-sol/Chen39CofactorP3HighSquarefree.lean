import Chen39CofactorChenSquarefree

namespace Chen39CofactorP3HighSquarefree

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open Chen39CofactorChenCore Chen39CofactorChenTransfer ChenNearRightProductSquarefree
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree

set_option maxRecDepth 8192 in
/-- A fixed right support contained in the genuine cofactor family keeps its
own witnesses through the left Chen transfer and the six-form squarefree cut. -/
theorem squarefree_chen_fibers_of_relative_supply {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {F : ℕ → ℕ → Finset ℕ} (hF : ∀ X Z, F X Z ⊆ cofactorRight X Z)
    (hSupply : RelativeRoughSupply κ hardTargets F) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ hardTargets X, n ∉ E →
            let S := Chen39CofactorChenCore.chenFiber X n w (F X Z)
            let G := S.filter (fun q => Squarefree (fullProduct n q))
            (c * (X : ℝ) * density (rightRoots n) w ≤ (G.card : ℝ)) ∧
            (S.card : ℝ) / 2 ≤ (G.card : ℝ) := by
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hMain⟩ :=
    chen_fibers_of_relative_supply (targets := hardTargets) (F := F) hκ hκ₁
      (fun _ _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
      (fun X Z => (hF X Z).trans (cofactor_right_block X Z))
      (fun X Z _ _ hw hq => right_clean_of_cofactor hw (hF X Z hq))
      hSupply
  obtain ⟨A, hA, hDens⟩ := eventually_density_log
  let α := rankAlpha Q
  have hQ : 1 ≤ Q := by
    by_contra! h
    have : Q = 0 := by omega
    norm_num [this, rankAlpha] at hα
  have hα₁ : α ≤ 1 := by
    unfold α rankAlpha
    exact (div_le_one (by positivity : 0 < (Q : ℝ)^3)).mpr
      (one_le_pow₀ (Nat.one_le_cast.mpr hQ))
  have hCut := ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  refine ⟨Q, c / 2, ρ, hα, by positivity, hρ, hρ₁, ?_⟩
  filter_upwards [hMain, Chen39CofactorChenTransfer.scale_tends.eventually hDens,
    Chen39CofactorChenSquarefree.eventually_absorb hα hA hc, hCut,
    eventually_ge_atTop (480 : ℕ)] with X hMain hDens hAbs hCut hX B w Z
  obtain ⟨hW₁, hW₂, E, hE, hLower⟩ := hMain
  refine ⟨hW₁, hW₂, E, hE, ?_⟩
  intro n hn hGood S G
  let V := density (rightRoots n) w
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hZ : Z ≤ X := by
    unfold Z powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hX₁ hκ₁).trans_eq (Real.rpow_one _))
  have hwB : w ≤ B := hW₂.trans (hZ.trans (by dsimp only [B, scale]; omega))
  have hTarget := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
  have hBad := Chen39OneSidedSquarefree.loss (by omega : 120 ≤ X) (by omega : 0 < n)
    hTarget.2 hα hα₁ hCut S (by
      intro q hq
      obtain ⟨hqF, hqN, _, hChen, hp₀, hp₂⟩ := mem_filter.mp hq
      obtain ⟨_, _, _, _, _, hSq, _⟩ := mem_filter.mp (hF X Z hqF)
      exact ⟨hqN, hChen.1, clean_mono hW₁ hp₀, clean_mono hW₁ hp₂, hSq⟩)
  have hSmall : ((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card : ℝ) ≤
      (c / 2) * (X : ℝ) * V := (hBad.trans hAbs).trans
        (mul_le_mul_of_nonneg_left (hDens n w hwB) (by positivity))
  have hPart : (G.card : ℝ) + ((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card : ℝ) =
      (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct n q))
  have hMain : c * (X : ℝ) * V ≤ (S.card : ℝ) := hLower n hn hGood
  change (c / 2) * (X : ℝ) * V ≤ _ ∧ (S.card : ℝ) / 2 ≤ _
  constructor <;> linarith only [hSmall, hPart, hMain]

#print axioms squarefree_chen_fibers_of_relative_supply

end Chen39CofactorP3HighSquarefree
