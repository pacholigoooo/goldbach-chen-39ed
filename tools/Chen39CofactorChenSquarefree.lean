import Chen39CofactorChenTransfer

/-! Squarefreeness of the entire six-form product on the same hard
targets as the prime cofactor and genuine Chen left endpoint. -/

namespace Chen39CofactorChenSquarefree

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open Chen39CofactorChenCore Chen39CofactorChenTransfer ChenNearRightProductSquarefree
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def fullSquarefreeChen (X T Z w : ℕ) : Finset ℕ :=
  (commonChen X T Z w).filter (fun q => Squarefree (fullProduct T q))

private theorem eventually_absorb {α A c : ℝ} (hα : 0 < α) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop,
      let L := Real.log ((3 * scale X : ℕ) : ℝ)
      (64 / α + 12) * (X : ℝ)^(1 - α) ≤ (c / 2) * (X : ℝ) * (A / L^6) := by
  let C := 64 / α + 12
  have hC : 0 < C := by unfold C; positivity
  let e := (c * A) / (2 * C * (3 : ℝ)^α)
  have he : 0 < e := by unfold e; positivity
  have hLog := Chen39CofactorChenTransfer.scale_tends.eventually
    (ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (ChenPrescribedProgressions.log_power_le 6 hα he))
  filter_upwards [hLog, eventually_ge_atTop (480 : ℕ)] with X hLog hX L
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [scale]; omega))
  have hN : (scale X : ℝ) ≤ X := by exact_mod_cast (show scale X ≤ X by unfold scale; omega)
  have hPow : L^6 ≤ (c * A / (2 * C)) * (X : ℝ)^α := calc
    _ ≤ e * ((3 * scale X : ℕ) : ℝ)^α := hLog
    _ = (c * A / (2 * C)) * (scale X : ℝ)^α := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg (scale X))]
      unfold e
      field_simp [show (3 : ℝ)^α ≠ 0 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hN hα.le) (by positivity)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hL 6)).mpr
  calc
    _ ≤ (C * (X : ℝ)^(1 - α)) * ((c * A / (2 * C)) * (X : ℝ)^α) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = ((c / 2) * (X : ℝ)) * A := by
      have hXeq : (X : ℝ)^(1 - α) * (X : ℝ)^α = X := by
        rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
      change (C * (X : ℝ)^(1 - α)) * ((c * A / (2 * C)) * (X : ℝ)^α) = _
      rw [show (C * (X : ℝ)^(1 - α)) * ((c * A / (2 * C)) * (X : ℝ)^α) =
        (C * (c * A / (2 * C))) * ((X : ℝ)^(1 - α) * (X : ℝ)^α) by ring, hXeq]
      field_simp [hC.ne']

set_option maxRecDepth 8192 in
theorem squarefree_cofactor_chens_of_richert_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hRichert : RichertSupply ε₀) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            (c * (X : ℝ) * density (rightRoots T) w ≤ ((fullSquarefreeChen X T Z w).card : ℝ)) ∧
            ((commonChen X T Z w).card : ℝ) / 2 ≤ ((fullSquarefreeChen X T Z w).card : ℝ) := by
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ', hMain⟩ := cofactor_chens_of_richert_supply hε₀ hε₁ hRichert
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
  refine ⟨Q, c / 2, ρ, hα, by positivity, hρ, hρ', ?_⟩
  filter_upwards [hMain, Chen39CofactorChenTransfer.scale_tends.eventually hDens,
    eventually_absorb hα hA hc, hCut, eventually_ge_atTop (480 : ℕ)] with
    X hMain hDens hAbs hCut hX B w Z
  obtain ⟨hW₁, hW₂, E, hE, hLower⟩ := hMain
  refine ⟨hW₁, hW₂, E, hE, ?_⟩
  intro T hT hGood
  let S := commonChen X T Z w
  let V := density (rightRoots T) w
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hZ : Z ≤ X := by
    unfold Z powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hX₁ hε₁).trans_eq (Real.rpow_one _))
  have hwB : w ≤ B := hW₂.trans (hZ.trans (by dsimp only [B, scale]; omega))
  have hTarget := mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1
  have hBad := Chen39OneSidedSquarefree.loss (by omega : 120 ≤ X) (by omega : 0 < T)
    hTarget.2 hα hα₁ hCut S (by
      intro q hq
      obtain ⟨hRight, hqT, _, hChen, hp₀, hp₂⟩ := mem_filter.mp hq
      obtain ⟨_, _, _, _, _, hSq, _⟩ := mem_filter.mp hRight
      exact ⟨hqT, hChen.1, clean_mono hW₁ hp₀, clean_mono hW₁ hp₂, hSq⟩)
  have hSmall : ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
      (c / 2) * (X : ℝ) * V := (hBad.trans hAbs).trans (mul_le_mul_of_nonneg_left
        (hDens T w hwB) (by positivity))
  have hPart : ((fullSquarefreeChen X T Z w).card : ℝ) +
      ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct T q))
  have hMain : c * (X : ℝ) * V ≤ (S.card : ℝ) := hLower T hT hGood
  change (c / 2) * (X : ℝ) * V ≤ _ ∧ (S.card : ℝ) / 2 ≤ _
  constructor <;> linarith only [hSmall, hPart, hMain]

#print axioms squarefree_cofactor_chens_of_richert_supply

end Chen39CofactorChenSquarefree
