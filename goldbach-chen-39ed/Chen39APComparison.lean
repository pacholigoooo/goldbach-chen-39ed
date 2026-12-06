import Chen39PhysicalRowStability

namespace Chen39APComparison

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open QuantRowsToJoint39FourMoment Chen39FareyPhysical Chen39FareyPhysicalRows
open Chen39PhysicalRowKernel Chen39PhysicalRowStability
open scoped Classical Topology
noncomputable section

/-- The comparison statistic may depend on n. Its aggregate error is paid
only once per modulus h, after summing the actual admissible root classes. -/
theorem frozen_of_comparison {κ θ a σ J : ℝ} (hκ : 0<κ) (hκ₁ : κ≤1) (hθ : 0<θ)
    (ha : 0<a) (hσ : 0<σ) (hJ : 0<J)
    (hs : ∀ᶠ X : ℕ in atTop,
      ∃ (D : ℕ) (w : ℕ→ℝ) (E : Finset ℕ) (model : ℕ→ℕ→ℝ),
      0<D ∧ D^2≤X ∧ (∀ d∈Icc 1 D, |w d|≤1) ∧
      (∀ d∈Icc 1 D, w d≠0 → Squarefree d) ∧ LowerWeights D (powerFloor X κ) w ∧
      (E.card:ℝ)≤J*(X:ℝ)^(1-σ) ∧ ∀ n ∈ ChenPowerRows.window X, n∉E →
        let Z := powerFloor X κ
        let Y := powerFloor X θ
        let H := a*(X:ℝ)*density (rightRoots n) Z
        3*H ≤ mix D Y w (model n) ∧
        (harmonic D:ℝ)^4*(∑ h∈Icc 1 Y,|(rowCount X Z h n:ℝ)-model n h|) ≤ H) :
    FrozenRightBound := by
  apply frozen_of_actual_rows hκ hκ₁ hθ ha hσ hJ
  filter_upwards [hs] with X h
  obtain ⟨D,w,E,M,hD,hDX,hw,hsf,hLow,hE,hM⟩ := h
  refine ⟨D,w,E,hD,hDX,hw,hsf,hLow,hE,?_⟩
  intro n hn he
  let Z := powerFloor X κ
  let Y := powerFloor X θ
  let H := a*(X:ℝ)*density (rightRoots n) Z
  let R := fun h => (rowCount X Z h n:ℝ)
  have herr := row_error D Y w R (M n) hw hsf
  obtain ⟨hp,hb⟩ := hM n hn he
  change 3*H ≤ mix D Y w (M n) at hp
  have hlo := (abs_le.mp (herr.trans hb)).1
  change -H ≤ mix D Y w R-mix D Y w (M n) at hlo
  change 2*a*(X:ℝ)*density (rightRoots n) Z ≤ mix D Y w R
  dsimp only [H] at hp hlo
  linarith only [hp,hlo]

#print axioms frozen_of_comparison

end
end Chen39APComparison
