import Chen39FareyLowRows
import Chen39FareyTrueTransfer

namespace Chen39FareyPhysicalRows

open Finset Filter ArithmeticFunction Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open QuantRowsToJoint39FourMoment Chen39FareyDetector Chen39FareyRows
open Chen39FareyLowRows Chen39FareyPhysical Chen39FareyTrueTransfer
open private Chen39FareyPhysical.geometry from Chen39FareyPhysical
open scoped Classical Topology
noncomputable section

def rowCount (X Z h n : ℕ) : ℕ :=
  ((support X Z).filter fun q => h∣(n-q)*(n-q+2)).card

def signedRows (X Z D Y : ℕ) (w : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, (w d/d)*∑ k ∈ d.divisors.filter (fun k => k≤Y),
    ∑ h ∈ k.divisors, (moebius (k/h):ℝ)*
      (((h:ℝ)*((roots (d/h)).card:ℝ))*(rowCount X Z h n:ℝ))

theorem congruence_card {X Z n h : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (hh : 0<h) :
    congruenceMass h (rightData X Z) n = (rowCount X Z h n:ℂ) := by
  let S := (support X Z).filter fun q => h∣(n-q)*(n-q+2)
  have hq (q : Fin (2*X+1)) (hq : rightData X Z q≠0) : (q:ℕ)∈support X Z := by
    by_contra hz
    simp [rightData,hz] at hq
  rw [congruence_physical hh (rightData X Z) (fun q h => (Chen39FareyPhysical.geometry hX hn (hq q h)).1)]
  have he : (range (2*X+1)).filter (fun q => q∈S) = S := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp
      (fun h => mem_range.mpr (Chen39FareyPhysical.geometry hX hn (mem_filter.mp h).1).2.2))
  calc _ = ∑ q : Fin (2*X+1), if (q:ℕ)∈S then (1:ℂ) else 0 := by
          apply sum_congr rfl
          intro q _
          simp only [S,mem_filter,rightData]
          split <;> simp_all
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => if q∈S then (1:ℂ) else 0),←sum_filter,he]
      simp [rowCount,S]

theorem physical_row_identity {X Z D Y n : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (w : ℕ→ℝ) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    lowValue X Z D Y w n = signedRows X Z D Y w n := by
  have H := low_ap_identity D Y (fun d => (w d:ℂ)) (rightData X Z) n
    (fun d hd h => hsf d hd (fun hz => h (by simp [hz])))
  have he : (∑ d ∈ Icc 1 D, ((w d:ℂ)/(d:ℂ))*∑ k ∈ d.divisors.filter (fun k => k≤Y),
      ∑ h ∈ k.divisors, (moebius (k/h):ℂ)*
        (((h:ℂ)*((roots (d/h)).card:ℂ))*congruenceMass h (rightData X Z) n)) =
      (signedRows X Z D Y w n:ℂ) := by
    unfold signedRows
    push_cast
    apply sum_congr rfl
    intro d _
    congr 1
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro h hh
    rw [congruence_card hX hn (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hh).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2))]
  exact congrArg Complex.re (H.trans he)

/-- A one-sided real inequality in the actual finite arithmetic-progression
counts suffices for the unmodified statement, including power-saving exceptions. -/
theorem frozen_of_actual_rows {κ θ a σ J : ℝ} (hκ : 0<κ) (hκ₁ : κ≤1) (hθ : 0<θ)
    (ha : 0<a) (hσ : 0<σ) (hJ : 0<J)
    (hs : ∀ᶠ X : ℕ in atTop, ∃ (D : ℕ) (w : ℕ→ℝ) (E : Finset ℕ), 0<D ∧ D^2≤X ∧
      (∀ d∈Icc 1 D, |w d|≤1) ∧ (∀ d∈Icc 1 D, w d≠0 → Squarefree d) ∧
      LowerWeights D (powerFloor X κ) w ∧ (E.card:ℝ)≤J*(X:ℝ)^(1-σ) ∧
      ∀ n ∈ ChenPowerRows.window X, n∉E →
        2*a*(X:ℝ)*density (rightRoots n) (powerFloor X κ) ≤
          signedRows X (powerFloor X κ) D (powerFloor X θ) w n) :
    FrozenRightBound := by
  apply frozen_of_low hκ hκ₁ hθ
  refine ⟨a,σ,J,ha,hσ,hJ,?_⟩
  filter_upwards [hs,eventually_ge_atTop (120:ℕ)] with X h hX
  obtain ⟨D,w,E,hD,hDX,hw,hsf,hl,hE,hr⟩ := h
  refine ⟨D,w,E,hD,hDX,hw,hsf,hl,hE,?_⟩
  intro n hn he
  rw [physical_row_identity hX hn w hsf]
  exact hr n hn he

#print axioms physical_row_identity
#print axioms frozen_of_actual_rows

end
end Chen39FareyPhysicalRows
