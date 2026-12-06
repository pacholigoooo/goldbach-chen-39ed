import Chen39CofactorParityP2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
The prime in the fixed-five window can be placed on the other affine
form. The transfer retains the same true left Chen endpoint.
-/
namespace Chen39CofactorDualTransfer

open Finset Filter ArithmeticFunction ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open ChenNearRightProductSquarefree
open Chen39CofactorChenCore Chen39CofactorChenTransfer Chen39CofactorPrimeSieve
open Chen39CofactorParityP2
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree

noncomputable def dualRight (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun q =>
    Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧ (q + 6).Prime ∧
      Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ 1 < u ∧ u % 30 = 11 ∧ Clean Z u ∧
        u.primeFactorsList.length ≤ 2 ∧ q + 8 = 5 * u

def DualSupply (η : ℝ) : Prop := RelativeRoughSupply η hardTargets dualRight

noncomputable def fullDualChen (X T Z w : ℕ) : Finset ℕ :=
  (chenFiber X T w (dualRight X Z)).filter fun q => Squarefree (fullProduct T q)

/-- The prime cofactor and its almost-prime replacement occupy the
    same physical row. -/
theorem fixed_five_left_wheel {T q u : ℕ} (h₆ : T % 6 = 4)
    (h₅ : T % 5 = 1 ∨ T % 5 = 4) (hqT : q ≤ T) (hu : u % 30 = 11)
    (hFact : q + 8 = 5 * u) :
    q % 30 = 17 ∧ ((T - q) % 30 = 17 ∨ (T - q) % 30 = 29) ∧
      ¬ (2 ∣ T - q) ∧ ¬ (3 ∣ T - q) ∧ ¬ (5 ∣ T - q) ∧
      ¬ (2 ∣ T - q + 2) ∧ ¬ (3 ∣ T - q + 2) ∧ ¬ (5 ∣ T - q + 2) := by
  have hT : T % 30 = 4 ∨ T % 30 = 16 := by omega
  have hq : q % 30 = 17 := by omega
  have hp : (T - q) % 30 = 17 ∨ (T - q) % 30 = 29 := by omega
  refine ⟨hq,hp,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- The other right branch forces a factor 5 in the left Chen shift.
    It cannot use the unadjusted left-clean convolution. -/
theorem forced_five_blocks_clean_left {T q w : ℕ} (hT : T % 30 = 16)
    (hq : q % 30 = 23) (hle : q ≤ T) (hw : 5 ≤ w) :
    5 ∣ T - q + 2 ∧ ¬ Clean w (T - q + 2) := by
  have hd : 5 ∣ T - q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  exact ⟨hd, fun h => h 5 (Nat.mem_primesLE.mpr ⟨hw,by decide⟩) hd⟩

private theorem dual_right_clean {X Z q w : ℕ} (hw : w ≤ Z) (hq : q ∈ dualRight X Z) :
    RightClean w q := by
  obtain ⟨_,h₀,h₂,h₆,_,_,u,_,_,_,_,hu,_,he⟩ := mem_filter.mp hq
  intro ell hEll h7
  refine ⟨clean_mono hw h₀ ell hEll,clean_mono hw h₂ ell hEll,clean_mono hw h₆ ell hEll,?_⟩
  rw [he]
  intro hDiv
  rcases (Nat.prime_of_mem_primesLE hEll).dvd_mul.mp hDiv with h | h
  · have hh := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  · exact clean_mono hw hu ell hEll h

theorem full_dual_chen_mem {X T Z w q : ℕ} (hq : q ∈ fullDualChen X T Z w) :
    q ≤ T ∧ q ∈ Ioc (scale X) (2 * scale X) ∧ T - q ∈ Ioc (scale X) (2 * scale X) ∧
      IsChen (T - q) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) ∧
      Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧ (q + 6).Prime ∧
      (q + 8).primeFactorsList.length ≤ 3 ∧ Squarefree (fullProduct T q) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ 1 < u ∧ u % 30 = 11 ∧ Clean Z u ∧
        u.primeFactorsList.length ≤ 2 ∧ q + 8 = 5 * u := by
  obtain ⟨hChen,hSq⟩ := mem_filter.mp hq
  obtain ⟨hR,hqT,hpBlock,hp,hp₀,hp₂⟩ := mem_filter.mp hChen
  obtain ⟨hqBlock,hq₀,hq₂,hq₆,ht,_,u,hu,hU,hu₁,hmod,hClean,hΩ,hEq⟩ := mem_filter.mp hR
  have hΩ₈ : (q + 8).primeFactorsList.length ≤ 3 := by
    rw [hEq, ← cardFactors_apply, cardFactors_mul (by decide : (5 : ℕ) ≠ 0) (by omega : u ≠ 0),
      cardFactors_apply_prime (by decide : Nat.Prime 5), cardFactors_apply]
    omega
  exact ⟨hqT,hqBlock,hpBlock,hp,hp₀,hp₂,hq₀,hq₂,hq₆,ht,hΩ₈,hSq,u,hu,hU,hu₁,hmod,hClean,hΩ,hEq⟩

set_option maxRecDepth 8192 in
theorem squarefree_dual_of_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hSupply : DualSupply ε₀) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            (c * (X : ℝ) * density (rightRoots T) w ≤ ((fullDualChen X T Z w).card : ℝ)) ∧
            ((chenFiber X T w (dualRight X Z)).card : ℝ) / 2 ≤ ((fullDualChen X T Z w).card : ℝ) := by
  obtain ⟨Q,c,ρ,hα,hc,hρ,hρ',hMain⟩ := chen_fibers_of_relative_supply hε₀ hε₁
    (fun _ _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
    (fun _ _ => filter_subset ..) (fun _ _ _ _ hw hq => dual_right_clean hw hq) hSupply
  obtain ⟨A,hA,hDens⟩ := eventually_density_log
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
  refine ⟨Q,c/2,ρ,hα,by positivity,hρ,hρ',?_⟩
  filter_upwards [hMain, Chen39CofactorChenTransfer.scale_tends.eventually hDens,
    Chen39CofactorChenSquarefree.eventually_absorb hα hA hc, hCut, eventually_ge_atTop (480 : ℕ)] with
    X hMain hDens hAbs hCut hX B w Z
  obtain ⟨hW₁,hW₂,E,hE,hLower⟩ := hMain
  refine ⟨hW₁,hW₂,E,hE,?_⟩
  intro T hT hGood
  let S := chenFiber X T w (dualRight X Z)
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
      obtain ⟨hRight,hqT,_,hChen,hp₀,hp₂⟩ := mem_filter.mp hq
      obtain ⟨_,_,_,_,_,hSq,_⟩ := mem_filter.mp hRight
      exact ⟨hqT,hChen.1,clean_mono hW₁ hp₀,clean_mono hW₁ hp₂,hSq⟩)
  have hSmall : ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
      (c / 2) * (X : ℝ) * V := (hBad.trans hAbs).trans (mul_le_mul_of_nonneg_left
        (hDens T w hwB) (by positivity))
  have hPart : ((fullDualChen X T Z w).card : ℝ) +
      ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct T q))
  have hMass : c * (X : ℝ) * V ≤ (S.card : ℝ) := hLower T hT hGood
  change (c / 2) * (X : ℝ) * V ≤ _ ∧ (S.card : ℝ) / 2 ≤ _
  constructor <;> linarith only [hSmall,hPart,hMass]

#print axioms fixed_five_left_wheel
#print axioms forced_five_blocks_clean_left
#print axioms full_dual_chen_mem
#print axioms squarefree_dual_of_supply

end Chen39CofactorDualTransfer
