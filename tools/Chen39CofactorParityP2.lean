import Chen39CofactorChenSquarefree
import QuantRowsToJoint39OneSideP2

/-! Finite Chen switching weights and the same-window genuine-left
    interface for a prime right cofactor and a \(P_2\) right shift. -/
namespace Chen39CofactorParityP2

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open QuantRowsToJoint39OneSideP2 ChenNearRightProductSquarefree
open Chen39CofactorChenCore Chen39CofactorChenTransfer Chen39CofactorPrimeSieve
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree

private theorem switched_has_mark {B t : ℕ} (hSF : Squarefree t) (h : SwitchedTriple B t) :
    1 ≤ (cubeMarks B t).card := by
  obtain ⟨a,b,c,hp,_,_,ha,_,_,_,he⟩ := h
  have hd : a ∣ t := by
    rw [he]
    exact (dvd_mul_right a b).trans (dvd_mul_right (a * b) c)
  apply card_pos.mpr
  exact ⟨a, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hSF.ne_zero⟩,ha⟩⟩

/-- One cube-root mark costs half, and the ordered switched triple costs
    the other half. The signed weight is bounded by the true P₂ indicator. -/
theorem switch_weight_le_indicator {B t : ℕ} (hB : t ≤ B) (hSF : Squarefree t) :
    (1 : ℝ) - ((cubeMarks B t).card : ℝ) / 2 - (if SwitchedTriple B t then 1 else 0) / 2 ≤
      (if t.primeFactorsList.length ≤ 2 then 1 else 0) := by
  by_cases hP : t.primeFactorsList.length ≤ 2
  · rw [ite_eq_left hP]
    have hMark := Nat.cast_nonneg (α := ℝ) (cubeMarks B t).card
    split_ifs <;> linarith only [hMark]
  · rw [ite_eq_right hP]
    by_cases hSwitch : SwitchedTriple B t
    · rw [ite_eq_left hSwitch]
      have hMark : (1 : ℝ) ≤ ((cubeMarks B t).card : ℝ) := by
        exact_mod_cast switched_has_mark hSF hSwitch
      linarith only [hMark]
    · rw [ite_eq_right hSwitch]
      have hMark : (2 : ℝ) ≤ ((cubeMarks B t).card : ℝ) := by
        exact_mod_cast (switch_or_two_marks hB hSF (lt_of_not_ge hP)).resolve_left hSwitch
      linarith only [hMark]

noncomputable def p2Right (X Z : ℕ) : Finset ℕ :=
  (cofactorRight X Z).filter fun q => (q + 6).primeFactorsList.length ≤ 2

def P2Supply (η : ℝ) : Prop := RelativeRoughSupply η hardTargets p2Right

noncomputable def fullP2Chen (X T Z w : ℕ) : Finset ℕ :=
  (chenFiber X T w (p2Right X Z)).filter fun q => Squarefree (fullProduct T q)

theorem full_p2_chen_mem {X T Z w q : ℕ} (hq : q ∈ fullP2Chen X T Z w) :
    q ≤ T ∧ q ∈ Ioc (scale X) (2 * scale X) ∧ T - q ∈ Ioc (scale X) (2 * scale X) ∧
      IsChen (T - q) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) ∧
      Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
      (q + 6).primeFactorsList.length ≤ 2 ∧ Squarefree (fullProduct T q) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u := by
  obtain ⟨hChen,hSq⟩ := mem_filter.mp hq
  obtain ⟨hP₂,hqT,hpBlock,hp,hp₀,hp₂⟩ := mem_filter.mp hChen
  obtain ⟨hR,hΩ⟩ := mem_filter.mp hP₂
  obtain ⟨hqBlock,hq₀,hq₂,hq₆,_,_,hu⟩ := mem_filter.mp hR
  exact ⟨hqT,hqBlock,hpBlock,hp,hp₀,hp₂,hq₀,hq₂,hq₆,hΩ,hSq,hu⟩

/-- A genuine prime value of the right shift on arbitrarily large scales
    forces arbitrarily large prime pairs in two fixed linear forms. -/
theorem unbounded_prime_pair_of_prime_shifts {Z : ℕ → ℕ}
    (h : ∀ X₀ : ℕ, ∃ X ≥ X₀, ∃ q ∈ cofactorRight X (Z X), (q + 6).Prime) :
    ∀ H : ℕ, ∃ u : ℕ, H < u ∧ u.Prime ∧ (5 * u - 2).Prime := by
  intro H
  obtain ⟨X,hX,q,hq,hPrime⟩ := h (6 * H)
  obtain ⟨_,_,_,_,_,_,u,hu,_,_,huPrime,hqU⟩ := mem_filter.mp hq
  have huLow := (mem_Ioc.mp hu).1
  have hShift : 5 * u - 2 = q + 6 := by omega
  exact ⟨u,by omega,huPrime,hShift.symm ▸ hPrime⟩

set_option maxRecDepth 8192 in
/-- The right supply is a purely one-sided analytic input. The actual left
    Chen endpoint and the full six-form squarefreeness keep the same q. -/
theorem squarefree_chen_p2_of_supply {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hSupply : P2Supply ε₀) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X ε₀
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            (c * (X : ℝ) * density (rightRoots T) w ≤ ((fullP2Chen X T Z w).card : ℝ)) ∧
            ((chenFiber X T w (p2Right X Z)).card : ℝ) / 2 ≤ ((fullP2Chen X T Z w).card : ℝ) := by
  have hSubset (X Z : ℕ) : p2Right X Z ⊆ cofactorRight X Z := filter_subset ..
  obtain ⟨Q,c,ρ,hα,hc,hρ,hρ',hMain⟩ := chen_fibers_of_relative_supply hε₀ hε₁
    (fun _ _ h => (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
    (fun X Z => (hSubset X Z).trans (cofactor_right_block X Z))
    (fun X Z _ _ hw hq => right_clean_of_cofactor hw (hSubset X Z hq)) hSupply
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
  let S := chenFiber X T w (p2Right X Z)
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
      obtain ⟨_,_,_,_,_,hSq,_⟩ := mem_filter.mp (hSubset X Z hRight)
      exact ⟨hqT,hChen.1,clean_mono hW₁ hp₀,clean_mono hW₁ hp₂,hSq⟩)
  have hSmall : ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
      (c / 2) * (X : ℝ) * V := (hBad.trans hAbs).trans (mul_le_mul_of_nonneg_left
        (hDens T w hwB) (by positivity))
  have hPart : ((fullP2Chen X T Z w).card : ℝ) +
      ((S.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct T q))
  have hMass : c * (X : ℝ) * V ≤ (S.card : ℝ) := hLower T hT hGood
  change (c / 2) * (X : ℝ) * V ≤ _ ∧ (S.card : ℝ) / 2 ≤ _
  constructor <;> linarith only [hSmall,hPart,hMass]

#print axioms switch_weight_le_indicator
#print axioms full_p2_chen_mem
#print axioms unbounded_prime_pair_of_prime_shifts
#print axioms squarefree_chen_p2_of_supply

end Chen39CofactorParityP2
