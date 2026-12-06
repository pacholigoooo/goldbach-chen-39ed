import Chen39CofactorPrimeBandsUniform
import Chen39CofactorP3Absorption
import Chen39CofactorP3Closure
import Chen39FiveBandMain

/-! Use one fixed rank for the scalar five-band margin, the actual
weighted absorption, and the large-factor thinning. -/

namespace Chen39CofactorP3LargeFactor

open Filter Finset
open Chen39CofactorP3Radii Chen39CofactorP3Lower Chen39CofactorP3Budget
open Chen39CofactorP4Hybrid Chen39CofactorP3Absorption Chen39CofactorP3Closure
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorP3Witness
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology

/-- This is the sole scalar input for the five high sieve segments. -/
def SegmentMargin (ε m : ℝ) (K : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let y := lowCut X K
    let B := richertBase X
    m * bandDensity y (lowerCut B) ≤
      (amplitude * (Real.log 2 / 3) - ε) * bandDensity y (lowerCut B) -
        (Real.exp Real.eulerMascheroniConstant + ε) * markedMain y B

theorem eventually_richert_supply_of_segment_margin {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hMargin : ∀ᶠ K : ℕ in atTop, SegmentMargin ε m K) :
    ∀ᶠ K : ℕ in atTop, RichertSupply (lowExponent K) := by
  filter_upwards [hMargin,eventually_richert_absorb hm] with K hMargin hAbs
  obtain ⟨c,hc,hAbs⟩ := hAbs
  exact richert_supply_of_uniform_charged_mass K
    (uniform_charged_mass_of_eventual_scale hε hm.le hc hMargin
      (hAbs.mono (fun _ h n _ => h n)))

/-- One fixed rank gives squarefree simultaneous witnesses and a prime
factor exceeding the cube-root exponent by a fixed amount. -/
theorem large_factor_witnesses_of_segment_margin {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hMargin : ∀ᶠ K : ℕ in atTop, SegmentMargin ε m K) :
    ∃ (K Q : ℕ) (c ρ d : ℝ), lowExponent K ≤ 1 / 33024 ∧
      0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ d ≤ 1 / 24 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X (lowExponent K)
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let S := Chen39CofactorPrimeBands.survivors X T Z w (1 / 3 - d) (1 / 3 + d)
            c * (X : ℝ) * density (rightRoots T) w ≤ (S.card : ℝ) ∧
            ((fullSquarefreeChen X T Z w).card : ℝ) / 2 ≤ (S.card : ℝ) ∧
            ∀ q ∈ S,
              let p := T-q
              p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧
              q ∈ Ioc (scale X) (2 * scale X) ∧ IsChen p ∧ q % 6 = 5 ∧
              (q + 6).primeFactorsList.length ≤ 3 ∧
              (∃ u : ℕ, u.Prime ∧ q+8=5*u) ∧
              Squarefree ((p * (p+2))*((q*(q+2))*((q+6)*(q+8)))) ∧
              ∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d) < (r:ℝ) := by
  have hCut := Chen39CofactorPrimeBandsUniform.eventually_lowExponent_le
    (by norm_num : (0:ℝ) < 1 / 33024)
  have hSupply := eventually_richert_supply_of_segment_margin hε hm hMargin
  obtain ⟨K,hK,hRight⟩ := (hCut.and hSupply).exists
  obtain ⟨Q,c,ρ,d,hα,hc,hρ,hρ₁,hd,hd₁,hCount⟩ :=
    Chen39CofactorPrimeBandsUniform.large_factor_cofactor_chens_of_richert_supply
      (lowExponent_pos K) hK hRight
  refine ⟨K,Q,c,ρ,d,hK,hα,hc,hρ,hρ₁,hd,hd₁,?_⟩
  filter_upwards [hCount] with X hCount B w Z
  obtain ⟨hW,hWZ,E,hE,hCount⟩ := hCount
  refine ⟨hW,hWZ,E,hE,?_⟩
  intro T hT hGood S
  obtain ⟨hMass,hHalf,hFactor⟩ := hCount T hT hGood
  refine ⟨hMass,hHalf,?_⟩
  intro q hq p
  have hKq := same_q_witness
    (Chen39CofactorPrimeBands.survivors_subset X T Z w (1/3-d) (1/3+d) hq)
  obtain ⟨hSum,hP,hQ,hChen,hSix,hOmega,hU,hSq⟩ := hKq
  exact ⟨hSum,hP,hQ,hChen,hSix,hOmega,hU,hSq,hFactor q hq⟩

theorem five_segment_margin (K : ℕ) :
    SegmentMargin (Real.exp Real.eulerMascheroniConstant/1000)
      ((3/100)*Real.exp Real.eulerMascheroniConstant) K := by
  unfold SegmentMargin
  filter_upwards [Chen39FiveBandMain.physical_main_gap K] with X hGap y B
  have hAmp : amplitude * (Real.log 2/3) =
      2*Real.exp Real.eulerMascheroniConstant*Real.log 2/3 := by
    unfold amplitude
    ring
  rw [hAmp]
  simpa only [mul_one] using hGap 1 zero_le_one

theorem eventually_richert_supply : ∀ᶠ K : ℕ in atTop, RichertSupply (lowExponent K) :=
  eventually_richert_supply_of_segment_margin (div_pos (Real.exp_pos _) (by norm_num))
    (mul_pos (by norm_num) (Real.exp_pos _)) (Eventually.of_forall five_segment_margin)

/-- Unconditional result on the hard branches of the original target
window, with the prime, P₃ shift, and large factor at the same point. -/
theorem large_factor_witnesses :
    ∃ (K Q : ℕ) (c ρ d : ℝ), lowExponent K ≤ 1 / 33024 ∧
      0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ d ≤ 1 / 24 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X (lowExponent K)
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let S := Chen39CofactorPrimeBands.survivors X T Z w (1 / 3 - d) (1 / 3 + d)
            c * (X : ℝ) * density (rightRoots T) w ≤ (S.card : ℝ) ∧
            ((fullSquarefreeChen X T Z w).card : ℝ) / 2 ≤ (S.card : ℝ) ∧
            ∀ q ∈ S,
              let p := T-q
              p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧
              q ∈ Ioc (scale X) (2 * scale X) ∧ IsChen p ∧ q % 6 = 5 ∧
              (q + 6).primeFactorsList.length ≤ 3 ∧
              (∃ u : ℕ, u.Prime ∧ q+8=5*u) ∧
              Squarefree ((p * (p+2))*((q*(q+2))*((q+6)*(q+8)))) ∧
              ∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d) < (r:ℝ) :=
  large_factor_witnesses_of_segment_margin (div_pos (Real.exp_pos _) (by norm_num))
    (mul_pos (by norm_num) (Real.exp_pos _)) (Eventually.of_forall five_segment_margin)

#print axioms eventually_richert_supply_of_segment_margin
#print axioms large_factor_witnesses_of_segment_margin
#print axioms five_segment_margin
#print axioms eventually_richert_supply
#print axioms large_factor_witnesses

end Chen39CofactorP3LargeFactor
