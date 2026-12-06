import Chen39CofactorP3Assembly
import Chen39CofactorP3Witness

namespace Chen39CofactorP3Closure

open Filter Finset FareyBrun GoldbachRoughFifth
open Chen39CofactorP4Rank Chen39CofactorP3Radii Chen39CofactorP3Lower Chen39CofactorP3Budget
open Chen39CofactorP3Assembly Chen39CofactorP3Witness Chen39CofactorChenCore Chen39CofactorP4Hybrid
open QuantRowsToJoint39FourMoment ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut Chen39CofactorChenSquarefree
open scoped Classical Topology
noncomputable section

open private Chen39CofactorP4Supply.rowLength Chen39CofactorP4Supply.totalError
  from Chen39CofactorP4Supply
open private Chen39CofactorRoughSupply.unitProduct from Chen39CofactorRoughSupply
open private Chen39CofactorP3Witness.low_exponent_le_one from Chen39CofactorP3Witness

/-- The two remaining estimates refer to the scalar band products and
BV budgets, with no distribution assumption on an additional family. -/
theorem uniform_charged_mass_of_eventual_scale {K : ℕ} {ε m c : ℝ}
    (hε : 0 < ε) (hm : 0 ≤ m) (hc : 0 < c)
    (hMargin : ∀ᶠ X : ℕ in atTop,
      let y := lowCut X K
      let B := richertBase X
      m * bandDensity y (lowerCut B) ≤
        (amplitude * (Real.log 2 / 3) - ε) * bandDensity y (lowerCut B) -
          (Real.exp Real.eulerMascheroniConstant + ε) * markedMain y B)
    (hAbsorb : ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X,
      let y := lowCut X K
      let B := richertBase X
      let D := ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊
      let e := lowRankError K
      c * (X : ℝ) * density (rightRoots n) y * Real.log (X : ℝ) ≤
        (m * bandDensity y (lowerCut B) - (Real.exp e - 1 + e * Real.exp e)) *
          (Chen39CofactorP4Supply.rowLength X * Chen39CofactorRoughSupply.unitProduct n y) -
            (8 + 2 * (blockCount y : ℝ)) * Chen39CofactorP4Supply.totalError X (B ^ 36) D) :
    UniformChargedMassSupply K := by
  obtain ⟨B₀, hFinite⟩ := exists_fixed_band_budget hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [hMargin, hAbsorb, eventually_richert_radii K,
    richertBase_tendsto.eventually_ge_atTop B₀, eventually_ge_atTop (480 : ℕ)] with
    X hMargin hAbsorb hScale hB hX n hn a ha haC
  obtain ⟨_, hy, hyB, _, _, hLevel⟩ := hScale
  exact (hAbsorb n hn).trans
    (hFinite (K := K) (n := n) hB (show 7 ≤ lowCut X K by omega)
      hyB hX ha haC hLevel m hm hMargin)

#print axioms uniform_charged_mass_of_eventual_scale

theorem logarithmic_witnesses_of_uniform_charged_mass {K : ℕ} (hMass : UniformChargedMassSupply K) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3 * Chen39CofactorChenCore.scale X) Q
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ hardTargets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((fullSquarefreeChen X n Z w).card : ℝ) := by
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hTransfer⟩ :=
    squarefree_cofactor_chens_of_uniform_charged_mass K hMass
  obtain ⟨v, hv, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)
  refine ⟨Q, c * v, ρ, hα, mul_pos hc hv, hρ, hρ₁, ?_⟩
  filter_upwards [hTransfer, hLog, eventually_ge_atTop (2 : ℕ)] with X hTransfer hLog hX Z w
  obtain ⟨_, hwZ, E, hE, hGood⟩ := hTransfer
  have hRealX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hZX : Z ≤ X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hRealX (Chen39CofactorP3Witness.low_exponent_le_one K)
  refine ⟨E, hE, ?_⟩
  intro n hn hne
  have hD := hDensity X n w hX (hwZ.trans hZX) hLog
  calc
    c * v * (X : ℝ) / Real.log (X : ℝ) ^ 6 =
        (c * (X : ℝ)) * (v / Real.log (X : ℝ) ^ 6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans ((hGood n hn hne).1)

#print axioms logarithmic_witnesses_of_uniform_charged_mass

theorem same_q_witness {X n Z w q : ℕ} (hq : q ∈ fullSquarefreeChen X n Z w) :
    let p := n - q
    p + q = n ∧ p ∈ Ioc (Chen39CofactorChenCore.scale X) (2 * Chen39CofactorChenCore.scale X) ∧
      q ∈ Ioc (Chen39CofactorChenCore.scale X) (2 * Chen39CofactorChenCore.scale X) ∧
      IsChen p ∧ q % 6 = 5 ∧ (q + 6).primeFactorsList.length ≤ 3 ∧
      (∃ u : ℕ, u.Prime ∧ q + 8 = 5 * u) ∧
      Squarefree ((p * (p + 2)) * ((q * (q + 2)) * ((q + 6) * (q + 8)))) := by
  intro p
  obtain ⟨hChen, hSq⟩ := mem_filter.mp hq
  obtain ⟨hRight, hqN, hpWindow, hpChen, _, _⟩ := mem_filter.mp hChen
  obtain ⟨hqWindow, _, _, _, hThree, _, u, _, _, hClass, hPrime, hCofactor⟩ := mem_filter.mp hRight
  have hSix : q % 6 = 5 := by omega
  exact ⟨Nat.sub_add_cancel hqN, hpWindow, hqWindow, hpChen, hSix, hThree, ⟨u, hPrime, hCofactor⟩, hSq⟩

#print axioms same_q_witness



end
end Chen39CofactorP3Closure
