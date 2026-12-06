import Chen39FiveBandMain
import Chen39CofactorP3Closure
import Chen39CofactorP3Absorption

namespace Chen39ThreeFactorSquarefree

open Filter Finset Chen39FiveBandMain Chen39CofactorP3Closure Chen39CofactorP3Witness
open Chen39CofactorP3Absorption Chen39CofactorP3Radii Chen39CofactorP3Budget Chen39CofactorP3Lower
open Chen39CofactorP4Hybrid Chen39CofactorChenCore Chen39CofactorChenSquarefree
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open scoped Classical Topology
noncomputable section

theorem eventually_charged : ∀ᶠ K : ℕ in atTop, UniformChargedMassSupply K := by
  let A := Real.exp Real.eulerMascheroniConstant
  let ε := A/1000
  let m := (3/100)*A
  have hA : 0<A := Real.exp_pos _
  have hε : 0<ε := by unfold ε; positivity
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [eventually_richert_absorb hm] with K hAbs
  obtain ⟨c,hc,hCost⟩ := hAbs
  apply uniform_charged_mass_of_eventual_scale (ε:=ε) (m:=m) hε hm.le hc
  · filter_upwards [physical_main_gap K] with X hGap
    have h := hGap 1 zero_le_one
    simp only [mul_one] at h
    dsimp only [ε,m,A,amplitude]
    convert h using 1
    ring
  · filter_upwards [hCost] with X hCost n _
    exact hCost n

theorem unconditionally_charged : ∃ K : ℕ, UniformChargedMassSupply K := eventually_charged.exists

theorem eventually_richert_supply : ∀ᶠ K : ℕ in atTop,RichertSupply (lowExponent K) :=
  eventually_charged.mono (fun K hK => richert_supply_of_uniform_charged_mass K hK)

theorem unconditional_richert_supply :
    ∃ K : ℕ, RichertSupply (lowExponent K) := by
  obtain ⟨K,hMass⟩ := unconditionally_charged
  exact ⟨K,richert_supply_of_uniform_charged_mass K hMass⟩

theorem unconditional_squarefree_three_factor :
    ∃ (K Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3*scale X) Q
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧ ∀ T ∈ hardTargets X, T∉E →
          c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ ((fullSquarefreeChen X T Z w).card:ℝ) := by
  obtain ⟨K,hMass⟩ := unconditionally_charged
  exact ⟨K,logarithmic_witnesses_of_uniform_charged_mass hMass⟩

theorem membership {X T Z w q : ℕ} (hq : q ∈ fullSquarefreeChen X T Z w) :
    q ≤ T ∧ ChenSquareSample.IsChen (T-q) ∧ (q+6).primeFactorsList.length≤3 ∧
      Squarefree (ChenNearRightProductSquarefree.fullProduct T q) ∧
      (q+8).primeFactorsList.length=2 ∧
      ∃ u ∈ Chen39CofactorPrimeSieve.cofactorWindow X, u.Prime ∧ q+8=5*u := by
  obtain ⟨hCommon,hSF⟩ := mem_filter.mp hq
  obtain ⟨hRight,hqT,_,hChen,_,_⟩ := mem_filter.mp hCommon
  obtain ⟨_,_,_,_,hThree,_,u,hu,_,_,huP,hEq⟩ := mem_filter.mp hRight
  have hTwo : (q+8).primeFactorsList.length=2 := by
    rw [hEq,(Nat.perm_primeFactorsList_mul (by decide : 5≠0) huP.ne_zero).length_eq,
      Nat.primeFactorsList_prime (by decide : Nat.Prime 5),Nat.primeFactorsList_prime huP]
    rfl
  exact ⟨hqT,hChen,hThree,hSF,hTwo,u,hu,huP,hEq⟩

#print axioms unconditionally_charged
#print axioms eventually_richert_supply
#print axioms unconditional_richert_supply
#print axioms unconditional_squarefree_three_factor
#print axioms membership

end
end Chen39ThreeFactorSquarefree
