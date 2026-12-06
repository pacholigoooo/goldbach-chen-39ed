import Chen39PrimeQTwoCompanions

/-! Left Chen transfer for the fixed prime support after excluding two
different semiprime bands on its six-shift. -/

namespace Chen39PrimeQSemiprimeBand

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open Chen39CofactorChenCore Chen39DHRSevenTransfer ChenNearRightProductSquarefree
open ChenAllResidueRows
open Chen39PrimeQTwoCompanions (primeWindow strip_exact)
open scoped Classical Topology

noncomputable section

def ShiftBand (X t : ℕ) : Prop :=
  t.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ t = r*s ∧
    (X : ℝ) ^ (21 / 200 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (X : ℝ) ^ (491 / 1000 : ℝ)

def rightSupport (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun q =>
    q.Prime ∧ q % 150 = 47 ∧ q ∈ primeWindow X ∧
    Clean Z q ∧ Clean Z (q+2) ∧ Clean Z (q+6) ∧ Clean Z (stripFive (q+8)) ∧
    Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧ ShiftBand X (q+6) ∧
    (q+2).primeFactorsList.length ≤ 19 ∧ (stripFive (q+8)).primeFactorsList.length ≤ 19

def BandSupply (κ : ℝ) : Prop := RelativeRoughSupply κ hardTargets rightSupport

def witnesses (X T Z w : ℕ) : Finset ℕ :=
  squarefreeFiber X T w (rightSupport X Z)

private theorem right_clean {X Z w q : ℕ} (hw : w ≤ Z) (hq : q ∈ rightSupport X Z) :
    RightClean w q := by
  obtain ⟨_, _, hMod, _, hqZ, hvZ, htZ, huZ, _⟩ := mem_filter.mp hq
  intro ℓ hℓ h7
  refine ⟨clean_mono hw hqZ ℓ hℓ, clean_mono hw hvZ ℓ hℓ, clean_mono hw htZ ℓ hℓ, ?_⟩
  intro hDiv
  rw [(strip_exact hMod).1] at hDiv
  rcases (Nat.prime_of_mem_primesLE hℓ).dvd_mul.mp hDiv with h5 | hu
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  · exact clean_mono hw huZ ℓ hℓ hu

theorem squarefree_band_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSupply : BandSupply κ) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := witnesses X T Z w
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (rightSupport X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) := by
  apply squarefree_transfer hκ hκ₁
    (fun _ _ => filter_subset _ _) (fun _ _ _ _ => right_clean) _ hSupply
  intro X Z q hq
  obtain ⟨_, _, _, _, _, _, _, _, hSF, _⟩ := mem_filter.mp hq
  exact hSF

theorem witness_shape {X T Z w q : ℕ} (hq : q ∈ witnesses X T Z w) :
    let p := T-q
    let u := stripFive (q+8)
    p+q=T ∧ IsChen p ∧ q.Prime ∧ q ∈ primeWindow X ∧
    p ∈ Ioc (scale X) (2*scale X) ∧ q ∈ Ioc (scale X) (2*scale X) ∧
    q+8=5*u ∧ Squarefree (fullProduct T q) ∧ ShiftBand X (q+6) ∧
    (q+2).primeFactorsList.length ≤ 19 ∧ u.primeFactorsList.length ≤ 19 := by
  obtain ⟨hqC, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqR, hqT, hpW, hChen, _, _⟩ := mem_filter.mp hqC
  obtain ⟨hqW, hPrime, hMod, hWindow, _, _, _, _, _, hBand, hv, hu⟩ := mem_filter.mp hqR
  exact ⟨Nat.sub_add_cancel hqT, hChen, hPrime, hWindow, hpW, hqW,
    (strip_exact hMod).1, hSF, hBand, hv, hu⟩

#print axioms squarefree_band_transfer
#print axioms witness_shape

end
end Chen39PrimeQSemiprimeBand
