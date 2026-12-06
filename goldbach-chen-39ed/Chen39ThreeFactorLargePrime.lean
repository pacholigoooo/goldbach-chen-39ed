import Chen39ThreeFactorSquarefree
import Chen39CofactorPrimeBandsUniform

namespace Chen39ThreeFactorLargePrime

open Finset Filter ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open Chen39CofactorP4Hybrid Chen39CofactorChenCore Chen39CofactorChenSquarefree
open Chen39CofactorPrimeBandsUniform Chen39ThreeFactorSquarefree
open scoped Classical Topology
noncomputable section

theorem with_large_factor :
    ∃ (K Q : ℕ) (c ρ d : ℝ), 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ d ≤ 1/24 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3*scale X) Q
        let Z := powerFloor X (lowExponent K)
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let S := Chen39CofactorPrimeBands.survivors X T Z w (1/3-d) (1/3+d)
            c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (S.card:ℝ) ∧
            ((fullSquarefreeChen X T Z w).card:ℝ)/2 ≤ (S.card:ℝ) ∧
            ∀ q ∈ S, q ≤ T ∧ ChenSquareSample.IsChen (T-q) ∧
              (q+6).primeFactorsList.length ≤ 3 ∧ (q+8).primeFactorsList.length=2 ∧
              Squarefree (ChenNearRightProductSquarefree.fullProduct T q) ∧
              (∃ u ∈ Chen39CofactorPrimeSieve.cofactorWindow X, u.Prime ∧ q+8=5*u) ∧
              ∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d)<(r:ℝ) := by
  obtain ⟨K,hSupply,hCap⟩ := (eventually_richert_supply.and
    (eventually_lowExponent_le (by norm_num : (0:ℝ)<1/33024))).exists
  obtain ⟨Q,c,ρ,d,_,hc,hρ,hρ',hd,hd',hRows⟩ :=
    large_factor_cofactor_chens_of_richert_supply (lowExponent_pos K) hCap hSupply
  obtain ⟨v,hv,hD⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  refine ⟨K,Q,c*v,ρ,d,mul_pos hc hv,hρ,hρ',hd,hd',?_⟩
  filter_upwards [hRows,hLog,eventually_ge_atTop (2:ℕ)] with X hRows hLog hX w Z
  obtain ⟨_,hw,E,hE,hRows⟩ := hRows
  refine ⟨E,hE,?_⟩
  intro T hT hTE S
  obtain ⟨hL,hHalf,hPrime⟩ := hRows T hT hTE
  have hZX : Z≤X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
      (hCap.trans (by norm_num : (1:ℝ)/33024 ≤ 1))
  refine ⟨?_,hHalf,?_⟩
  · calc
      _ = (c*(X:ℝ))*(v /Real.log (X:ℝ)^6) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hD X T w hX (hw.trans hZX) hLog) (by positivity)).trans hL
  · intro q hq
    obtain ⟨ht,hC,h3,hSF,h2,hu⟩ := membership (Chen39CofactorPrimeBands.survivors_subset _ _ _ _ _ _ hq)
    exact ⟨ht,hC,h3,h2,hSF,hu,hPrime q hq⟩

#print axioms with_large_factor

end
end Chen39ThreeFactorLargePrime
