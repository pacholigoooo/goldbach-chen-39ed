import Chen39CofactorP3LargeFactor
import Chen39CofactorP3HighResult

/-! Thin the already high-rough, squarefree family in place. The same
right endpoint has no factor below X^(4/27) and has a factor above
X^(1/3+d), with the existing target exception set left unchanged. -/

namespace Chen39CofactorP3HighLarge

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary QuantRowsToJoint39Assembly
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorPrimeSieve
open Chen39CofactorPrimeBands Chen39CofactorP4Hybrid
open Chen39CofactorP3HighResult Chen39CofactorP3HighRough Chen39CofactorP3HighSquarefree
open Chen39CofactorP3Closure Chen39CofactorP3Witness Chen39CofactorP3Absorption
open Chen39CofactorP3LargeFactor
open scoped Classical Topology
noncomputable section

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private Chen39CofactorPrimeBands.factor_band_upper Chen39CofactorPrimeBands.factor_band_lower
  Chen39CofactorPrimeBands.cofactor_large from Chen39CofactorPrimeBandsFinal
open private Chen39CofactorPrimeBandsUniform.factor_band_roundoff_uniform
  from Chen39CofactorPrimeBandsUniform

def avoidsBand (X : ℕ) (d : ℝ) (q : ℕ) : Prop :=
  ¬ ∃ r ∈ factorBand X (1/3-d) (1/3+d), r ∣ q+6

def highLargeWitnesses (X T Z w : ℕ) (d : ℝ) : Finset ℕ :=
  (highWitnesses X T Z w).filter (avoidsBand X d)

theorem eventually_thin_large_factor {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/24 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ T Z w : ℕ, w ≤ Z → w ≤ powerFloor X (1/33024) →
        ∀ S : Finset ℕ, S ⊆ fullSquarefreeChen X T Z w →
          c*(X:ℝ)*density (rightRoots T) w ≤ (S.card:ℝ) →
          let G := S.filter (avoidsBand X d)
          (c/2)*(X:ℝ)*density (rightRoots T) w ≤ (G.card:ℝ) ∧
            (S.card:ℝ)/2 ≤ (G.card:ℝ) ∧
            ∀ q ∈ G, ∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d) < (r:ℝ) := by
  obtain ⟨A,hA,hD⟩ := eventually_density_log
  let d : ℝ := min (1 / 24) (c / 1024)
  let a : ℝ := 1 / 3 - d
  let b : ℝ := 1 / 3 + d
  have hd : 0 < d := lt_min (by norm_num) (div_pos hc (by norm_num))
  have hd' : d ≤ 1 / 24 := min_le_left ..
  have hdc : d ≤ c / 1024 := min_le_right ..
  have ha' : (7 : ℝ) / 24 ≤ a := by dsimp [a]; linarith only [hd']
  have ha : 0 < a := by linarith only [ha']
  have hab : a ≤ b := by dsimp [a,b]; linarith only [hd]
  have hb : b ≤ 3 / 8 := by dsimp [b]; linarith only [hd']
  have hRec := eventually_factor_band_reciprocal ha hab (div_pos hc (by norm_num : (0 : ℝ) < 128))
  have hGrow := ((tendsto_rpow_atTop (mul_pos (by norm_num : (0 : ℝ) < 3) hd)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 2
  have hCut := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  have hAbs := Chen39CofactorChenSquarefree.eventually_absorb
    (α := 1 / 2) (by norm_num) hA (div_pos hc (by norm_num : (0 : ℝ) < 2))
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [Chen39CofactorChenTransfer.scale_tends.eventually hD,hRec,hGrow,hCut,hAbs,
    eventually_ge_atTop (480:ℕ)] with X hD hRec hGrow hCut hAbs hX T Z w hWZ hwGlobal S hSubset hC G
  let B := 3*scale X
  let P := factorBand X a b
  let V := density (rightRoots T) w
  have hX₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hXB : X ≤ B := by dsimp only [B,scale]; omega
  have hB : B ≤ 2*X := by dsimp only [B,scale]; omega
  have hFloorX : powerFloor X (1/33024) ≤ X := by
    unfold powerFloor
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1:ℝ)/33024≤1)
  have hWB := hwGlobal.trans (hFloorX.trans hXB)
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hSupport : S ⊆ sifted (rightRoots T) w 0 B :=
    hSubset.trans (full_squarefree_subset_sifted hWZ (by dsimp only [B]; omega))
  have hPrimes (r : ℕ) (hr : r ∈ P) : r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B := by
    obtain ⟨hP,hU⟩ := Chen39CofactorPrimeBands.factor_band_upper hr
    have hLow := Chen39CofactorPrimeBands.factor_band_lower hr
    have hwA : w ≤ powerFloor X a := hwGlobal.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith only [ha'] : (1 : ℝ)/33024 ≤ a)))
    have hEight : 8 ≤ powerFloor X a := Nat.le_floor (by exact_mod_cast hCut)
    have hBound : powerFloor X b ≤ X := by
      unfold powerFloor
      simpa only [Nat.floor_natCast] using Nat.floor_mono
        ((Real.rpow_le_rpow_of_exponent_le hX₁ (hb.trans (by norm_num))).trans_eq (Real.rpow_one _))
    exact ⟨hP, hwA.trans_lt hLow, by omega, hU.trans (hBound.trans hXB)⟩
  have hSRec : (∑ r ∈ P, 1 / (r : ℝ)) ≤ c / 64 := by
    have hA' : (b-a)/a ≤ 8*d := (div_le_iff₀ ha).mpr (by
      have he : b-a=2*d := by dsimp [a,b]; ring
      rw [he]
      have hQuarter : (1 : ℝ) / 4 ≤ a := by linarith only [ha']
      have h := mul_le_mul_of_nonneg_left hQuarter (show 0 ≤ 8*d by positivity)
      linarith only [h])
    have hRec' : (∑ r ∈ P, 1 / (r : ℝ)) ≤ (b-a)/a+c/128 := hRec
    linarith only [hA',hRec',hdc]
  have hMainLoss : 8 * (B : ℝ) * V * (∑ r ∈ P, 1 / (r : ℝ)) ≤ (c/4) * (X : ℝ) * V := calc
    _ ≤ 8 * (B : ℝ) * V * (c/64) := mul_le_mul_of_nonneg_left hSRec (by positivity)
    _ = (c/8) * (B : ℝ) * V := by ring
    _ ≤ (c/8) * (2 * (X : ℝ)) * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by positivity)) hV
    _ = _ := by ring
  have hUnit : (X : ℝ)^(1 / 2 : ℝ) ≤ (64 / (1/2:ℝ) + 12) * (X : ℝ)^(1 - 1/2 : ℝ) := by
    norm_num
    linarith only [Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ)]
  have hAux : (X : ℝ)^(1 / 2 : ℝ) ≤ (c/4) * (X : ℝ) * (A / Real.log (B : ℝ)^6) := by
    have h := hUnit.trans hAbs
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hRound : (P.card : ℝ) * (((w ^ (8 * (256 + 2)) : ℕ) : ℝ)^2) ≤ (c/4) * (X : ℝ) * V :=
    (Chen39CofactorPrimeBandsUniform.factor_band_roundoff_uniform (a := a)
      ((by decide : 1 ≤ 480).trans hX) hb hwGlobal).trans
      (hAux.trans (mul_le_mul_of_nonneg_left (hD T w hWB) (by positivity)))
  have hLoss : ((hitsBand S P).card : ℝ) ≤ (c/2) * (X : ℝ) * V := calc
    _ ≤ _ := hits_band_upper hSupport hPrimes
    _ ≤ _ := add_le_add hMainLoss hRound
    _ = _ := by ring
  have hPart : ((hitsBand S P).card:ℝ) + (G.card:ℝ) = (S.card:ℝ) := by
    have hG : G = S.filter (fun q => ¬ ∃ r ∈ P, r ∣ q+6) := by
      ext q
      simp only [G,avoidsBand,P,a,b,mem_filter]
    rw [hG, hitsBand]
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun q => ∃ r ∈ P, r ∣ q+6)
  change c*(X:ℝ)*V ≤ (S.card:ℝ) at hC
  refine ⟨?_,?_,?_⟩
  · linarith only [hLoss,hPart,hC]
  · linarith only [hLoss,hPart,hC]
  · intro q hq
    obtain ⟨hqS,hqBand⟩ := mem_filter.mp hq
    exact Chen39CofactorPrimeBands.cofactor_large ((by decide : 1≤480).trans hX) hd' hGrow
      (mem_filter.mpr ⟨hSubset hqS,hqBand⟩ : q ∈ survivors X T Z w a b)

private theorem eventual_charged_supply : ∀ᶠ K : ℕ in atTop, UniformChargedMassSupply K := by
  let A := Real.exp Real.eulerMascheroniConstant
  let ε := A/1000
  let m := (3/100)*A
  have hε : 0<ε := by dsimp [ε,A]; positivity
  have hm : 0 < m := by dsimp [m,A]; positivity
  filter_upwards [eventually_richert_absorb hm] with K hAbs
  obtain ⟨c,hc,hAbs⟩ := hAbs
  exact uniform_charged_mass_of_eventual_scale hε hm.le hc
    (five_segment_margin K) (hAbs.mono (fun _ h n _ => h n))

/-- All powers and the retained count refer to the same q from the
original high-rough right support. -/
theorem high_large_three_factor :
    ∃ (K Q : ℕ) (c c₁ ρ d : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ d ≤ 1/24 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3*scale X) Q
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := highLargeWitnesses X T Z w d
            c*(X:ℝ)*density (rightRoots T) w ≤ (G.card:ℝ) ∧
            c₁*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (G.card:ℝ) ∧
            ((highWitnesses X T Z w).card:ℝ)/2 ≤ (G.card:ℝ) ∧
            ∀ q ∈ G,
              let p := T-q
              p+q=T ∧ p∈Ioc (scale X) (2*scale X) ∧
              q∈Ioc (scale X) (2*scale X) ∧ IsChen p ∧ q%6=5 ∧
              (q+6).primeFactorsList.length≤3 ∧
              (∃ u : ℕ, u.Prime ∧ q+8=5*u) ∧
              Squarefree ((p*(p+2))*((q*(q+2))*((q+6)*(q+8)))) ∧
              (∀ r : ℕ, r.Prime → r ∣ q+6 → (X:ℝ)^(4/27:ℝ)≤(r:ℝ)) ∧
              ∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d)<(r:ℝ) := by
  have hK := Chen39CofactorPrimeBandsUniform.eventually_lowExponent_le
    (by norm_num : (0:ℝ)<1/33024)
  obtain ⟨K,hK,hCharged⟩ := (hK.and eventual_charged_supply).exists
  have hK₁ : lowExponent K≤1 := hK.trans (by norm_num)
  obtain ⟨Q,c,ρ,hα,hc,hρ,hρ₁,hCount⟩ := squarefree_chen_fibers_of_relative_supply
    (lowExponent_pos K) hK₁ rightHigh_subset
    (relative_rough_supply_of_uniform_charged_mass K hCharged)
  obtain ⟨d,hd,hd',hThin⟩ := eventually_thin_large_factor hc
  obtain ⟨v,hv,hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  refine ⟨K,Q,c/2,(c/2)*v,ρ,d,hα,half_pos hc,by positivity,hρ,hρ₁,hd,hd',?_⟩
  filter_upwards [hCount,hThin,hLog,eventually_ge_atTop (2:ℕ)] with X hCount hThin hLog hX Z w
  obtain ⟨hw,hWZ,E,hE,hGood⟩ := hCount
  refine ⟨hw,hWZ,E,hE,?_⟩
  intro T hT hNot G
  let S := highWitnesses X T Z w
  have hS : S ⊆ fullSquarefreeChen X T Z w :=
    fun _ hq => (high_witness_membership hq).1
  have hUse := (hGood T hT hNot).1
  have hX₁ : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
  have hwB : w ≤ powerFloor X (1/33024) := hWZ.trans
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX₁ hK))
  have hZX : Z ≤ X := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ hK₁)
  have hdens := hDensity X T w hX (hWZ.trans hZX) hLog
  obtain ⟨hMass,hHalf,hFactor⟩ := hThin T Z w hWZ hwB S hS hUse
  have hAbs : (c/2)*v*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (G.card:ℝ) := calc
    _ = ((c/2)*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hdens (by positivity)).trans hMass
  refine ⟨hMass,hAbs,hHalf,?_⟩
  intro q hq p
  obtain ⟨hqS,_⟩ := mem_filter.mp hq
  obtain ⟨hqBase,hRough⟩ := high_witness_membership hqS
  obtain ⟨hSum,hp,hQ,hChen,hSix,hP₃,hCof,hSF⟩ := same_q_witness hqBase
  exact ⟨hSum,hp,hQ,hChen,hSix,hP₃,hCof,hSF,hRough,hFactor q hq⟩

#print axioms eventually_thin_large_factor
#print axioms high_large_three_factor

end
end Chen39CofactorP3HighLarge
