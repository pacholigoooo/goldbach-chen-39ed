import Chen39SquareRootBand
import Chen39CofactorP3HighLarge

namespace Chen39ShortRightTest

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment Chen39CofactorChenCore Chen39CofactorChenSquarefree
open Chen39CofactorP4Hybrid Chen39ThreeFactorSquarefree Chen39CofactorPrimeBandsUniform
open Chen39CofactorP3HighLarge Chen39CofactorP3HighSquarefree Chen39CofactorP3HighResult
open Chen39CofactorP3HighRough Chen39SquareRootBand
open scoped Classical Topology
noncomputable section

def noTrialDivisor (X : ℕ) (e : ℝ) (q : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → (X:ℝ)^(4/27:ℝ) ≤ (r:ℝ) → (r:ℝ) ≤ (X:ℝ)^(1/2-e) → ¬ r ∣ q+6

def witnesses (X T Z w : ℕ) (d e : ℝ) : Finset ℕ :=
  (highLargeWitnesses X T Z w d).filter (avoids X e)

theorem tested_witness {X T Z w q : ℕ} {d e : ℝ} (hX : 480 ≤ X) (he : 0 ≤ e)
    (hq : q ∈ witnesses X T Z w d e) :
    q ∈ fullSquarefreeChen X T Z w ∧
      ((q+6).Prime ↔ noTrialDivisor X e q) ∧
      (IsChen (q+6) ↔ noTrialDivisor X e q) := by
  obtain ⟨hG,hAvoid⟩ := mem_filter.mp hq
  have hH := (mem_filter.mp hG).1
  obtain ⟨hBase,hHigh⟩ := high_witness_membership hH
  obtain ⟨_,_,_,_,hTwo,u,hu,_,huEq⟩ := membership hBase
  obtain ⟨huLo,huHi⟩ := mem_Ioc.mp hu
  have ht : q+6 ≤ X := by omega
  have hXL : X ≤ 2*(q+6) := by omega
  have htSq : X < (q+6)^2 := hXL.trans_lt (by nlinarith only [sq_nonneg (q:ℤ)] )
  have hRoot : Real.sqrt (X:ℝ) < (q+6:ℕ) :=
    (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast htSq)
  have h₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hLow : powerFloor X (1/2-e) < q+6 := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Real.sqrt_eq_rpow] at hRoot
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)).trans_lt hRoot
  have primeTest := prime_iff_no_short (by omega : 1 ≤ X) he ht hLow hAvoid
  have iffTest : (q+6).Prime ↔ noTrialDivisor X e q := by
    constructor
    · intro hp r hr _ hrU
      exact primeTest.mp hp r hr (Nat.le_floor hrU)
    · intro h
      apply primeTest.mpr
      intro r hr hrU hrD
      exact h r hr (hHigh r hr hrD) ((Nat.cast_le.mpr hrU).trans (Nat.floor_le (by positivity))) hrD
  refine ⟨hBase,iffTest,?_⟩
  exact ⟨fun h => iffTest.mp h.1, fun h => ⟨iffTest.mpr h,by simpa only [Nat.add_assoc] using hTwo.le⟩⟩

/-- Two thin bands are deleted in order from a single fiber. The exception set belongs
    to the initial high-rough, true-left transfer and is reused for every deletion. -/
theorem abundant_short_tests :
    ∃ (K Q : ℕ) (c ρ d e : ℝ), 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ 0 < e ∧ e ≤ 1/24 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3*scale X) Q
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧ ∀ T ∈ hardTargets X, T ∉ E →
          let G := witnesses X T Z w d e
          c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (G.card:ℝ) ∧
          ((highLargeWitnesses X T Z w d).card:ℝ)/2 ≤ (G.card:ℝ) ∧
          ∀ q ∈ G, q ≤ T ∧ IsChen (T-q) ∧ (q+6).primeFactorsList.length ≤ 3 ∧
            (q+8).primeFactorsList.length = 2 ∧ Squarefree (ChenNearRightProductSquarefree.fullProduct T q) ∧
            (∃ u ∈ Chen39CofactorPrimeSieve.cofactorWindow X, u.Prime ∧ q+8=5*u) ∧
            (∀ r : ℕ, r.Prime → r ∣ q+6 → (X:ℝ)^(4/27:ℝ) ≤ (r:ℝ)) ∧
            (∃ r : ℕ, r.Prime ∧ r ∣ q+6 ∧ (X:ℝ)^(1/3+d) < (r:ℝ)) ∧
            (IsChen (q+6) ↔ noTrialDivisor X e q) := by
  obtain ⟨K,hK,hCharged⟩ := ((eventually_lowExponent_le (by norm_num : (0:ℝ)<1/33024)).and eventually_charged).exists
  have hK₁ := hK.trans (by norm_num : (1:ℝ)/33024 ≤ 1)
  obtain ⟨Q,c,ρ,_,hc,hρ,hρ₁,hCount⟩ := squarefree_chen_fibers_of_relative_supply
    (lowExponent_pos K) hK₁ rightHigh_subset (relative_rough_supply_of_uniform_charged_mass K hCharged)
  obtain ⟨d,hd,_,hThin⟩ := eventually_thin_large_factor hc
  obtain ⟨e,he,he₁,hLoss⟩ := eventually_loss (half_pos hc)
  obtain ⟨v,hv,hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  refine ⟨K,Q,(c/4)*v,ρ,d,e,by positivity,hρ,hρ₁,hd,he,he₁,?_⟩
  filter_upwards [hCount,hThin,hLoss,hLog,eventually_ge_atTop (480:ℕ)] with X hCount hThin hLoss hLog hX Z w
  obtain ⟨_,hw,E,hE,hCount⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hT hTE G
  let H := highWitnesses X T Z w
  let R := highLargeWitnesses X T Z w d
  let V := density (rightRoots T) w
  have hH : H ⊆ fullSquarefreeChen X T Z w := fun _ hq => (high_witness_membership hq).1
  have hR : R ⊆ H := filter_subset ..
  have h₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hwCap := hw.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h₁ hK))
  have hZX : Z ≤ X := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ hK₁)
  obtain ⟨hMass,_,hLarge⟩ := hThin T Z w hw hwCap H hH (hCount T hT hTE).1
  have hL := hLoss T Z w hw hwCap R (hR.trans hH)
  let P := Chen39CofactorPrimeBands.factorBand X (1/2-e) (1/2+e)
  have hPart : ((Chen39CofactorPrimeBands.hitsBand R P).card:ℝ) + (G.card:ℝ) = (R.card:ℝ) := by
    have hEq : G = R.filter (fun q => ¬ ∃ r ∈ P, r ∣ q+6) := by ext q; simp [G,witnesses,R,avoids,P]
    rw [hEq]
    exact_mod_cast card_filter_add_card_filter_not (s:=R) (fun q => ∃ r ∈ P, r ∣ q+6)
  change (c/2)*(X:ℝ)*V ≤ (R.card:ℝ) at hMass
  change ((Chen39CofactorPrimeBands.hitsBand R P).card:ℝ) ≤ ((c/2)/2)*(X:ℝ)*V at hL
  have hMain : (c/4)*(X:ℝ)*V ≤ (G.card:ℝ) := by linarith only [hMass,hL,hPart]
  refine ⟨?_,by linarith only [hMass,hL,hPart],?_⟩
  · calc
      _ = ((c/4)*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hDensity X T w (by omega) (hw.trans hZX) hLog) (by positivity)).trans hMain
  · intro q hq
    obtain ⟨hBase,_,hTest⟩ := tested_witness hX he.le hq
    obtain ⟨hTq,hChen,h3,hSF,h2,hU⟩ := membership hBase
    have hqR : q ∈ R := (mem_filter.mp hq).1
    exact ⟨hTq,hChen,h3,h2,hSF,hU,(high_witness_membership (hR hqR)).2,hLarge q hqR,hTest⟩

#print axioms tested_witness
#print axioms abundant_short_tests

end
end Chen39ShortRightTest
