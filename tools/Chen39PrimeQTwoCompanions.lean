import Chen39DHRSevenTransfer
import ChenAllResidueRows
import Chen39CofactorParityP2
import Chen39MixedBV

/-! A support with the right summand itself prime, its six-shift in P₂,
and two separate bounded-factor companions. The analytic supply is separate. -/

namespace Chen39PrimeQTwoCompanions

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39OneSideP2
open Chen39CofactorChenCore Chen39DHRSevenTransfer ChenNearRightProductSquarefree
open ChenAllResidueRows Chen39CofactorBVRows Chen39CofactorBVWeight
open scoped Classical Topology

noncomputable section

def primeWindow (X : ℕ) : Finset ℕ := Ioc ((5 * X) / 6) (7 * (5 * X) / 40)

theorem physical {X T q : ℕ} (hX : 480 ≤ X) (hT : T ∈ hardTargets X)
    (hq : q ∈ primeWindow X) :
    q ≤ T ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
      T-q ∈ Ioc (scale X) (2 * scale X) ∧ q+8 < X := by
  have hTarget := mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1
  have hQ := mem_Ioc.mp hq
  dsimp only [scale] at *
  refine ⟨by omega, mem_Ioc.mpr ⟨by omega, by omega⟩,
    mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩

theorem strip_exact {q : ℕ} (hq : q % 150 = 47) :
    q+8 = 5 * stripFive (q+8) ∧ (stripFive (q+8)) % 30 = 11 ∧
      ¬5 ∣ stripFive (q+8) := by
  have hDiv : 5 ∣ q+8 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  rw [stripFive, ite_eq_left hDiv]
  refine ⟨by omega, by omega, ?_⟩
  intro h
  have hz := Nat.dvd_iff_mod_eq_zero.mp h
  omega

theorem left_wheel_units {T q : ℕ} (hSix : T % 6 = 4)
    (hFive : T % 5 = 1 ∨ T % 5 = 4) (hQ : q % 150 = 47) (hqT : q ≤ T) :
    ((T-q) % 30 = 17 ∨ (T-q) % 30 = 29) ∧
      ((T-q+2) % 30 = 19 ∨ (T-q+2) % 30 = 1) := by
  have hT₆ : (T % 30) % 6 = 4 :=
    (Nat.mod_mod_of_dvd T (by decide : 6 ∣ 30)).trans hSix
  have hT₅ : (T % 30) % 5 = 1 ∨ (T % 30) % 5 = 4 := by
    rwa [Nat.mod_mod_of_dvd T (by decide : 5 ∣ 30)]
  have hT : T % 30 = 4 ∨ T % 30 = 16 := by omega
  have hQ₃₀ : q % 30 = 17 := by omega
  rcases hT with h | h <;> omega

def rightSupport (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun q =>
    q.Prime ∧ q % 150 = 47 ∧ q ∈ primeWindow X ∧
    Clean Z q ∧ Clean Z (q+2) ∧ Clean Z (q+6) ∧ Clean Z (stripFive (q+8)) ∧
    Clean (powerFloor X (91 / 1000)) (q+6) ∧
    Clean (powerFloor X (19 / 10000)) (q+2) ∧
    Clean (powerFloor X (19 / 10000)) (stripFive (q+8)) ∧
    Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
    (q+6).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 15 ∧
    (stripFive (q+8)).primeFactorsList.length ≤ 15

def PrimeQSupply (κ : ℝ) : Prop := RelativeRoughSupply κ hardTargets rightSupport

def witnesses (X T Z w : ℕ) : Finset ℕ :=
  squarefreeFiber X T w (rightSupport X Z)

private theorem right_clean {X Z w q : ℕ} (hw : w ≤ Z) (hq : q ∈ rightSupport X Z) :
    RightClean w q := by
  obtain ⟨_, _, hMod, _, hqZ, hvZ, htZ, huZ, _⟩ := mem_filter.mp hq
  intro ℓ hℓ h7
  refine ⟨clean_mono hw hqZ ℓ hℓ, clean_mono hw hvZ ℓ hℓ, clean_mono hw htZ ℓ hℓ, ?_⟩
  intro hDiv
  rw [(strip_exact hMod).1] at hDiv
  have hl := Nat.prime_of_mem_primesLE hℓ
  rcases hl.dvd_mul.mp hDiv with h5 | hu
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    omega
  · exact clean_mono hw huZ ℓ hℓ hu

/-- The genuine left Chen endpoint is taken against the same fixed right
support, so its q remains prime with all three shift conditions. -/
theorem squarefree_prime_q_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSupply : PrimeQSupply κ) :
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSF, _⟩ := mem_filter.mp hq
  exact hSF

theorem witness_shape {X T Z w q : ℕ} (hq : q ∈ witnesses X T Z w) :
    let p := T-q
    let u := stripFive (q+8)
    p+q=T ∧ IsChen p ∧ q.Prime ∧ q ∈ primeWindow X ∧
    p ∈ Ioc (scale X) (2*scale X) ∧ q ∈ Ioc (scale X) (2*scale X) ∧
    q % 150 = 47 ∧ q+8=5*u ∧ u % 30 = 11 ∧
    Squarefree (fullProduct T q) ∧
    (q+6).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 15 ∧
    u.primeFactorsList.length ≤ 15 := by
  obtain ⟨hqChen, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqR, hqT, hpW, hChen, _, _⟩ := mem_filter.mp hqChen
  obtain ⟨hqW, hPrime, hMod, hWindow, _, _, _, _, _, _, _, _, ht, hv, hu⟩ :=
    mem_filter.mp hqR
  have hStrip := strip_exact hMod
  exact ⟨Nat.sub_add_cancel hqT, hChen, hPrime, hWindow, hpW, hqW,
    hMod, hStrip.1, hStrip.2.1, hSF, ht, hv, hu⟩

/-- Use the verified two-endpoint weighted BV estimate at scale 5*X.
The modulus budget is still measured in X. -/
theorem weighted_prime_window_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (r A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ d ∈ bvModuli X ⌊(X : ℝ)^θ⌋₊ 1050,
        (r : ℝ)^d.primeFactors.card * classError ((5*X)/6) (7*(5*X)/40) (1050*d)) ≤
        C * (X : ℝ) / Real.log (X : ℝ)^A := by
  obtain ⟨K, hK, hBV⟩ := Chen39MixedBV.weighted_class_error hθ hhalf r A
  have hScale : Tendsto (fun X : ℕ => 5*X) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop n] with X hX
    omega
  refine ⟨5*K, by positivity, ?_⟩
  filter_upwards [hScale.eventually hBV, eventually_ge_atTop (2 : ℕ)] with X hBV hX
  have hEq : ((5*X : ℕ) : ℝ) = 5*(X : ℝ) := by push_cast; rfl
  have hGrowth : (X : ℝ) ≤ ((5*X : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 5*X by omega)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hMon := Real.log_le_log (show 0 < (X : ℝ) by exact_mod_cast (show 0 < X by omega)) hGrowth
  have hSub : bvModuli X ⌊(X : ℝ)^θ⌋₊ 1050 ⊆ bvModuli X ⌊((5*X : ℕ) : ℝ)^θ⌋₊ 1050 := by
    intro d hd
    obtain ⟨hp, hm⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hp, hm.trans (Nat.floor_mono
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hGrowth hθ.le))⟩
  calc
    _ ≤ ∑ d ∈ bvModuli X ⌊((5*X : ℕ) : ℝ)^θ⌋₊ 1050,
        (r : ℝ)^d.primeFactors.card * classError ((5*X)/6) (7*(5*X)/40) (1050*d) :=
      sum_le_sum_of_subset_of_nonneg hSub fun d _ _ =>
        mul_nonneg (by positivity) (classError_nonneg ..)
    _ ≤ K * ((5*X : ℕ) : ℝ) / Real.log ((5*X : ℕ) : ℝ)^A :=
      hBV X (by omega) 1050 (by decide)
    _ = (5*K)*(X : ℝ) / Real.log ((5*X : ℕ) : ℝ)^A := by rw [hEq]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hLog _)
      (pow_le_pow_left₀ hLog.le hMon _)

/-- Separate nonnegative companion penalties can be paid on the original
prime row, with the same switched P₂ term for t. -/
theorem joint_switch_weight {X t v u : ℕ} (ht : t ≤ X) (htSF : Squarefree t)
    {ev eu : ℝ} (hv : 0 ≤ ev) (hu : 0 ≤ eu)
    (hRejectV : 15 < v.primeFactorsList.length → 1 ≤ ev)
    (hRejectU : 15 < u.primeFactorsList.length → 1 ≤ eu) :
    (1 : ℝ) - ((cubeMarks X t).card : ℝ)/2 -
        (if SwitchedTriple X t then 1 else 0)/2 - ev - eu ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 15 ∧
        u.primeFactorsList.length ≤ 15 then 1 else 0) := by
  have h := Chen39CofactorParityP2.switch_weight_le_indicator ht htSF
  have hOne : (if t.primeFactorsList.length ≤ 2 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  by_cases hV : v.primeFactorsList.length ≤ 15
  · by_cases hU : u.primeFactorsList.length ≤ 15
    · simpa only [hV, hU, and_true] using (sub_le_self _ hu).trans ((sub_le_self _ hv).trans h)
    · simp only [hV, hU, and_false, ite_false]
      linarith only [h.trans hOne, hv, hRejectU (lt_of_not_ge hU)]
  · simp only [hV, false_and, and_false, ite_false]
    linarith only [h.trans hOne, hu, hRejectV (lt_of_not_ge hV)]

#print axioms physical
#print axioms strip_exact
#print axioms left_wheel_units
#print axioms squarefree_prime_q_transfer
#print axioms witness_shape
#print axioms weighted_prime_window_error
#print axioms joint_switch_weight

end
end Chen39PrimeQTwoCompanions
