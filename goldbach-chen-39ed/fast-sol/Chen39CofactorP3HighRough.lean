import Chen39CofactorP3Witness

/-! Retain the high cutoff for the shifted form when converting the
observed signed mass to a relative count in the physical window. -/

namespace Chen39CofactorP3HighRough

open Finset Filter
open Chen39CofactorP3Radii Chen39CofactorP3Weights Chen39CofactorP3Witness
open Chen39CofactorP4Hybrid Chen39LinearSieveAudit Chen39CofactorRoughTransfer
open Chen39CofactorRoughSupply Chen39CofactorPrimeSieve Chen39CofactorChenCore
open Chen39FixedCofactorSquarefree
open ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment
open scoped Topology
noncomputable section

open private Chen39CofactorP3Witness.chargedMass_prime_filter from Chen39CofactorP3Witness
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree

def rightHigh (X Z : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun q => ∀ r ∈ (q + 6).primeFactors, lowerCut (richertBase X) ≤ r)
    (fun _ => Classical.propDecidable _) (cofactorRight X Z)

theorem mem_rightHigh {X Z q : ℕ} :
    q ∈ rightHigh X Z ↔ q ∈ cofactorRight X Z ∧
      ∀ r ∈ (q + 6).primeFactors, lowerCut (richertBase X) ≤ r := by
  unfold rightHigh
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _

theorem rightHigh_subset (X Z : ℕ) : rightHigh X Z ⊆ cofactorRight X Z :=
  fun _ hq => (mem_rightHigh.mp hq).1

open scoped Classical

set_option maxHeartbeats 1200000 in
theorem charged_mass_le_highRough_card {X n y a : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X)
    (hB : 2 ≤ richertBase X) (hBX : X ≤ richertBase X ^ 108)
    (hy : 8 ≤ y) (hyX : y ≤ X / 6) (hWheel : EligibleWheel n a) :
    chargedMass (richertBase X) (observed X n y (richertBase X) a) ≤ Real.log (X : ℝ) *
      (((roughFiber X n y (rightHigh X y)).card : ℝ) + ((rightBad (2 * X) y).card : ℝ)) := by
  let B := richertBase X
  let A := (observed X n y B a).filter Nat.Prime
  let bad := A.filter (fun u => rightOf u ∈ rightBad (2 * X) y)
  let good := A.filter (fun u => u ∉ bad ∧ (5 * u - 2).primeFactorsList.length ≤ 3)
  have hSupport (u : ℕ) (hu : u ∈ A) : u ∈ roughPrimeCofactors X n y ∧
      Nat.Coprime (bandProduct y (lowerCut B)) (5 * u - 2) := by
    obtain ⟨huA, huPrime⟩ := mem_filter.mp hu
    obtain ⟨huRow, hAccept, hBand⟩ := mem_filter.mp huA
    exact ⟨mem_rough_prime_cofactors_of_wheel_sift hX hn hyX hWheel.1
      hWheel.2.2 huRow huPrime hAccept, hBand⟩
  have hWindow (u : ℕ) (hu : u ∈ A) : u ∈ cofactorWindow X :=
    (mem_rough_prime_cofactors.mp (hSupport u hu).1).1
  have hPhysical (u : ℕ) (hu : u ∈ A) :=
    cofactor_physical hX (mem_filter.mp hn).1 (hWindow u hu)
  have hShift (u : ℕ) (hu : u ∈ A) : 5 * u - 2 = rightOf u + 6 := by
    have hEq := (hPhysical u hu).2.2.2.1
    omega
  have hSize (u : ℕ) (hu : u ∈ A) : u ≤ X ∧ 5 * u - 2 ≤ X := by
    have hU := (mem_Ioc.mp (hWindow u hu)).2
    omega
  have hHigh (u : ℕ) (hu : u ∈ A) (r : ℕ) (hr : r ∈ (5 * u - 2).primeFactors) :
      lowerCut B ≤ r := by
    obtain ⟨hRough, hBand⟩ := hSupport u hu
    obtain ⟨_, _, _, _, _, _, hq₆, _, _⟩ := mem_rough_prime_cofactors.mp hRough
    have hSmall : ∀ p ∈ y.primesLE, ¬p ∣ 5 * u - 2 := by
      rw [hShift u hu]
      exact hq₆
    obtain ⟨hrPrime, hrDiv, htNe⟩ := Nat.mem_primeFactors.mp hr
    exact rough_of_small_and_band (by omega) hSmall hBand r
      ((Nat.mem_primeFactorsList htNe).mpr ⟨hrPrime, hrDiv⟩)
  have hRightSq (u : ℕ) (hu : u ∈ A) (hNot : u ∉ bad) :
      Squarefree (Chen39OneSidedSquarefree.rightProduct (rightOf u)) := by
    obtain ⟨_, huY, huPrime, _, hq₀, hq₂, hq₆, _, _⟩ :=
      mem_rough_prime_cofactors.mp (hSupport u hu).1
    obtain ⟨_, hqI, _, hEq, _⟩ := hPhysical u hu
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hqI
    have hqPos : 0 < rightOf u := (Nat.zero_le _).trans_lt hqL
    have hqX : rightOf u ≤ 2 * X := by omega
    have hqBad : rightOf u ∉ rightBad (2 * X) y := fun h => hNot (mem_filter.mpr ⟨hu, h⟩)
    exact right_squarefree hqPos hqX hy le_rfl hq₀ hq₂ hq₆ huY huPrime hEq hqBad
  have hSq (u : ℕ) (hu : u ∈ A) (_ : u.Prime) (hNot : u ∉ bad) :
      Squarefree (5 * u - 2) := by
    rw [hShift u hu]
    apply (hRightSq u hu hNot).squarefree_of_dvd
    unfold Chen39OneSidedSquarefree.rightProduct
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hInj : Set.InjOn rightOf (↑A : Set ℕ) := by
    intro u hu v hv e
    have hU := (hPhysical u hu).2.2.2.1
    have hV := (hPhysical v hv).2.2.2.1
    omega
  have hGoodCard : good.card ≤ (roughFiber X n y (rightHigh X y)).card := by
    apply card_le_card_of_injOn rightOf
    · intro u hu
      obtain ⟨huA, hNot, hLen⟩ := mem_filter.mp hu
      obtain ⟨huWindow, huY, huPrime, hu30, hq₀, hq₂, hq₆, hp₀, hp₂⟩ :=
        mem_rough_prime_cofactors.mp (hSupport u huA).1
      obtain ⟨hqN, hqI, hpI, hEq, _⟩ := hPhysical u huA
      have hRight : rightOf u ∈ cofactorRight X y := by
        refine mem_filter.mpr ⟨hqI, hq₀, hq₂, hq₆, ?_, hRightSq u huA hNot,
          u, huWindow, huY, hu30, huPrime, hEq⟩
        rwa [← hShift u huA]
      have hRightHigh : rightOf u ∈ rightHigh X y := by
        refine mem_rightHigh.mpr ⟨hRight, ?_⟩
        rw [← hShift u huA]
        exact hHigh u huA
      exact mem_filter.mpr ⟨hRightHigh, hqN, hpI, hp₀, hp₂⟩
    · intro u hu v hv e
      exact hInj (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
  have hBadCard : bad.card ≤ (rightBad (2 * X) y).card :=
    card_le_card_of_injOn rightOf (fun _ hu => (mem_filter.mp hu).2)
      (fun _ hu _ hv => hInj (mem_filter.mp hu).1 (mem_filter.mp hv).1)
  calc
    chargedMass B (observed X n y B a) = chargedMass B A :=
      (Chen39CofactorP3Witness.chargedMass_prime_filter _ _).symm
    _ ≤ Real.log (X : ℝ) * ((good.card : ℝ) + (bad.card : ℝ)) :=
      chargedMass_le_count hB hBX A good bad hSize hHigh hSq (fun _ hu _ hNot hLen =>
        mem_filter.mpr ⟨hu, hNot, hLen⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hGoodCard) (Nat.cast_le.mpr hBadCard)) (Real.log_natCast_nonneg X)

set_option maxHeartbeats 1200000 in
theorem relative_rough_supply_of_uniform_charged_mass (K : ℕ) (hMass : UniformChargedMassSupply K) :
    RelativeRoughSupply (lowExponent K) hardTargets rightHigh := by
  obtain ⟨c, hc, hMass⟩ := hMass
  obtain ⟨cV, hcV, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hAbs := Chen39FixedCofactorSquarefree.absorb (lowExponent_pos K)
    (by norm_num : (0 : ℝ) < 18) (show 0 < (c / 2) * cV by positivity)
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hMass, eventually_richert_radii K, hAbs, hLog, eventually_ge_atTop (480 : ℕ)] with
    X hMass hRadii hAbs hLog hX n hn
  let y := lowCut X K
  let B := richertBase X
  let V := density (rightRoots n) y
  let T := Real.log (X : ℝ)
  change c / 2 * (X : ℝ) * V ≤ ((roughFiber X n y (rightHigh X y)).card : ℝ)
  obtain ⟨hB, hy, hyB, hBX, hzX, _⟩ := hRadii
  have hBz : B ≤ lowerCut B := by
    unfold lowerCut
    calc
      B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hyShort : y ≤ X / 6 := (hyB.le.trans hBz).trans hzX
  have hyX : y ≤ X := hyShort.trans (Nat.div_le_self ..)
  have hT : 0 < T := zero_lt_one.trans_le hLog
  have hCut : (2 : ℝ) ≤ (X : ℝ) ^ lowExponent K := by
    have hTwo : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show 2 ≤ y by omega)
    exact hTwo.trans (Nat.floor_le (by positivity))
  have hBad : ((rightBad (2 * X) y).card : ℝ) ≤ c / 2 * (X : ℝ) * V := calc
    _ ≤ 18 * (X : ℝ) ^ (1 - lowExponent K) :=
      right_bad_card (show 120 ≤ X by omega) hCut
    _ ≤ ((c / 2) * cV) * (X : ℝ) / T ^ 6 := hAbs
    _ = (c / 2 * (X : ℝ)) * (cV / T ^ 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hDensity X n y (by omega) hyX hLog) (by positivity)
  obtain ⟨a, hWheel⟩ := exists_eligible_wheel n
  have haMass := hMass n hn a hWheel.1 hWheel.2.1
  have hUpper := charged_mass_le_highRough_card hX hn hB hBX hy hyShort hWheel
  have hCount : c * (X : ℝ) * V ≤
      ((roughFiber X n y (rightHigh X y)).card : ℝ) + ((rightBad (2 * X) y).card : ℝ) := by
    exact le_of_mul_le_mul_right (haMass.trans (hUpper.trans_eq (mul_comm T _))) hT
  linarith only [hCount, hBad]

#print axioms charged_mass_le_highRough_card
#print axioms relative_rough_supply_of_uniform_charged_mass

end
end Chen39CofactorP3HighRough

