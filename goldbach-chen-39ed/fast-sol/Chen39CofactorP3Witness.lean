import Chen39CofactorP3Weights
import Chen39CofactorP4Supply
import Chen39FixedCofactorSquarefree
import Chen39CofactorChenSquarefree

/-! Conversion from the observed signed prime mass to squarefree right
support, keeping the prime cofactor and the Richert bound on the same row. -/

namespace Chen39CofactorP3Witness

open Finset Filter GoldbachRoughFifth
open Chen39CofactorP3Radii Chen39CofactorP3Weights Chen39CofactorP4Hybrid
open Chen39CofactorBVRows Chen39LinearSieveAudit Chen39CofactorRoughTransfer
open Chen39CofactorRoughSupply Chen39CofactorPrimeSieve Chen39CofactorChenCore
open Chen39FixedCofactorSquarefree Chen39CofactorChenSquarefree
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical Topology
noncomputable section

open private Chen39CofactorP4Supply.accepts from Chen39CofactorP4Supply
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree

def observed (X n y B a : ℕ) : Finset ℕ :=
  survivors y (lowerCut B) (wheelRow 210 a (X / 6) (7 * X / 40))
    (Chen39CofactorP4Supply.accepts n y)

def EligibleWheel (n a : ℕ) : Prop :=
  a < 210 ∧ a.Coprime 210 ∧
    ∀ u : ℕ, u ≡ a [MOD 210] → u % 30 = 11 ∧
      (5 : ZMod 7) * (u : ZMod 7) ∉ companionRoots n 7

theorem exists_eligible_wheel (n : ℕ) : ∃ a, EligibleWheel n a := by
  obtain ⟨a, ha, haC, haProp⟩ := companion_crt_class n ({7} : Finset ℕ) (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    decide)
  refine ⟨a, by simpa using ha, by simpa using haC, ?_⟩
  intro u hu
  have h := haProp u (by simpa using hu)
  exact ⟨h.1, h.2 7 (mem_singleton_self _)⟩

private theorem chargedMass_prime_filter (B : ℕ) (A : Finset ℕ) :
    chargedMass B (A.filter Nat.Prime) = chargedMass B A := by
  simp only [chargedMass_eq, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hPrime : u.Prime
  · simp [hPrime]
  · simp [bvPrimeWeight, hPrime]

set_option maxHeartbeats 1200000 in
/-- The actual observed mass is bounded by the surviving right integers
and the square-tail integers, at one prime log weight per integer. -/
theorem charged_mass_le_commonRough_card {X n y B a : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hB : 2 ≤ B) (hBX : X ≤ B ^ 108)
    (hy : 8 ≤ y) (hyX : y ≤ X / 6) (hWheel : EligibleWheel n a) :
    chargedMass B (observed X n y B a) ≤ Real.log (X : ℝ) *
      (((commonRough X n y).card : ℝ) + ((rightBad (2 * X) y).card : ℝ)) := by
  let A := (observed X n y B a).filter Nat.Prime
  let bad := A.filter (fun u => rightOf u ∈ rightBad (2 * X) y)
  let good := A.filter (fun u => u ∉ bad ∧ (5 * u - 2).primeFactorsList.length ≤ 3)
  have hSupport : ∀ u ∈ A, u ∈ roughPrimeCofactors X n y ∧
      Nat.Coprime (bandProduct y (lowerCut B)) (5 * u - 2) := by
    intro u hu
    obtain ⟨huA, huPrime⟩ := mem_filter.mp hu
    obtain ⟨huRow, hAccept, hBand⟩ := mem_filter.mp huA
    exact ⟨mem_rough_prime_cofactors_of_wheel_sift hX hn hyX hWheel.1
      hWheel.2.2 huRow huPrime hAccept, hBand⟩
  have hSize : ∀ u ∈ A, u ≤ X ∧ 5 * u - 2 ≤ X := by
    intro u hu
    have hU := (mem_Ioc.mp (mem_rough_prime_cofactors.mp (hSupport u hu).1).1).2
    omega
  have hHigh : ∀ u ∈ A, ∀ r ∈ (5 * u - 2).primeFactors, lowerCut B ≤ r := by
    intro u hu r hr
    obtain ⟨hRough, hBand⟩ := hSupport u hu
    obtain ⟨huWindow, _, _, _, _, _, hq₆, _, _⟩ := mem_rough_prime_cofactors.mp hRough
    obtain ⟨hL, _⟩ := mem_Ioc.mp huWindow
    have hEq : 5 * u - 2 = rightOf u + 6 := by unfold rightOf; omega
    have hSmall : ∀ p ∈ y.primesLE, ¬p ∣ 5 * u - 2 := by
      rw [hEq]
      exact hq₆
    obtain ⟨hrPrime, hrDiv, htNe⟩ := Nat.mem_primeFactors.mp hr
    exact rough_of_small_and_band (by omega) hSmall hBand r
      ((Nat.mem_primeFactorsList htNe).mpr ⟨hrPrime, hrDiv⟩)
  have hPhysical : ∀ u ∈ A, rightOf u ≤ n ∧
      rightOf u ∈ Ioc (scale X) (2 * scale X) ∧
      n - rightOf u ∈ Ioc (scale X) (2 * scale X) ∧ rightOf u + 8 = 5 * u := by
    intro u hu
    obtain ⟨hqN, hqI, hpI, hEq, _⟩ :=
      cofactor_physical hX (mem_filter.mp hn).1
        (mem_rough_prime_cofactors.mp (hSupport u hu).1).1
    exact ⟨hqN, hqI, hpI, hEq⟩
  have hShift : ∀ u ∈ A, 5 * u - 2 = rightOf u + 6 := by
    intro u hu
    have hEq := (hPhysical u hu).2.2.2
    omega
  have hRightSq : ∀ u ∈ A, u ∉ bad →
      Squarefree (Chen39OneSidedSquarefree.rightProduct (rightOf u)) := by
    intro u hu hNot
    obtain ⟨_, huY, huPrime, _, hq₀, hq₂, hq₆, _, _⟩ :=
      mem_rough_prime_cofactors.mp (hSupport u hu).1
    obtain ⟨_, hqI, _, hEq⟩ := hPhysical u hu
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hqI
    have hqPos : 0 < rightOf u := (Nat.zero_le _).trans_lt hqL
    have hqX : rightOf u ≤ 2 * X := by dsimp only [scale] at hqU; omega
    have hqBad : rightOf u ∉ rightBad (2 * X) y := fun h => hNot (mem_filter.mpr ⟨hu, h⟩)
    exact right_squarefree hqPos hqX hy le_rfl hq₀ hq₂ hq₆ huY huPrime hEq hqBad
  have hSq : ∀ u ∈ A, u.Prime → u ∉ bad → Squarefree (5 * u - 2) := by
    intro u hu _ hNot
    rw [hShift u hu]
    apply (hRightSq u hu hNot).squarefree_of_dvd
    unfold Chen39OneSidedSquarefree.rightProduct
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hInj : Set.InjOn rightOf (↑A : Set ℕ) := by
    intro u hu v hv huv
    have hU := (hPhysical u hu).2.2.2
    have hV := (hPhysical v hv).2.2.2
    omega
  have hGoodImage : good.image rightOf ⊆ commonRough X n y := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    obtain ⟨huA, hNot, hLength⟩ := mem_filter.mp hu
    obtain ⟨huWindow, huY, huPrime, hu30, hq₀, hq₂, hq₆, hp₀, hp₂⟩ :=
      mem_rough_prime_cofactors.mp (hSupport u huA).1
    obtain ⟨hqN, hqI, hpI, hEq⟩ := hPhysical u huA
    have hRight : rightOf u ∈ cofactorRight X y := by
      refine mem_filter.mpr ⟨hqI, hq₀, hq₂, hq₆, ?_, hRightSq u huA hNot,
        u, huWindow, huY, hu30, huPrime, hEq⟩
      rwa [← hShift u huA]
    exact mem_filter.mpr ⟨hRight, hqN, hpI, hp₀, hp₂⟩
  have hBadImage : bad.image rightOf ⊆ rightBad (2 * X) y := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hu).2
  have hGoodCard : good.card ≤ (commonRough X n y).card := by
    have hGoodInj : Set.InjOn rightOf (↑good : Set ℕ) := by
      intro u hu v hv e
      exact hInj (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
    rw [← card_image_of_injOn hGoodInj]
    exact card_le_card hGoodImage
  have hBadCard : bad.card ≤ (rightBad (2 * X) y).card := by
    have hBadInj : Set.InjOn rightOf (↑bad : Set ℕ) := by
      intro u hu v hv e
      exact hInj (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
    rw [← card_image_of_injOn hBadInj]
    exact card_le_card hBadImage
  calc
    chargedMass B (observed X n y B a) = chargedMass B A := (chargedMass_prime_filter _ _).symm
    _ ≤ Real.log (X : ℝ) * ((good.card : ℝ) + (bad.card : ℝ)) :=
      chargedMass_le_count hB hBX A good bad hSize hHigh hSq (fun _ hu _ hNot hLen =>
        mem_filter.mpr ⟨hu, hNot, hLen⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr hGoodCard) (Nat.cast_le.mpr hBadCard)) (Real.log_natCast_nonneg X)

/-- Actual signed mass with a possibly target-dependent admissible wheel. -/
def ChargedMassSupply (K : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X, ∃ a : ℕ,
    EligibleWheel n a ∧
      c * (X : ℝ) * density (rightRoots n) (lowCut X K) * Real.log (X : ℝ) ≤
        chargedMass (richertBase X) (observed X n (lowCut X K) (richertBase X) a)

/-- The same signed lower estimate uniformly in the coprime wheel class. -/
def UniformChargedMassSupply (K : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X, ∀ a : ℕ,
    a < 210 → a.Coprime 210 →
      c * (X : ℝ) * density (rightRoots n) (lowCut X K) * Real.log (X : ℝ) ≤
        chargedMass (richertBase X) (observed X n (lowCut X K) (richertBase X) a)

set_option maxHeartbeats 1200000 in
theorem richert_supply_of_charged_mass (K : ℕ) (hMass : ChargedMassSupply K) :
    RichertSupply (lowExponent K) := by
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
  change c / 2 * (X : ℝ) * V ≤ ((commonRough X n y).card : ℝ)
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
  obtain ⟨a, hWheel, haMass⟩ := hMass n hn
  have hUpper := charged_mass_le_commonRough_card hX hn hB hBX hy hyShort hWheel
  have hCount : c * (X : ℝ) * V ≤
      ((commonRough X n y).card : ℝ) + ((rightBad (2 * X) y).card : ℝ) := by
    exact le_of_mul_le_mul_right (haMass.trans (hUpper.trans_eq (mul_comm T _))) hT
  linarith only [hCount, hBad]

theorem richert_supply_of_uniform_charged_mass (K : ℕ) (hMass : UniformChargedMassSupply K) :
    RichertSupply (lowExponent K) := by
  apply richert_supply_of_charged_mass K
  obtain ⟨c, hc, hMass⟩ := hMass
  refine ⟨c, hc, ?_⟩
  filter_upwards [hMass] with X hX n hn
  obtain ⟨a, ha⟩ := exists_eligible_wheel n
  exact ⟨a, ha, hX n hn a ha.1 ha.2.1⟩

private theorem low_exponent_le_one (K : ℕ) : lowExponent K ≤ 1 := by
  unfold lowExponent
  apply (div_le_one (by positivity)).mpr
  linarith only [Nat.cast_nonneg (α := ℝ) K]

/-- The final transfer supplies a genuine left Chen prime and six-form
squarefreeness, with the right prime cofactor and P₃ shift on the same row. -/
theorem squarefree_cofactor_chens_of_uniform_charged_mass (K : ℕ)
    (hMass : UniformChargedMassSupply K) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X (lowExponent K)
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            (c * (X : ℝ) * density (rightRoots T) w ≤ ((fullSquarefreeChen X T Z w).card : ℝ)) ∧
            ((commonChen X T Z w).card : ℝ) / 2 ≤ ((fullSquarefreeChen X T Z w).card : ℝ) :=
  Chen39CofactorChenSquarefree.squarefree_cofactor_chens_of_richert_supply
    (lowExponent_pos K) (low_exponent_le_one K) (richert_supply_of_uniform_charged_mass K hMass)

#print axioms charged_mass_le_commonRough_card
#print axioms richert_supply_of_uniform_charged_mass
#print axioms squarefree_cofactor_chens_of_uniform_charged_mass

end
end Chen39CofactorP3Witness

