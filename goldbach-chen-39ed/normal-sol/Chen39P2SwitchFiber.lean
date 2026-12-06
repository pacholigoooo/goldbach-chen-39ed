import Chen39P2SwitchDebit
import Chen39AffineP2Transfer
import Chen39FixedCofactorSquarefree
import Chen39CofactorP4Hybrid

/-! The actual forward carrier and squarefree loss for the fixed-five P₂ switch. -/

namespace Chen39P2SwitchFiber

open Finset Chen39P2SwitchDebit
open Chen39CofactorPrimeSieve Chen39CofactorRoughTransfer Chen39CofactorChenCore
open Chen39CofactorP4Hybrid Chen39AffineP2Transfer Chen39FixedCofactorSquarefree
open Chen39LinearSieveAudit (bandProduct)
open Chen39TripleSwitch (sevenClass)
open scoped Classical

noncomputable def forwardCarrier (X n w Z : ℕ) : Finset ℕ :=
  (roughPrimeCofactors X n w).filter fun u =>
    u % 210 = sevenClass n ∧ Nat.Coprime (bandProduct w Z) (switchValue u)

def squarefreeKeep (X w u : ℕ) : Prop := rightOf u ∉ rightBad (2 * X) w

noncomputable def forwardWeight (X u : ℕ) : ℝ :=
  GoldbachRoughFifth.bvPrimeWeight u / Real.log (X : ℝ)

/-- The two debits leave a lower bound on the literal rough P₂ fiber.
Both the marker and the reversed stock are tied to the original forward carrier. -/
theorem roughFiber_ge_switch_debits {X n w Z Y : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hw : 8 ≤ w) (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (hCube : X ≤ Y ^ 3) :
    let U := forwardCarrier X n w Z
    (∑ u ∈ U, forwardWeight X u) -
      markedTotal Z Y U (forwardWeight X) / 2 -
      (reverseDebit Y U (squarefreeKeep X w)).card / 2 -
      (rightBad (2 * X) w).card ≤
      ((roughFiber X n w (p2Right X w)).card : ℝ) := by
  dsimp only
  let U := forwardCarrier X n w Z
  let sf := squarefreeKeep X w
  have hSupport (u : ℕ) (hu : u ∈ U) := (mem_filter.mp hu).1
  have hWindow (u : ℕ) (hu : u ∈ U) : u ∈ cofactorWindow X :=
    (mem_rough_prime_cofactors.mp (hSupport u hu)).1
  have hPhysical (u : ℕ) (hu : u ∈ U) :=
    cofactor_physical hX (mem_filter.mp hn).1 (hWindow u hu)
  have hShift (u : ℕ) (hu : u ∈ U) : switchValue u = rightOf u + 6 := by
    have hEq := (hPhysical u hu).2.2.2.1
    unfold switchValue
    omega
  have hSize (u : ℕ) (hu : u ∈ U) : u ≤ X ∧ 0 < switchValue u ∧ switchValue u < X := by
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp (hWindow u hu)
    unfold switchValue
    omega
  have hHigh (u : ℕ) (hu : u ∈ U) (r : ℕ) (hr : r ∈ (switchValue u).primeFactors) :
      Z ≤ r := by
    obtain ⟨_, _, _, _, _, _, hq₆, _, _⟩ := mem_rough_prime_cofactors.mp (hSupport u hu)
    obtain ⟨hrPrime, hrDiv, htNe⟩ := Nat.mem_primeFactors.mp hr
    exact rough_of_small_and_band (t := switchValue u) (y := w) (z := Z) (by omega)
      (by rwa [hShift u hu]) (mem_filter.mp hu).2.2 r
      ((Nat.mem_primeFactorsList htNe).mpr ⟨hrPrime, hrDiv⟩)
  have hRightSq (u : ℕ) (hu : u ∈ U) (hsf : sf u) :
      Squarefree (Chen39OneSidedSquarefree.rightProduct (rightOf u)) := by
    obtain ⟨_, huW, huPrime, _, hq₀, hq₂, hq₆, _, _⟩ :=
      mem_rough_prime_cofactors.mp (hSupport u hu)
    obtain ⟨_, hqI, _, hEq, _⟩ := hPhysical u hu
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hqI
    exact right_squarefree ((Nat.zero_le _).trans_lt hqL) (by omega) hw le_rfl
      hq₀ hq₂ hq₆ huW huPrime hEq hsf
  have hSq (u : ℕ) (hu : u ∈ U) (hsf : sf u) : Squarefree (switchValue u) := by
    rw [hShift u hu]
    apply (hRightSq u hu hsf).squarefree_of_dvd
    unfold Chen39OneSidedSquarefree.rightProduct
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hInj : Set.InjOn rightOf (↑U : Set ℕ) := by
    intro u hu v hv e
    have hU := (hPhysical u hu).2.2.2.1
    have hV := (hPhysical v hv).2.2.2.1
    omega
  have hGood : (U.filter fun u => sf u ∧ (switchValue u).primeFactorsList.length ≤ 2).card ≤
      (roughFiber X n w (p2Right X w)).card := by
    apply card_le_roughFiber_of_prime_cofactor_p2 hX hn
    intro u hu
    obtain ⟨huU, huSf, huP₂⟩ := mem_filter.mp hu
    obtain ⟨huWindow, huW, huPrime, h30, hq₀, hq₂, hq₆, hp₀, hp₂⟩ :=
      mem_rough_prime_cofactors.mp (hSupport u huU)
    exact ⟨huWindow, huW, h30, huPrime, hq₀, hq₂, hq₆, (hShift u huU) ▸ huP₂,
      hRightSq u huU huSf, hp₀, hp₂⟩
  have hBad : (U.filter fun u => ¬ sf u).card ≤ (rightBad (2 * X) w).card := by
    apply card_le_card_of_injOn rightOf
    · intro u hu
      exact not_not.mp ((mem_filter.mp hu).2)
    · intro u hu v hv e
      exact hInj (mem_filter.mp hu).1 (mem_filter.mp hv).1 e
  have hDebit := p2_count_ge_debits hZ hZY U sf (forwardWeight X)
    (fun u hu => scaled_prime_weight_bounds (by omega) (hSize u hu).1)
    (fun u hu => ⟨(hSize u hu).2.1, (hSize u hu).2.2.trans_le hCube⟩) hHigh hSq
  have hGoodR : ((U.filter fun u => sf u ∧ (switchValue u).primeFactorsList.length ≤ 2).card : ℝ) ≤
      ((roughFiber X n w (p2Right X w)).card : ℝ) := by exact_mod_cast hGood
  have hBadR : ((U.filter fun u => ¬ sf u).card : ℝ) ≤ ((rightBad (2 * X) w).card : ℝ) := by
    exact_mod_cast hBad
  change (∑ u ∈ U, forwardWeight X u) - markedTotal Z Y U (forwardWeight X) / 2 -
    (reverseDebit Y U sf).card / 2 - (rightBad (2 * X) w).card ≤ _
  linarith only [hDebit, hGoodR, hBadR]

#print axioms roughFiber_ge_switch_debits

end Chen39P2SwitchFiber
