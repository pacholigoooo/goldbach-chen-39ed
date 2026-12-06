import Chen39P2SwitchFiber
import Chen39CofactorP4Supply
import Chen39CofactorP3Witness

/-! Identifying the exact positive carrier with the usual affine sieve rows. -/

namespace Chen39P2ForwardCarrierBridge

open Finset GoldbachRoughFifth
open Chen39CofactorRoughSupply Chen39CofactorRoughTransfer
open Chen39CofactorBVRows Chen39CofactorP4Hybrid Chen39CofactorPrimeSieve Chen39CofactorChenCore
open Chen39TripleSwitch (sevenClass seven_class_units)
open Chen39P2SwitchDebit Chen39P2SwitchFiber
open scoped Classical

open private Chen39CofactorRoughSupply.roots Chen39CofactorRoughSupply.good_wheel
  from Chen39CofactorRoughSupply
open private Chen39CofactorP4Supply.accepts from Chen39CofactorP4Supply

theorem chosen_forward_wheel (n : ℕ) : Chen39CofactorP3Witness.EligibleWheel n (sevenClass n) := by
  have hClass : sevenClass n < 210 := by unfold sevenClass; split <;> decide
  refine ⟨hClass, (seven_class_units n).1, ?_⟩
  intro u hu
  have h30 := hu.of_dvd (show 30 ∣ 210 by decide)
  have h7 := hu.of_dvd (show 7 ∣ 210 by decide)
  have hc : (u : ZMod 7) = (sevenClass n : ZMod 7) := by
    rw [← ZMod.natCast_mod u 7, ← ZMod.natCast_mod (sevenClass n) 7]
    exact congrArg (fun a : ℕ => (a : ZMod 7)) h7
  change u % 30 = sevenClass n % 30 at h30
  refine ⟨h30.trans (seven_class_units n).2.2, ?_⟩
  rw [hc]
  have hN : n % 7 < 7 := Nat.mod_lt _ (by decide)
  unfold sevenClass companionRoots
  rw [← ZMod.natCast_mod n 7]
  generalize h : n % 7 = j at *
  interval_cases j <;> decide

noncomputable def forwardSifted (X n w Z : ℕ) : Finset ℕ :=
  survivors w Z (wheelRow 210 (sevenClass n) (X / 6) (7 * X / 40))
    (Chen39CofactorP4Supply.accepts n w)

/-- The forward BV rows and the forward Chen debit use identical prime points. -/
theorem forwardCarrier_eq_prime_sifted {X n w Z : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hwX : w ≤ X / 6) :
    forwardCarrier X n w Z = (forwardSifted X n w Z).filter Nat.Prime := by
  ext u
  constructor
  · intro hu
    obtain ⟨huR, huMod, huBand⟩ := mem_filter.mp hu
    obtain ⟨huWin, _, huP, _, hq₀, hq₂, hq₆, hp₀, hp₂⟩ := mem_rough_prime_cofactors.mp huR
    have hq := (cofactor_physical hX (mem_filter.mp hn).1 huWin).1
    have hL : 8 ≤ 5 * u := by have := (mem_Ioc.mp huWin).1; omega
    have hSmall : Chen39CofactorP4Supply.accepts n w u := by
      intro p hp hHit
      rw [Chen39CofactorRoughSupply.good_wheel] at hp
      obtain ⟨hpW, hp₇⟩ := mem_filter.mp hp
      have hpPrime := Nat.prime_of_mem_primesLE hpW
      let : Fact p.Prime := ⟨hpPrime⟩
      rw [Chen39CofactorRoughSupply.roots, dite_eq_left ⟨hpPrime, hp₇⟩, forbiddenUnits] at hHit
      have hAvoid := (avoids_companions_iff hL hq (ℓ := p)).mpr
        ⟨hq₀ p hpW, hq₂ p hpW, hq₆ p hpW, hp₀ p hpW, hp₂ p hpW⟩
      exact hAvoid (mem_filter.mp hHit).2.2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨huWin, huMod⟩, hSmall, huBand⟩, huP⟩
  · intro hu
    obtain ⟨huS, huP⟩ := mem_filter.mp hu
    obtain ⟨hRow, hSmall, hBand⟩ := mem_filter.mp huS
    have hWheel := chosen_forward_wheel n
    exact mem_filter.mpr ⟨mem_rough_prime_cofactors_of_wheel_sift hX hn hwX hWheel.1
      hWheel.2.2 hRow huP hSmall, (mem_filter.mp hRow).2, hBand⟩

private theorem prime_filter_weight (U : Finset ℕ) :
    (∑ u ∈ U.filter Nat.Prime, bvPrimeWeight u) = ∑ u ∈ U, bvPrimeWeight u := by
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hp : u.Prime <;> simp [bvPrimeWeight, hp]

theorem forward_base_eq_scaled_sieve {X n w Z : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hwX : w ≤ X / 6) :
    (∑ u ∈ forwardCarrier X n w Z, forwardWeight X u) =
      (∑ u ∈ forwardSifted X n w Z, bvPrimeWeight u) / Real.log (X : ℝ) := by
  rw [forwardCarrier_eq_prime_sifted hX hn hwX]
  simp only [forwardWeight, ← sum_div, prime_filter_weight]

theorem forward_mark_eq_scaled_sieve {X n w Z r : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hwX : w ≤ X / 6) :
    (∑ u ∈ forwardCarrier X n w Z with r ∣ switchValue u, forwardWeight X u) =
      (∑ u ∈ forwardSifted X n w Z with r ∣ switchValue u, bvPrimeWeight u) / Real.log (X : ℝ) := by
  rw [forwardCarrier_eq_prime_sifted hX hn hwX]
  have h : ((forwardSifted X n w Z).filter Nat.Prime).filter (fun u => r ∣ switchValue u) =
      ((forwardSifted X n w Z).filter (fun u => r ∣ switchValue u)).filter Nat.Prime := by
    ext u
    simp only [mem_filter]
    tauto
  rw [h]
  simp only [forwardWeight, ← sum_div, prime_filter_weight]

#print axioms chosen_forward_wheel
#print axioms forwardCarrier_eq_prime_sifted
#print axioms forward_base_eq_scaled_sieve
#print axioms forward_mark_eq_scaled_sieve

end Chen39P2ForwardCarrierBridge
