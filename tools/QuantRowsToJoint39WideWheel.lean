import QuantRowsToJoint39Assembly
import QuantRowsToJoint39DebitBudget

/-! Enlarge the right wheel while retaining all genuine local exclusions at
the primes dividing 1050. The two original mod-150 choices are contained in
this wheel. -/

namespace QuantRowsToJoint39WideWheel

open Finset Filter
open ChenSquareSample ChenSquareSample.BrunCut ChenAllResidueRows
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical Topology

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private QuantRowsToJoint39FourMoment.prime_dvd_1050_iff from QuantRowsToJoint39FourMoment

def wideWheel (q : ℕ) : Prop :=
  (q % 30 = 11 ∨ (q % 30 = 17 ∧ (q + 8) % 25 ≠ 0)) ∧
    ¬ 7 ∣ q ∧ ¬ 7 ∣ q+2 ∧ ¬ 7 ∣ q+6 ∧ ¬ 7 ∣ q+8

def wideLift : Finset ℕ := {11, 41, 71, 101, 131, 47, 77, 107, 137}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem lift_table : ∀ r : Fin 150,
    (r.val % 30 = 11 ∨ (r.val % 30 = 17 ∧ (r.val + 8) % 25 ≠ 0)) ↔ r.val ∈ wideLift := by
  unfold wideLift
  decide

theorem wide_mod150 {q : ℕ} :
    (q % 30 = 11 ∨ (q % 30 = 17 ∧ (q + 8) % 25 ≠ 0)) ↔ q % 150 ∈ wideLift := by
  let r : Fin 150 := ⟨q % 150, Nat.mod_lt _ (by decide)⟩
  have hEq : q ≡ r.val [MOD 150] := (Nat.mod_modEq q 150).symm
  have h30 : q % 30 = r.val % 30 := hEq.of_dvd (by decide : 30 ∣ 150)
  have h25 : (q + 8) % 25 = (r.val + 8) % 25 :=
    (hEq.of_dvd (by decide : 25 ∣ 150)).add_right 8
  rw [h30, h25]
  exact lift_table r

theorem rightWheel_subset {q : ℕ} (h : rightWheel q) : wideWheel q := by
  refine ⟨?_, h.2⟩
  rcases h.1 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem wide_mod_six {q : ℕ} (h : wideWheel q) : q % 6 = 5 := by
  rcases h.1 with h | h <;> omega

theorem wide_avoids_twenty_five {q : ℕ} (h : wideWheel q) : (q+8) % 25 ≠ 0 := by
  rcases h.1 with h | h
  · omega
  · exact h.2

private theorem shifted_dvd_modeq {n q a k : ℕ} (h : q ≡ a [MOD n])
    (ha : ¬ n ∣ a+k) : ¬ n ∣ q+k := by
  intro hq
  exact ha (Nat.modEq_zero_iff_dvd.mp
    ((h.add_right k).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq)))

theorem wideWheel_of_modEq {q a : ℕ} (h : q ≡ a [MOD 1050]) (ha : wideWheel a) :
    wideWheel q := by
  obtain ⟨ha, h0, h2, h6, h8⟩ := ha
  have h30 : q % 30 = a % 30 := h.of_dvd (by decide : 30 ∣ 1050)
  have h25 : (q+8) % 25 = (a+8) % 25 := (h.of_dvd (by decide : 25 ∣ 1050)).add_right 8
  have h7 : q ≡ a [MOD 7] := h.of_dvd (by decide : 7 ∣ 1050)
  refine ⟨by rwa [h30, h25], ?_, shifted_dvd_modeq h7 h2,
    shifted_dvd_modeq h7 h6, shifted_dvd_modeq h7 h8⟩
  simpa only [add_zero] using shifted_dvd_modeq (k := 0) h7 (by simpa only [add_zero] using h0)

private theorem strip_clean_five {q : ℕ} (h : wideWheel q) :
    ¬ 5 ∣ stripFive (q+8) := by
  rcases h.1 with h0 | ⟨h0, h25⟩
  · exact fun h => (by omega : ¬ 5 ∣ q+8) (h.trans (ChenAllResidueRows.strip_dvd _))
  · have hRaw : 5 ∣ q+8 := by omega
    rw [stripFive, ite_eq_left hRaw]
    intro hDiv
    obtain ⟨t, ht⟩ := hDiv
    have hEq : 5 * ((q+8)/5) = q+8 := Nat.mul_div_cancel' hRaw
    rw [ht] at hEq
    exact h25 (Nat.dvd_iff_mod_eq_zero.mp ⟨t, by omega⟩)

/-- Exactly the small-prime property used by the right divisor moments. -/
theorem clean_right_at_small_prime {p q : ℕ} (hp : p.Prime) (hp7 : p ≤ 7)
    (h : wideWheel q) :
    ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ stripFive (q + 8) := by
  have h6 := wide_mod_six h
  have hp2 := hp.two_le
  interval_cases p
  · refine ⟨by omega, by omega, by omega, ?_⟩
    intro hd
    exact (by omega : ¬ 2 ∣ q+8) (hd.trans (ChenAllResidueRows.strip_dvd _))
  · refine ⟨by omega, by omega, by omega, ?_⟩
    intro hd
    exact (by omega : ¬ 3 ∣ q+8) (hd.trans (ChenAllResidueRows.strip_dvd _))
  · exact ((by decide : ¬ Nat.Prime 4) hp).elim
  · rcases h.1 with h0 | h0 <;> exact ⟨by omega, by omega, by omega, strip_clean_five h⟩
  · exact ((by decide : ¬ Nat.Prime 6) hp).elim
  · exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun hd =>
      h.2.2.2.2 (hd.trans (ChenAllResidueRows.strip_dvd _))⟩

def leftSlot (T b : ℕ) : ℕ := (T + 1050 - b) % 1050

def compatibleRow (T b : ℕ) : Prop :=
  b < 1050 ∧ wideWheel b ∧ Clean 7 (leftSlot T b) ∧ Clean 7 (leftSlot T b + 2)

private theorem left_slot_modeq {T q b : ℕ} (hb : b < 1050) (hq : q ≤ T)
    (hMod : q % 1050 = b) : T-q ≡ leftSlot T b [MOD 1050] := by
  unfold leftSlot Nat.ModEq
  omega

private theorem clean_transfer {a b : ℕ} (he : a ≡ b [MOD 1050]) (h : Clean 7 b) : Clean 7 a := by
  intro p hp hD
  have hp7 := Nat.mem_primesLE.mp hp
  have hMod := he.of_dvd ((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hp7.2).mpr hp7.1)
  exact h p hp (Nat.modEq_zero_iff_dvd.mp (hMod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hD)))

theorem row_data {T b : ℕ} (h : compatibleRow T b) {q : ℕ} (hq : q ≤ T)
    (hMod : q % 1050 = b) :
    (T-q) % 1050 = leftSlot T b ∧ wideWheel q ∧
      Clean 7 q ∧ Clean 7 (q+2) ∧ Clean 7 (T-q) ∧ Clean 7 (T-q+2) := by
  obtain ⟨hb, hWheel, hp, hp₂⟩ := h
  have hR : q ≡ b [MOD 1050] := hMod.trans (Nat.mod_eq_of_lt hb).symm
  have hW := wideWheel_of_modEq hR hWheel
  have he := left_slot_modeq hb hq hMod
  have hEq : (T-q) % 1050 = leftSlot T b :=
    (show (T-q) % 1050 = leftSlot T b % 1050 from he).trans
      (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  have hQ (p : ℕ) (hp : p ∈ (7 : ℕ).primesLE) :=
    clean_right_at_small_prime (Nat.prime_of_mem_primesLE hp) (Nat.mem_primesLE.mp hp).1 hW
  exact ⟨hEq, hW, fun p hp => (hQ p hp).1, fun p hp => (hQ p hp).2.1,
    clean_transfer he hp, clean_transfer (he.add_right 2) hp₂⟩

/-- The old local row still certifies that there is an allowed row. The wide
count can then use any allowed row, including the other lifts. -/
theorem exists_compatible {T : ℕ} (hT : 1050 ≤ T) (h6 : T % 6 = 4) :
    ∃ b, compatibleRow T b := by
  obtain ⟨_, _, b, hb, hRow⟩ := select_rows h6
  have hqT : b ≤ T := by omega
  have hmod := Nat.mod_eq_of_lt hb
  obtain ⟨_, hWheel, _, _, hp, hp₂⟩ := hRow b hqT hmod
  have he := left_slot_modeq hb hqT hmod
  exact ⟨b, hb, rightWheel_subset hWheel,
    clean_transfer he.symm hp, clean_transfer (he.add_right 2).symm hp₂⟩

#print axioms wide_mod150
#print axioms clean_right_at_small_prime
#print axioms row_data
#print axioms exists_compatible

end QuantRowsToJoint39WideWheel