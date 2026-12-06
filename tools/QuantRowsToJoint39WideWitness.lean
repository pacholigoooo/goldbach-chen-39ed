import QuantRowsToJoint39WideSquarefree
import QuantRowsToJoint39ForcedFiveExample

/-! Concrete additional compatible rows and the true finite witness that was
omitted by the original narrow wheel. -/

namespace QuantRowsToJoint39WideWheel

open Finset
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenAllResidueRows
open QuantRowsToJoint39ForcedFiveExample Sol39Chen
open scoped Classical
noncomputable section

open private QuantRowsToJoint39ForcedFiveExample.cutoff
  QuantRowsToJoint39ForcedFiveExample.clean_seven from QuantRowsToJoint39ForcedFiveExample
open private Chen39FiveAdjustedWeight.weight_nonneg from Chen39FiveAdjustedWeight

private theorem clean_transfer_210 {a b : ℕ} (he : a ≡ b [MOD 210]) (h : Clean 7 b) :
    Clean 7 a := by
  intro p hp hD
  obtain ⟨hp₇, hpP⟩ := Nat.mem_primesLE.mp hp
  have hp₂ := hpP.two_le
  have hpD : p ∣ 210 := by
    interval_cases p <;> first | decide | norm_num at *
  have hmod := he.of_dvd hpD
  exact h p hp (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hD)))

def forcedRowsSixteen : Finset ℕ := {227, 437, 647, 857}

/-- All four forced-five lifts can serve the same target class mod 210.
The former right residue was 647. -/
theorem compatible_for_sixteen {T r : ℕ} (hT : T % 210 = 16)
    (hr : r ∈ forcedRowsSixteen) : compatibleRow T r := by
  have hr' : r < 1050 ∧ r % 210 = 17 ∧ wideWheel r := by
    simp only [forcedRowsSixteen, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by unfold wideWheel; decide⟩
  obtain ⟨hr₁, hr₂, hR⟩ := hr'
  have hLeft : leftSlot T r ≡ 209 [MOD 210] := by
    unfold leftSlot
    have h₁ := (Nat.mod_modEq (T + 1050 - r) 1050).of_dvd (by decide : 210 ∣ 1050)
    have h₂ : T + 1050 - r ≡ 209 [MOD 210] := by
      unfold Nat.ModEq
      omega
    exact h₁.trans h₂
  have h209 : Clean 7 209 :=
    QuantRowsToJoint39ForcedFiveExample.clean_seven _ (by decide) (by decide) (by decide) (by decide)
  have h211 : Clean 7 (209 + 2) :=
    QuantRowsToJoint39ForcedFiveExample.clean_seven _ (by decide) (by decide) (by decide) (by decide)
  exact ⟨hr₁, hR, clean_transfer_210 hLeft h209,
    clean_transfer_210 (hLeft.add_right 2) h211⟩

/-- The old candidate set has zero joint adjusted mass at this scale, but
one of the newly admitted rows contains the genuine same-window witness. -/
theorem formerly_omitted_witness :
    32987 ∈ wideSquarefreeFixedPowerRight 35328 70576 exponent 437 := by
  obtain ⟨_, _, hp, hq, _, hpI, hqI, _⟩ := original_witness_same_box
  obtain ⟨_, hSF, hp₀, hp₂, hq₀, hq₂, h₆, h₈, _⟩ := alternative_wheel
  apply mem_filter.mpr
  refine ⟨?_, hSF⟩
  unfold wideFixedPowerRight
  rw [QuantRowsToJoint39ForcedFiveExample.cutoff]
  apply mem_filter.mpr
  exact ⟨hqI, hpI, hq, hp, hq₀, hq₂, hp₀, hp₂, by decide, by decide, h₆, h₈,
    by unfold wideWheel; decide, by decide⟩

theorem concrete_row_compatible : compatibleRow 70576 437 :=
  compatible_for_sixteen (by decide : (70576 : ℕ) % 210 = 16) (by decide)

open ArithmeticFunction in
private theorem positive_example_weight : 0 < Chen39FiveAdjustedWeight.weight 32987 := by
  have h₆ : (32993 : ℕ).Prime := by norm_num
  have hb : (6599 : ℕ).Prime := alternative_wheel.2.2.2.2.2.2.2.2
  unfold Chen39FiveAdjustedWeight.weight Chen39FiveAdjustedWeight.secondWeight
  rw [show (32987 : ℕ) + 6 = 32993 by decide, show (32987 : ℕ) + 8 = 32995 by decide]
  rw [ite_eq_left (by decide : 5 ∣ (32995 : ℕ)), show (32995 : ℕ) / 5 = 6599 by decide,
    vonMangoldt_apply_prime h₆, vonMangoldt_apply_prime hb]
  exact mul_pos (mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
    (mul_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem wide_row_positive_example :
    0 < ∑ q ∈ wideSquarefreeFixedPowerRight 35328 70576 exponent 437,
      Chen39FiveAdjustedWeight.weight q := by
  calc
    0 < Chen39FiveAdjustedWeight.weight 32987 := positive_example_weight
    _ ≤ _ := single_le_sum (fun q _ => Chen39FiveAdjustedWeight.weight_nonneg q)
      formerly_omitted_witness

/-- A positive adjusted mass on an allowed larger-wheel row supplies a
genuine witness in the frozen representation proposition. -/
theorem wide_positive_mass_witness {X T r : ℕ} {γ : ℝ}
    (h : 0 < ∑ q ∈ wideSquarefreeFixedPowerRight X T γ r,
      Chen39FiveAdjustedWeight.weight q) : HasRepresentation T := by
  have hExists : ∃ q ∈ wideSquarefreeFixedPowerRight X T γ r,
      0 < Chen39FiveAdjustedWeight.weight q := by
    by_contra! hz
    exact (not_le_of_gt h) (sum_nonpos hz)
  obtain ⟨q, hq, hPos⟩ := hExists
  obtain ⟨hQ, hSF⟩ := mem_filter.mp hq
  obtain ⟨_, hpI, hCq, hCp, _⟩ := mem_filter.mp
    (show q ∈ wideJointRight (3*X/5) T (powerFloor X γ) (powerFloor X γ) r from hQ)
  have hSub : T - (T-q) = q := by
    have hLo := (mem_Ioc.mp hpI).1
    omega
  refine ⟨T-q, mem_range.mpr (by omega), hCp, ?_⟩
  rw [hSub]
  exact ⟨hCq, Chen39FiveAdjustedWeight.support hSF hPos⟩

#print axioms compatible_for_sixteen
#print axioms formerly_omitted_witness
#print axioms wide_row_positive_example
#print axioms wide_positive_mass_witness

end
end QuantRowsToJoint39WideWheel