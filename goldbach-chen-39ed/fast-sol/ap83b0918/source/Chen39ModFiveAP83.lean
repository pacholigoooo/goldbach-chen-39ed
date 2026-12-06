import Conjectures.Cuts.Task83b0918ec06adfbe3b67046d

/-! Restrict the verified AP estimate to the three 39ed forms, expressed
in their common physical variable u. -/

namespace Chen39ModFiveAP83

open Finset Filter MeasureTheory
open GoldbachFourthMoment (phase phase_add)
open scoped Classical Topology
noncomputable section

abbrev Arm := Fin 3

def residue (i : Arm) : ℕ := 2 + i.val
def shift (i : Arm) : ℕ := 2 - i.val
def argument (i : Arm) (u : ℕ) : ℕ := 5 * (u - shift i) + residue i

private theorem shift_le (i : Arm) : shift i ≤ 2 := by unfold shift; omega

private theorem residue_bounds (i : Arm) : 2 ≤ residue i ∧ residue i ≤ 4 := by
  have := i.isLt
  unfold residue
  omega

private theorem residue_coprime (i : Arm) : (residue i).Coprime 5 := by
  fin_cases i <;> decide

theorem actual_arguments {u : ℕ} (hu : 2 ≤ u) :
    argument 0 u = 5 * u - 8 ∧ argument 1 u = 5 * u - 2 ∧
      argument 2 u = 5 * u + 4 := by
  change 5 * (u - 2) + 2 = 5*u-8 ∧ 5 * (u - 1) + 3 = 5*u-2 ∧
    5 * (u - 0) + 4 = 5*u+4
  omega

theorem endpoint_quotient (i : Arm) (u : ℕ) : argument i u / 5 = u - shift i := by
  have h := (residue_bounds i).2
  unfold argument
  omega

def coefficient (i : Arm) (L U u : ℕ) : ℂ :=
  if u ∈ Ioc L U then (InsideProgression.insideWeight 5 (residue i) (u - shift i) : ℂ) else 0

def spectrum (i : Arm) (L U : ℕ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (U+1) (coefficient i L U) t

theorem spectrum_eq_interval (i : Arm) (L U : ℕ) (t : ℝ) :
    spectrum i L U t =
      ∑ u ∈ Ioc L U, (InsideProgression.insideWeight 5 (residue i) (u-shift i) : ℂ) *
        phase ((u : ℝ) * t) := by
  have h : ((range (U+1)).filter (· ∈ Ioc L U)) = Ioc L U := by
    ext u
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  rw [spectrum,GoldbachWindow.poly,← h,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ Ioc L U <;> simp [coefficient,hu]

theorem spectrum_eq_prefix_difference (i : Arm) {L U : ℕ} (hL : 2 ≤ L)
    (hLU : L ≤ U) (t : ℝ) :
    spectrum i L U t = phase ((shift i : ℝ) * t) *
      (InsideProgression.insideSum 5 (residue i) (U-shift i) t -
       InsideProgression.insideSum 5 (residue i) (L-shift i) t) := by
  let h := shift i
  have h₂ : h ≤ L := (shift_le i).trans hL
  have hrange : range (L-h+1) ⊆ range (U-h+1) := by
    intro k hk
    exact mem_range.mpr ((mem_range.mp hk).trans_le
      (Nat.succ_le_succ (Nat.sub_le_sub_right hLU h)))
  have hdiff : (range (U-h+1)) \ (range (L-h+1)) = Ioc (L-h) (U-h) := by
    apply Finset.ext
    intro k
    rw [Finset.mem_sdiff,Finset.mem_range,Finset.mem_range,Finset.mem_Ioc]
    omega
  rw [spectrum_eq_interval]
  calc
    _ = ∑ k ∈ Ioc (L-h) (U-h), (InsideProgression.insideWeight 5 (residue i) k : ℂ) *
          phase (((k+h : ℕ) : ℝ) * t) := by
        refine sum_bij' (fun u _ => u-h) (fun k _ => k+h) ?_ ?_ ?_ ?_ ?_
        · intro u hu
          rw [mem_Ioc] at hu ⊢
          omega
        · intro k hk
          rw [mem_Ioc] at hk ⊢
          omega
        · intro u hu
          have hm := (mem_Ioc.mp hu).1
          omega
        · intro k _
          omega
        · intro u hu
          have hm := (mem_Ioc.mp hu).1
          change (InsideProgression.insideWeight 5 (residue i) (u-h) : ℂ) *
            phase ((u : ℝ) * t) =
            (InsideProgression.insideWeight 5 (residue i) (u-h) : ℂ) *
              phase ((((u-h)+h : ℕ) : ℝ) * t)
          rw [Nat.sub_add_cancel (h₂.trans hm.le)]
    _ = phase ((h : ℝ) * t) *
          ∑ k ∈ Ioc (L-h) (U-h), (InsideProgression.insideWeight 5 (residue i) k : ℂ) *
            phase ((k : ℝ) * t) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [Nat.cast_add,add_mul,phase_add]
        ring
    _ = _ := by
        rw [← hdiff,sum_sdiff_eq_sub hrange]
        rfl

def commonQ (U : ℕ) : ℕ := (Nat.log 2 (5 * U + 6)) ^ 12
def commonMinor (L U : ℕ) : Set ℝ := (InsideProgression.majorArcs (commonQ U) (L-2))ᶜ

theorem common_minor_measurable (L U : ℕ) : MeasurableSet (commonMinor L U) :=
  (InsideProgression.measurable_majorArcs _ _).compl

theorem endpoint_of_common_minor {i : Arm} {L U E : ℕ} (hL : 2 < L)
    (hLE : L ≤ E) (hEU : E ≤ U) {t : ℝ} (ht : t ∈ commonMinor L U) :
    t ∈ (InsideProgression.majorArcs ((Nat.log 2 (argument i E + 2)) ^ 12)
      (argument i E / 5))ᶜ := by
  have hM : L-2 ≤ argument i E / 5 := by
    rw [endpoint_quotient]
    have := shift_le i
    omega
  have hQ : (Nat.log 2 (argument i E + 2)) ^ 12 ≤ commonQ U := by
    unfold commonQ
    apply Nat.pow_le_pow_left _ _
    apply Nat.log_mono_right
    have hA := (residue_bounds i).2
    unfold argument
    omega
  have hMpos : 0 < ((L-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L-2 by omega)
  have hMreal : ((L-2 : ℕ) : ℝ) ≤ ((argument i E / 5 : ℕ) : ℝ) := by exact_mod_cast hM
  have hQreal : (((Nat.log 2 (argument i E + 2)) ^ 12 : ℕ) : ℝ) ≤ (commonQ U : ℝ) := by
    exact_mod_cast hQ
  have hWidth : (((Nat.log 2 (argument i E + 2)) ^ 12 : ℕ) : ℝ) /
      ((argument i E / 5 : ℕ) : ℝ) ≤ (commonQ U : ℝ) / ((L-2 : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_right hQreal (hMpos.trans_le hMreal).le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMpos hMreal)
  rintro ⟨d,c,hd,hq,hc,hcop,hnear⟩
  exact ht ⟨d,c,hd,hq.trans hQ,hc,hcop,hnear.trans hWidth⟩

def endpointBudget (i : Arm) (E : ℕ) : ℝ :=
  ((E - shift i : ℕ) : ℝ) / Real.log (argument i E : ℝ) ^ 4

def WindowEstimate : Prop :=
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ (i : Arm) (L U : ℕ), 2 < L → L ≤ U →
      N₀ ≤ argument i L → N₀ ≤ argument i U →
      (5 : ℝ) * Real.log (argument i L : ℝ) ^ 48 ≤ Real.sqrt (argument i L : ℝ) →
      (5 : ℝ) * Real.log (argument i U : ℝ) ^ 48 ≤ Real.sqrt (argument i U : ℝ) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ commonMinor L U →
        ‖spectrum i L U t‖ ≤ K * (endpointBudget i L + endpointBudget i U)

theorem modulus_five_window (hGRH : Goldbach.GRH) : WindowEstimate := by
  obtain ⟨K,hK,N₀,h⟩ := InsideProgression.uniform_of_grh hGRH
  refine ⟨K,hK,N₀,?_⟩
  intro i L U hL hLU h₁ h₂ h₃ h₄ t ht hm
  have ha : residue i < 5 := (residue_bounds i).2.trans_lt (by decide)
  have hLoc := h (argument i L) h₁ 5 (by decide) h₃ (residue i) ha (residue_coprime i) t ht
    (endpoint_of_common_minor (i:=i) hL le_rfl hLU hm)
  have hHic := h (argument i U) h₂ 5 (by decide) h₄ (residue i) ha (residue_coprime i) t ht
    (endpoint_of_common_minor (i:=i) hL hLU le_rfl hm)
  rw [endpoint_quotient,mul_div_assoc] at hLoc hHic
  rw [spectrum_eq_prefix_difference i hL.le hLU, norm_mul]
  have hn : ‖phase ((shift i : ℝ) * t)‖ = 1 := ProgressionPrimeSum.phase_norm _
  rw [hn,one_mul]
  unfold endpointBudget
  exact norm_sub_le _ _ |>.trans (by linarith only [hLoc,hHic])

theorem modulus_five_window_from_main : WindowEstimate := modulus_five_window LFunction_eq_zero_re

def uLower (X : ℕ) := (5 * X / 6 + 8) / 5
def uUpper (X : ℕ) := (7 * X / 8 + 2) / 5

theorem first_physical_window {X u : ℕ} (hu : 2 ≤ u) :
    u ∈ Ioc (uLower X) ((7 * X / 8 + 8) / 5) ↔
      5*u-8 ∈ Ioc (5*X/6) (7*X/8) := by
  simp only [uLower,mem_Ioc]
  omega

theorem second_physical_window {X u : ℕ} (hu : 2 ≤ u) :
    u ∈ Ioc ((5 * X / 6 + 2) / 5) (uUpper X) ↔
      5*u-2 ∈ Ioc (5*X/6) (7*X/8) := by
  simp only [uUpper,mem_Ioc]
  omega

/-- Both possible right endpoints are in the calibrated 39ed interval. -/
theorem common_physical_window {X u : ℕ} (hu : 2 ≤ u) :
    u ∈ Ioc (uLower X) (uUpper X) ↔
      5*u-8 ∈ Ioc (5*X/6) (7*X/8) ∧ 5*u-2 ∈ Ioc (5*X/6) (7*X/8) := by
  simp only [uLower,uUpper,mem_Ioc]
  omega

theorem physical_arguments_right (X u : ℕ) (hu : u ∈ Ioc (uLower X) (uUpper X)) :
    2 ≤ u := by
  have := (mem_Ioc.mp hu).1
  unfold uLower at *
  omega

#print axioms actual_arguments
#print axioms spectrum_eq_prefix_difference
#print axioms common_physical_window
#print axioms LFunction_eq_zero_re
#print axioms InsideProgression.uniform_of_grh
#print axioms Conjectures.Cuts.Task83b0918ec06adfbe3b67046d
#print axioms modulus_five_window_from_main

end
end Chen39ModFiveAP83
