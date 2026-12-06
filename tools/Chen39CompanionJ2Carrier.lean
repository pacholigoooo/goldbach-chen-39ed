import Chen39CompanionJ2Moment

/-! The exact source size for the truncated two-companion statistic, and
the missing long-divisor estimate on that same true witness family. -/

set_option autoImplicit false

namespace Chen39CompanionJ2Carrier

open Finset Filter ArithmeticFunction ChenSquareSample
open Chen39CompanionJ2Moment
open Chen39PrimeQEarlyBandTransfer Chen39PrimeQForwardTransfer
open Chen39PrimeQWholeWindow (RightData)
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open ChenAllResidueRows (stripFive)
open ChenSquareSample.BrunCut (Clean)
open ChenSquareSample.ChenMinor (powerFloor)
open scoped Classical Topology

noncomputable section

private theorem lower_five_normalized {w q : ℕ} (hw : 5 ≤ w) (hq : 5 ≤ q)
    (h5 : 5∣q+8) (hc : Clean w ((q+8)/5)) :
    Real.log 5/2 ≤ Real.log (q:ℝ)*j2Short w (q+8) := by
  let u := (q+8)/5
  let b := Real.log (q+8:ℕ)
  let a := Real.log (5:ℝ)
  let L := Real.log (q:ℝ)
  have hu : 0<u := by dsimp [u]; omega
  have he : 5*u=q+8 := Nat.mul_div_cancel' h5
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<q+8 by omega))
  have ha : 0<a := Real.log_pos (by norm_num)
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hlog : b=a+Real.log (u:ℝ) := by
    dsimp only [b,a]
    rw [←he,Nat.cast_mul,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hu.ne')]
    norm_num
  have huLog := Real.log_natCast_nonneg u
  have hNumer : a*b ≤ b^2-Real.log (u:ℝ)^2 := by
    rw [hlog]
    nlinarith only [mul_nonneg ha.le huLog]
  have hlower : a/b≤j2Short w (q+8) := by
    have h := j2_short_of_forced_five hw hu hc
    rw [he] at h
    rw [h]
    change a/b ≤ (b^2-Real.log (u:ℝ)^2)/b^2
    calc
      _ = a*b/b^2 := by field_simp [hb.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hNumer (sq_nonneg _)
  have hSquare : q+8≤q^2 := calc
    _ ≤ q*4 := by omega
    _ ≤ q*q := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [pow_two]
  have hL₂ : b≤2*L := by
    have hs := Real.log_le_log (show (0:ℝ)<((q+8:ℕ):ℝ) by positivity)
      (show ((q+8:ℕ):ℝ)≤(q:ℝ)^2 by exact_mod_cast hSquare)
    rw [Real.log_pow, Nat.cast_ofNat] at hs
    exact hs
  calc
    _ ≤ L*(a/b) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hb).mpr
      have h := mul_le_mul_of_nonneg_left hL₂ ha.le
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower hL

def ShortJoint (w : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, Real.log q*j2Short w (q+2)*j2Short w (q+8)

def FullJoint (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, Real.log q*j2 (q+2)*j2 (q+8)

def JointDeficit (w : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, Real.log q*(j2Short w (q+2)*j2Short w (q+8)-j2 (q+2)*j2 (q+8))

theorem short_joint_eq_full_add_deficit (w : ℕ) (S : Finset ℕ) :
    ShortJoint w S=FullJoint S+JointDeficit w S := by
  unfold ShortJoint FullJoint JointDeficit
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem full_joint_nonnegative (S : Finset ℕ) : 0≤FullJoint S := by
  unfold FullJoint
  exact sum_nonneg fun q _ => mul_nonneg (mul_nonneg (Real.log_natCast_nonneg q) (j2_nonneg _)) (j2_nonneg _)

theorem short_joint_card_lower {w : ℕ} {S : Finset ℕ} (hw : 5 ≤ w)
    (hS : ∀ q ∈ S, 5 ≤ q ∧ Clean w (q+2) ∧ Clean w (stripFive (q+8))) :
    Real.log 5/2*(S.card:ℝ)≤ShortJoint w S := by
  rw [mul_comm,←nsmul_eq_mul,←sum_const,ShortJoint]
  apply sum_le_sum
  intro q hq
  obtain ⟨hq₅,hv,hu⟩ := hS q hq
  rw [j2_short_of_clean (by omega) (by omega) hv,mul_one]
  by_cases h5 : 5∣q+8
  · rw [stripFive,ite_eq_left h5] at hu
    exact lower_five_normalized hw hq₅ h5 hu
  · rw [stripFive,ite_eq_right h5] at hu
    rw [j2_short_of_clean (by omega) (by omega) hu,mul_one]
    have hLog := Real.log_le_log (by norm_num : 0<(5:ℝ))
      (show (5:ℝ)≤q by exact_mod_cast hq₅)
    have hPos := Real.log_pos (show (1:ℝ)<5 by norm_num)
    linarith only [hLog,hPos]

theorem deficit_nonnegative {w : ℕ} {S : Finset ℕ} (hw : 5 ≤ w)
    (hS : ∀ q ∈ S, 5 ≤ q ∧ Squarefree (q+2) ∧ Squarefree (q+8) ∧
      Clean w (q+2) ∧ Clean w (stripFive (q+8))) :
    0≤JointDeficit w S := by
  apply sum_nonneg
  intro q hq
  obtain ⟨hq₅,hvS,huS,hv,hu⟩ := hS q hq
  have hv' : j2 (q+2) ≤ j2Short w (q+2) := by
    rw [j2_short_of_clean (by omega) (by omega) hv]
    exact j2_le_one (by omega) hvS
  have hu' : j2 (q+8) ≤ j2Short w (q+8) := by
    by_cases h5 : 5∣q+8
    · rw [stripFive,ite_eq_left h5] at hu
      exact forced_five_short_dominates hw (by omega) h5 huS hu
    · rw [stripFive,ite_eq_right h5] at hu
      rw [j2_short_of_clean (by omega) (by omega) hu]
      exact j2_le_one (by omega) huS
  exact mul_nonneg (Real.log_natCast_nonneg q) (sub_nonneg.mpr
    (mul_le_mul hv' hu' (j2_nonneg _) ((j2_nonneg _).trans hv')))

/-- Any relative saving on the actual missing tail produces the same-family
complete joint moment. The statement allows any positive fixed saving. -/
theorem full_joint_of_relative_tail {w : ℕ} {S : Finset ℕ} {δ : ℝ}
    (h : JointDeficit w S≤(1-δ)*ShortJoint w S) :
    δ*ShortJoint w S≤FullJoint S := by
  have he := short_joint_eq_full_add_deficit w S
  linarith only [h,he]

/-- The two-companion short moment is unconditional on exactly the already
proved .0921 witnesses. The normalized deficit is nonnegative. -/
theorem actual_short_joint_lower :
    ∃ (K : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, n∉E →
          let w := powerFloor X (companionExponent K)
          ∃ S : Finset ℕ, c*(X:ℝ)/Real.log X^6≤ShortJoint w S ∧
            0≤JointDeficit w S ∧
            ∀ q ∈ S, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
              q%1050=rightWheel n ∧
              RightData (companionBound K) X w q (921/10000) (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,c,ρ,hc,hρ,hρ₁,hh⟩ := true_left_and_prime_q_improved
  have hA : (0:ℝ)<Real.log 5/2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨K,(Real.log 5/2)*c,ρ,mul_pos hA hc,hρ,hρ₁,?_⟩
  have hPow := ((tendsto_rpow_atTop (exponent_pos K)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (5:ℝ)
  filter_upwards [hh,hPow,eventually_ge_atTop (480:ℕ)] with X hh hPow hX
  obtain ⟨E,hE,hRows⟩ := hh
  refine ⟨E,hE,?_⟩
  intro n hn hNE
  let w := powerFloor X (companionExponent K)
  have hw : 5 ≤ w := Nat.le_floor hPow
  obtain ⟨S,hCount,hAll⟩ := hRows n hn hNE
  have hD (q : ℕ) (hq : q∈S) :=
    (hAll q hq).2.2.2.2
  have hLarge (q : ℕ) (hq : q∈S) : 5 ≤ q := by
    have hLo := (mem_Ioc.mp (hD q hq).window).1
    change (5*X)/6<q at hLo
    omega
  have hShort := short_joint_card_lower hw (fun q hq => ⟨hLarge q hq,(hD q hq).cleanV,(hD q hq).cleanU⟩)
  have hDef := deficit_nonnegative hw (fun q hq => by
    have d := hD q hq
    have hS := d.squarefree
    change Squarefree ((q*(q+2))*((q+6)*(q+8))) at hS
    exact ⟨hLarge q hq,hS.of_mul_left.of_mul_right,hS.of_mul_right.of_mul_right,d.cleanV,d.cleanU⟩)
  refine ⟨S,?_,hDef,hAll⟩
  calc
    _ = (Real.log 5/2)*(c*(X:ℝ)/Real.log X^6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCount hA.le).trans hShort

end

end Chen39CompanionJ2Carrier

#print axioms Chen39CompanionJ2Carrier.short_joint_eq_full_add_deficit
#print axioms Chen39CompanionJ2Carrier.full_joint_of_relative_tail
#print axioms Chen39CompanionJ2Carrier.actual_short_joint_lower

