import Chen39CofactorChenTransfer
import Chen39CofactorCommonDensity
import ChenAllResidueRows

/-! A genuine right Chen prime with a bounded six-shift and a rough quotient
after removing at most one factor five. The analytic input is a relative
row bound on this actual right support. -/

namespace Chen39TrueChenShiftTransfer

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open Chen39CofactorChenCore Chen39CofactorChenTransfer
open ChenAllResidueRows (stripFive)
open scoped Classical Topology
noncomputable section

def shiftRights (K X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter (fun q =>
    q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧ (q % 150 = 47 ∨ q % 150 = 11) ∧ IsChen q ∧
    (q + 6).primeFactorsList.length ≤ K ∧
    Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧ Clean Z (stripFive (q + 8)))

/-- An additional least-factor cutoff can be retained by the same transfer. -/
def factorCutRights (K m X Z : ℕ) : Finset ℕ :=
  (shiftRights K X Z).filter (fun q => X ≤ (q + 6).minFac ^ m)

theorem factor_cut_membership {K m X Z q : ℕ} (hq : q ∈ factorCutRights K m X Z) :
    q ∈ shiftRights K X Z ∧ X ≤ (q + 6).minFac ^ m :=
  mem_filter.mp hq

theorem factor_cut_subset (K m X Z : ℕ) : factorCutRights K m X Z ⊆ shiftRights K X Z :=
  filter_subset _ _

theorem real_factor_cut_of_mem {K m X Z q : ℕ} (hm : 0 < m)
    (hq : q ∈ factorCutRights K m X Z) {r : ℕ} (hr : r.Prime) (hd : r ∣ q + 6) :
    (X : ℝ) ^ (1 / (m : ℝ)) ≤ (r : ℝ) := by
  have hBound : X ≤ r ^ m := (factor_cut_membership hq).2.trans
    (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hr.two_le hd) m)
  have hR : (X : ℝ) ≤ (r : ℝ) ^ m := by exact_mod_cast hBound
  have h := Real.rpow_le_rpow (Nat.cast_nonneg X) hR
    (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg r),
    mul_one_div_cancel (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), Real.rpow_one] at h
  exact h

def rightClass (n : ℕ) : ℕ := if n % 5 = 1 ∨ n % 5 = 4 then 47 else 11

/-- Four explicit rows cover all targets, with two rows on each five branch. -/
def rightWheel (n : ℕ) : ℕ :=
  if n % 7 = 2 ∨ n % 7 = 4 then
    if n % 5 = 1 ∨ n % 5 = 4 then 647 else 311
  else
    if n % 5 = 1 ∨ n % 5 = 4 then 347 else 11

theorem right_wheel_spec (n : ℕ) :
    let a := rightWheel n
    a < 1050 ∧ a % 150 = rightClass n ∧
      a % 7 ≠ 0 ∧ (a + 2) % 7 ≠ 0 ∧ (a + 6) % 7 ≠ 0 ∧ (a + 8) % 7 ≠ 0 ∧
      a % 7 ≠ n % 7 ∧ a % 7 ≠ (n + 2) % 7 := by
  dsimp only [rightWheel, rightClass]
  split <;> split <;> omega

theorem left_avoids_five {n q : ℕ} (hqN : q ≤ n) (hClass : q % 150 = rightClass n) :
    (n - q) % 5 ≠ 0 ∧ (n - q + 2) % 5 ≠ 0 := by
  unfold rightClass at hClass
  split at hClass <;> omega

theorem row_five_arithmetic {q : ℕ} (hq : q % 150 = 47 ∨ q % 150 = 11) :
    q % 6 = 5 ∧ (5 ∣ q + 8 ↔ q % 150 = 47) ∧ ¬ 25 ∣ q + 8 := by
  refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hMod := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro h
    have hMod := Nat.mod_eq_zero_of_dvd h
    omega

theorem narrow_row_geometry {X n q : ℕ} (hX : 480 ≤ X)
    (hn : X + X / 2 < n ∧ n ≤ 2 * X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    q ≤ n ∧ q ∈ Ioc (scale X) (2 * scale X) ∧ n - q ∈ Ioc (scale X) (2 * scale X) := by
  obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hq
  refine ⟨by omega, mem_Ioc.mpr ⟨?_, ?_⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩ <;>
    dsimp only [scale] <;> omega

theorem mem_rough_of_analytic_row {K X n Z q : ℕ} (hX : 480 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8))
    (hRes : q % 150 = rightClass n) (hChen : IsChen q)
    (hK : (q + 6).primeFactorsList.length ≤ K) (hq₀ : Clean Z q)
    (hq₂ : Clean Z (q + 2)) (hq₆ : Clean Z (q + 6))
    (hg : Clean Z (stripFive (q + 8))) (hp₀ : Clean Z (n - q)) (hp₂ : Clean Z (n - q + 2)) :
    q ∈ roughFiber X n Z (shiftRights K X Z) := by
  have ht := mem_Icc.mp (mem_filter.mp hn).1
  obtain ⟨hnq, hqBlock, hpBlock⟩ := narrow_row_geometry hX ⟨by omega, ht.2⟩ hq
  have hResidues : q % 150 = 47 ∨ q % 150 = 11 := by
    unfold rightClass at hRes
    split at hRes <;> simp [hRes]
  exact mem_filter.mpr
    ⟨mem_filter.mpr ⟨hqBlock, hq, hResidues, hChen, hK, hq₀, hq₂, hq₆, hg⟩,
      hnq, hpBlock, hp₀, hp₂⟩

theorem right_clean_of_shift_right {K X Z w q : ℕ} (hw : w ≤ Z)
    (hq : q ∈ shiftRights K X Z) : RightClean w q := by
  obtain ⟨_, _, _, _, _, hq₀, hq₂, hq₆, hg⟩ := mem_filter.mp hq
  intro r hr h7
  obtain ⟨hrL, hrP⟩ := Nat.mem_primesLE.mp hr
  have hrZ := Nat.mem_primesLE.mpr ⟨hrL.trans hw, hrP⟩
  refine ⟨hq₀ r hrZ, hq₂ r hrZ, hq₆ r hrZ, ?_⟩
  by_cases h5 : 5 ∣ q + 8
  · intro hd
    have hqg : q + 8 = 5 * ((q + 8) / 5) := by omega
    rw [hqg] at hd
    rcases hrP.dvd_mul.mp hd with h5' | hg'
    · exact (not_le_of_gt h7) ((Nat.le_of_dvd (by decide : 0 < 5) h5').trans (by decide))
    · exact hg r hrZ (by simpa only [stripFive, ite_eq_left h5] using hg')
  · simpa only [stripFive, ite_eq_right h5] using hg r hrZ

theorem true_both_chen_of_shift_supply {η : ℝ} {K : ℕ} {targets : ℕ → Finset ℕ}
    {F : ℕ → ℕ → Finset ℕ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hF : ∀ X Z, F X Z ⊆ shiftRights K X Z)
    (hSupply : RelativeRoughSupply η targets F) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X η
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((chenFiber X n w (F X Z)).card : ℝ) := by
  have hBound (X n : ℕ) (hn : n ∈ targets X) : n ≤ 2 * X :=
    (mem_Icc.mp (mem_filter.mp (hTargets X hn)).1).2
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hLift⟩ := chen_fibers_of_relative_supply hη hη₁ hBound
    (fun X Z => (hF X Z).trans (filter_subset ..))
    (fun X Z _ _ hw hq => right_clean_of_shift_right hw (hF X Z hq)) hSupply
  obtain ⟨v, hv, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)
  have hLarge := ((tendsto_rpow_atTop hα).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (5 : ℝ)
  refine ⟨Q, c * v, ρ, hα, mul_pos hc hv, hρ, hρ₁, ?_⟩
  filter_upwards [hLift, hLog, hLarge, eventually_ge_atTop (2 : ℕ)] with X hLift hLog hLarge hX Z w
  obtain ⟨hwLower, hwZ, E, hE, hCount⟩ := hLift
  have hRealX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hZX : Z ≤ X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hRealX hη₁
  refine ⟨(Nat.le_floor hLarge).trans hwLower, E, hE, ?_⟩
  intro n hn hne
  have hD := hDensity X n w hX (hwZ.trans hZX) hLog
  calc
    c * v * (X : ℝ) / Real.log (X : ℝ) ^ 6 =
        (c * (X : ℝ)) * (v / Real.log (X : ℝ) ^ 6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans (hCount n hn hne)

theorem same_q_membership {K X n Z w q : ℕ} (hq : q ∈ chenFiber X n w (shiftRights K X Z)) :
    let p := n - q
    p + q = n ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
      IsChen p ∧ IsChen q ∧ q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧ q % 6 = 5 ∧
      (q + 6).primeFactorsList.length ≤ K ∧ (5 ∣ q + 8 ↔ q % 150 = 47) ∧
      ¬ 25 ∣ q + 8 ∧ Clean Z (stripFive (q + 8)) := by
  obtain ⟨hR, hqn, hpBlock, hp, _, _⟩ := mem_filter.mp hq
  obtain ⟨hqBlock, hqNarrow, hRes, hChen, hK, _, _, _, hg⟩ := mem_filter.mp hR
  obtain ⟨h6, h5, h25⟩ := row_five_arithmetic hRes
  exact ⟨Nat.sub_add_cancel hqn, hpBlock, hqBlock, hp, hChen, hqNarrow, h6, hK, h5, h25, hg⟩

theorem chen_fiber_mono {X n w : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) :
    chenFiber X n w A ⊆ chenFiber X n w B := by
  intro q hq
  obtain ⟨hA, hLocal⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hAB hA, hLocal⟩

theorem five_branch_of_clean_left {K X n Z w q : ℕ} (hw : 5 ≤ w)
    (hq : q ∈ chenFiber X n w (shiftRights K X Z)) :
    ((n % 5 = 1 ∨ n % 5 = 4) → 5 ∣ q + 8) ∧
      ((n % 5 = 0 ∨ n % 5 = 2) → ¬ 5 ∣ q + 8) := by
  obtain ⟨hR, hqn, _, _, hp₀, hp₂⟩ := mem_filter.mp hq
  obtain ⟨_, _, hClass, _, _, _, _, _, _⟩ := mem_filter.mp hR
  have h5 := Nat.mem_primesLE.mpr ⟨hw, (by decide : Nat.Prime 5)⟩
  have hM₀ : (n - q) % 5 ≠ 0 := fun h => hp₀ 5 h5 (Nat.dvd_of_mod_eq_zero h)
  have hM₂ : (n - q + 2) % 5 ≠ 0 := fun h => hp₂ 5 h5 (Nat.dvd_of_mod_eq_zero h)
  have hAdd := Nat.add_mod (n - q) q 5
  rw [Nat.sub_add_cancel hqn] at hAdd
  have hM₃ : (n - q) % 5 ≠ 3 := by
    intro h
    apply hM₂
    calc
      (n - q + 2) % 5 = ((n - q) % 5 + 2 % 5) % 5 := Nat.add_mod (n - q) 2 5
      _ = 0 := by rw [h]
  have hP : (n - q) % 5 = 1 ∨ (n - q) % 5 = 2 ∨ (n - q) % 5 = 4 := by
    have hLt := Nat.mod_lt (n - q) (by decide : 0 < 5)
    interval_cases hResidue : (n - q) % 5 <;> simp_all
  rw [(row_five_arithmetic hClass).2.1]
  rcases hClass with hCase | hCase
  · have hQ : q % 5 = 2 := by rw [← Nat.mod_mod_of_dvd q (by decide : 5 ∣ 150), hCase]
    have hN : n % 5 = 1 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      rw [hAdd, hQ]
      rcases hP with h | h | h <;> norm_num [h]
    exact ⟨fun _ => hCase, fun _ _ => by omega⟩
  · have hQ : q % 5 = 1 := by rw [← Nat.mod_mod_of_dvd q (by decide : 5 ∣ 150), hCase]
    have hN : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 := by
      rw [hAdd, hQ]
      rcases hP with h | h | h <;> norm_num [h]
    exact ⟨fun _ => by omega, fun _ _ => by omega⟩

#print axioms real_factor_cut_of_mem
#print axioms right_wheel_spec
#print axioms five_branch_of_clean_left
#print axioms mem_rough_of_analytic_row
#print axioms true_both_chen_of_shift_supply
#print axioms same_q_membership

end
end Chen39TrueChenShiftTransfer
