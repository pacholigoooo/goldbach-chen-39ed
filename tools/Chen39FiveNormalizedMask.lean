import Chen39PeriodicBrunMask
import Chen39FiveNormalizedMoment
import QuantRowsToJoint39ExplicitFourier

/-! Both exact and auxiliary masks depend only on their own physical endpoint. -/
namespace Chen39FiveNormalizedMask

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open Chen39FiveNormalized Chen39FiveNormalizedMoment
open QuantRowsToJoint39Auxiliary (maskExponent savingExponent mask_exponent_slack power_cutoff_log_scale)
open QuantRowsToJoint39ExplicitFourier
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_dvd ChenSquareSample.RoughModel.tau_mul_le
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def localHit (right : Bool) : Chen39PeriodicBrunMask.LocalPredicate := fun _ x =>
  x = 0 ∨ x+2 = 0 ∨ 5*x-2 = 0 ∨ (right = true ∧ (5*x+4 = 0 ∨ 5*x+6 = 0))

def branchClean (right : Bool) (y n : ℕ) : Prop :=
  ∀ p ∈ y.primesLE, ¬p ∣ n ∧ ¬p ∣ n+2 ∧ ¬p ∣ restored n ∧
    (right = true → ¬p ∣ 5*n+4 ∧ ¬p ∣ 5*n+6)

noncomputable def exactMask (right : Bool) (Y n : ℕ) : ℝ :=
  Chen39PeriodicBrunMask.selector (localHit right) Y n

noncomputable def upperMask (right : Bool) (Y H b n : ℕ) : ℝ :=
  Chen39PeriodicBrunMask.upper (localHit right) Y H b n

theorem hit_iff {p n : ℕ} (right : Bool) (hn : 0 < n) :
    localHit right p (n : ZMod p) ↔
      p ∣ n ∨ p ∣ n+2 ∨ p ∣ restored n ∨ (right = true ∧ (p ∣ 5*n+4 ∨ p ∣ 5*n+6)) := by
  simp only [localHit,← ZMod.natCast_eq_zero_iff,restored,Nat.cast_sub (show 2 ≤ 5*n by omega),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

theorem clean_branch_iff {Y y n : ℕ} (right : Bool) (hn : 0 < n) (hy : y ≤ Y) :
    Clean y (Chen39PeriodicBrunMask.argument (localHit right) Y n) ↔ branchClean right y n := by
  rw [Chen39PeriodicBrunMask.clean_iff hy,branchClean]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [hit_iff right hn]
  tauto

theorem exactMask_eq {Y n : ℕ} (right : Bool) (hn : 0 < n) :
    exactMask right Y n = if branchClean right Y n then 1 else 0 := by
  rw [exactMask,Chen39PeriodicBrunMask.selector,clean_branch_iff right hn le_rfl]

noncomputable def branchMoment (right : Bool) (m n : ℕ) : ℝ :=
  divisorMoment m n * ((restored n).divisors.card : ℝ)^m *
    (if right then ((5*n+4 : ℕ).divisors.card : ℝ)^m*((5*n+6 : ℕ).divisors.card : ℝ)^m else 1)

theorem branchMoment_nonneg (right : Bool) (m n : ℕ) : 0 ≤ branchMoment right m n := by
  cases right <;> simp [branchMoment,divisorMoment] <;> positivity

theorem argument_divisors_le {Y n : ℕ} (right : Bool) (hn : 0 < n) :
    ((Chen39PeriodicBrunMask.argument (localHit right) Y n).divisors.card : ℝ) ≤ branchMoment right 1 n := by
  let L := n*(n+2)*restored n
  let R := (5*n+4)*(5*n+6)
  have hrestored : 0 < restored n := by unfold restored; omega
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hn (by omega)) hrestored
  have hR : 0 < R := by dsimp only [R]; positivity
  have hshort := (ChenSquareSample.RoughModel.tau_mul_le (Nat.mul_pos hn (by omega)) hrestored).trans
    (Nat.mul_le_mul_right _ (ChenSquareSample.RoughModel.tau_mul_le hn (by omega : 0 < n+2)))
  change L.divisors.card ≤ _ at hshort
  have hlong := ChenSquareSample.RoughModel.tau_mul_le (a := 5*n+4) (b := 5*n+6)
    (by omega) (by omega)
  change R.divisors.card ≤ _ at hlong
  cases right
  · have hd : Chen39PeriodicBrunMask.argument (localHit false) Y n ∣ L := by
      unfold Chen39PeriodicBrunMask.argument
      apply prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).prime)
      intro p hp
      have hP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hh := (hit_iff false hn).mp (mem_filter.mp hp).2
      simp only [L,hP.dvd_mul]
      tauto
    have h := (ChenSquareSample.RoughModel.tau_dvd hL hd).trans hshort
    simpa only [branchMoment,divisorMoment,pow_one,Nat.cast_mul,Bool.false_eq_true,ite_false,mul_one] using
      (Nat.cast_le (α := ℝ)).mpr h
  · have hd : Chen39PeriodicBrunMask.argument (localHit true) Y n ∣ L*R := by
      unfold Chen39PeriodicBrunMask.argument
      apply prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).prime)
      intro p hp
      have hP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hh := (hit_iff true hn).mp (mem_filter.mp hp).2
      simp only [L,R,hP.dvd_mul]
      tauto
    have h := (ChenSquareSample.RoughModel.tau_dvd (Nat.mul_pos hL hR) hd).trans
      ((ChenSquareSample.RoughModel.tau_mul_le hL hR).trans (Nat.mul_le_mul hshort hlong))
    simpa only [branchMoment,divisorMoment,pow_one,Nat.cast_mul,ite_true] using
      (Nat.cast_le (α := ℝ)).mpr h

/-- Each surviving gap pays its own rank with divisors of the actual three
or five integer forms at that endpoint. -/
theorem actual_bottom_payment {Y n : ℕ} (right : Bool) (hn : 0 < n) (hY : 2 ≤ Y) (H b : ℕ)
    (hGap : 0 < upperMask right Y H b n-exactMask right Y n) :
    ∃ j : Index Y, branchClean right (bottom j) n ∧
      upperMask right Y H b n-exactMask right Y n ≤
        branchMoment right 2 n/(2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j := by
  obtain ⟨j,hcl,_,hcost⟩ := Chen39PeriodicBrunMask.bottom_rank_payment hY H b n hGap
  refine ⟨j,(clean_branch_iff right hn (bottom_le hY j)).mp hcl,?_⟩
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (argument_divisors_le (Y := Y) right hn) 2
  have hpow : (branchMoment right 1 n)^2 = branchMoment right 2 n := by
    cases right <;> simp [branchMoment,divisorMoment] <;> ring
  rw [hpow] at h
  exact hcost.trans (div_le_div_of_nonneg_right h (by positivity))

theorem ranked_block_normalized_masks {Q : ℕ} (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (H b' : ℕ) :
    let γ := maskExponent (rankAlpha Q) H b'
    let κ := savingExponent (rankAlpha Q)
    ∀ᶠ N : ℕ in atTop,
      let B := 3*N
      let Y := powerFloor B γ
      2 ≤ Y ∧ Y ≤ smallCut B Q ∧ 0 < γ/4 ∧ γ/4 ≤ 1 ∧
        γ/4*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) ∧
        ∀ (b W K : ℕ) (η τ c₀ C δ : ℝ), RankedBlock N Q b W K η τ c₀ C δ →
          ∀ right : Bool, FourierBound (Ioc N (2*N))
            (fun n => canonicalU N Q b η τ n*upperMask right Y H b' n)
            ((N : ℝ)^(1-κ/2)) := by
  intro γ κ
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hγa : γ ≤ rankAlpha Q := by
    unfold γ maskExponent
    exact div_le_self hα.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) H,Nat.cast_nonneg (α := ℝ) b']))
  have hγ₁ : γ/4 ≤ 1 := by linarith only [hγa,hα₁]
  have hPower := power_cutoff_log_scale hγ (show γ ≤ 2*rankAlpha Q by linarith only [hγa,hα])
  have hMask := Chen39PeriodicBrunMask.fourier_upper_power hγ.le H b' (mask_exponent_slack hα H b')
  filter_upwards [hPower,hMask] with N hPower hMask
  intro B Y
  obtain ⟨hY,hYw,hYpow,hYlog⟩ := hPower
  refine ⟨hY,hYw,by positivity,hγ₁,hYlog,?_⟩
  intro b W K η τ c₀ C δ hb right
  exact hMask (localHit right) Y hY hYpow (Ioc N (2*N)) (canonicalU N Q b η τ) hb.fourier

#print axioms clean_branch_iff
#print axioms argument_divisors_le
#print axioms actual_bottom_payment
#print axioms ranked_block_normalized_masks

end Chen39FiveNormalizedMask
