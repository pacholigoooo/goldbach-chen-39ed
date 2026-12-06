import Chen39PrimeQForwardMarked
import Chen39PrimeQForwardBasic
import Chen39PrimeQForwardSieve
import Chen39PrimeQReverseNormalize
import ChenSquareTailLarge

/-! Exact q+6 endpoint arithmetic and preservation of the physical low gates. -/

set_option autoImplicit false

namespace Chen39PrimeQForwardSupport

open Finset Filter FareyBrun ChenSquareSample.BrunCut
open Chen39PrimeQForwardRemainders (lowRoots)
open Chen39PrimeQForwardMarked (forwardRow)
open Chen39PrimeQForwardBasic (accepts)
open Chen39PrimeQForwardSieve (survivors)
open Chen39PrimeQReverseNormalize (anchored)
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel right_wheel_spec rightClass)
open Chen39P2MarkerIntegerLevel Chen39ReverseFareyBrun Chen39LinearSieveAudit
open ChenSquareSample.ChenMinor (powerFloor)
open Chen39TripleSwitchBV (lowPrimes)
open ChenAllResidueRows (stripFive)
open QuantRowsToJoint39OneSideP2 (cubeMarks)
open scoped Classical Topology

noncomputable section

open private ChenSixRoughWindow.raw_avoid_divisors from ChenSixRoughWindow
open private ChenAllResidueRows.coprime_thirty ChenAllResidueRows.stripped_small
  ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private Chen39TripleBVCompression.wheel_coprime from Chen39TripleBVCompression

private theorem combine_units {t : ℕ} (h₂ : t%2 ≠ 0) (h₃ : t%3 ≠ 0)
    (h₅ : t%5 ≠ 0) (h₇ : t%7 ≠ 0) : t.Coprime 210 :=
  (ChenAllResidueRows.coprime_thirty h₂ h₃ h₅).mul_right
    (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
      (h₇ ∘ Nat.mod_eq_zero_of_dvd)).symm)

/-- These are the small wheel tests on the exact chosen row. -/
theorem wheel_units {n q : ℕ} (hn : n%6=4) (hqn : q≤n) (hr : q%1050=rightWheel n) :
    (n-q).Coprime 210 ∧ (n-q+2).Coprime 210 ∧ (q+2).Coprime 210 ∧
      (q+6).Coprime 210 ∧ (stripFive (q+8)).Coprime 210 := by
  obtain ⟨hRows,h6,hp5,hp₂5,hp7,hp₂7,hp6,hp₂6,_,h25⟩ :=
    Chen39PrimeQWholeWindow.all_target_rows hn hqn hr
  have hr7 : q%7=rightWheel n%7 := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 7∣1050),hr]
  obtain ⟨_,_,_,hA,hB,hC,_,_⟩ := right_wheel_spec n
  have hrShift (j : ℕ) : (q+j)%7=(rightWheel n+j)%7 := by
    rw [Nat.add_mod q, Nat.add_mod (rightWheel n), hr7]
  have hq₂5 : (q+2)%5≠0 := by omega
  have hq₆5 : (q+6)%5≠0 := by omega
  have hq₂7 : (q+2)%7≠0 := (hrShift 2) ▸ hA
  have hq₆7 : (q+6)%7≠0 := (hrShift 6) ▸ hB
  have hq₈7 : (q+8)%7≠0 := (hrShift 8) ▸ hC
  have hU₃₀ := ChenAllResidueRows.stripped_small (t:=q+8) (by omega)
    (fun h => h25 (Nat.dvd_of_mod_eq_zero h))
  have hU₇ : (stripFive (q+8)).Coprime 7 := by
    refine ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr ?_).symm
    exact fun h => hq₈7 (Nat.mod_eq_zero_of_dvd (h.trans (ChenAllResidueRows.strip_dvd _)))
  exact ⟨combine_units (by omega) (by omega) hp5 hp7,
    combine_units (by omega) (by omega) hp₂5 hp₂7,
    combine_units (by omega) (by omega) hq₂5 hq₂7,
    combine_units (by omega) (by omega) hq₆5 hq₆7, hU₃₀.mul_right hU₇⟩

theorem prime_avoids_lower {w q : ℕ} (hq : q.Prime) (hwq : w<q) : Clean w q := by
  intro p hp hd
  obtain ⟨hpw,hP⟩ := Nat.mem_primesLE.mp hp
  exact (hpw.trans_lt hwq).ne ((hq.dvd_iff_eq hP.ne_one).mp hd).symm

theorem low_gates {n w q : ℕ} (hn : n%6=4) (hqn : q≤n) (hr : q%1050=rightWheel n)
    (hq : q.Prime) (hwq : w<q) (hAccept : accepts n w q) :
    Clean w q ∧ Clean w (q+2) ∧ Clean w (q+6) ∧ Clean w (stripFive (q+8)) ∧
      Clean w (n-q) ∧ Clean w (n-q+2) := by
  have hqClean := prime_avoids_lower hq hwq
  obtain ⟨hpU,hp₂U,hq₂U,htU,huU⟩ := wheel_units hn hqn hr
  have hJoint (p : ℕ) (hp : p∈w.primesLE) :
      ¬p∣q+2 ∧ ¬p∣q+6 ∧ ¬p∣stripFive (q+8) ∧ ¬p∣n-q ∧ ¬p∣n-q+2 := by
    obtain ⟨hpw,hP⟩ := Nat.mem_primesLE.mp hp
    by_cases h7 : 7<p
    · have hc := Chen39TripleBVCompression.wheel_coprime hP h7
      have hW : ¬p∣210 :=
        (hP.coprime_iff_not_dvd.mp hc.symm) ∘ (fun h => h.trans (by decide : 210∣1050))
      have hd : p ∈ FareyBrun.good 210 w := by
        unfold FareyBrun.good FareyBrun.primes
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.two_le,hpw⟩,hP⟩,hW⟩
      have hRaw : (q:ZMod p) ∉ ChenSixRoughWindow.rawRoots n p := by
        intro h
        refine hAccept p hd (mem_erase.mpr ⟨?_,h⟩)
        exact fun hz => hqClean p hp ((ZMod.natCast_eq_zero_iff q p).mp hz)
      obtain ⟨hL,_,hT,hL₂,hV,hU⟩ := ChenSixRoughWindow.raw_avoid_divisors hqn hRaw
      exact ⟨fun h => hV ((Chen39PrimeQWholeWindow.divisor_strip hP h7).mpr h),hT,hU,hL,
        fun h => hL₂ ((Chen39PrimeQWholeWindow.divisor_strip hP h7).mpr h)⟩
    · have hSmall : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
        have hp₂ := hP.two_le
        have hp₇ : p≤7 := by omega
        interval_cases p <;> first | decide | norm_num at hP
      have hpD : p ∣ 210 := by rcases hSmall with rfl|rfl|rfl|rfl <;> decide
      have no {t : ℕ} (h : t.Coprime 210) : ¬p∣t :=
        hP.coprime_iff_not_dvd.mp ((h.of_dvd_right hpD).symm)
      exact ⟨no hq₂U,no htU,no huU,no hpU,no hp₂U⟩
  exact ⟨hqClean,fun p hp => (hJoint p hp).1,fun p hp => (hJoint p hp).2.1,
    fun p hp => (hJoint p hp).2.2.1,fun p hp => (hJoint p hp).2.2.2.1,
    fun p hp => (hJoint p hp).2.2.2.2⟩

/-- X^(91/1000) cannot be an integer prime. The prime factorization of
X^91 would have 1000 as a multiple of 91 at that prime. -/
theorem lower_endpoint_ne_prime (X p : ℕ) (hp : p.Prime) :
    (X:ℝ)^(91/1000:ℝ) ≠ (p:ℝ) := by
  intro h
  have hReal : (X:ℝ)^(91:ℕ)=(p:ℝ)^(1000:ℕ) := by
    rw [← h,← Real.rpow_mul_natCast (Nat.cast_nonneg X),
      show (91/1000:ℝ)*((1000:ℕ):ℝ)=((91:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hNat : X^91=p^1000 := by exact_mod_cast hReal
  have hf := congrArg (fun k : ℕ => k.factorization p) hNat
  change (X^91).factorization p=(p^1000).factorization p at hf
  rw [Nat.factorization_pow X 91,Nat.factorization_pow_self hp,Finsupp.smul_apply,smul_eq_mul] at hf
  omega

theorem clean_t_of_band {X w q : ℕ} (hLow : Clean w (q+6))
    (hBand : (bandProduct w (markCut X)).Coprime (q+6)) (hw : 2≤w) :
    Clean (powerFloor X (91/1000)) (q+6) := by
  intro p hp hd
  obtain ⟨hpR,hpP⟩ := Nat.mem_primesLE.mp hp
  by_cases hpw : p≤w
  · exact hLow p (Nat.mem_primesLE.mpr ⟨hpw,hpP⟩) hd
  · have hpX : (p:ℝ) ≤ (X:ℝ)^(91/1000:ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp hpR
    have hpZ : p < markCut X := Nat.lt_ceil.mpr
      (hpX.lt_of_ne (lower_endpoint_ne_prime X p hpP).symm)
    have hpMem := mem_bandPrimes.mpr ⟨hpP, by
      rw [max_eq_right hw]
      exact Nat.lt_of_not_ge hpw, hpZ⟩
    have hpB : p∣bandProduct w (markCut X) := Finset.dvd_prod_of_mem id hpMem
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpP,hpB,hd⟩) hBand

private theorem cube_root_power (X : ℕ) : ((X:ℝ)^(1/3:ℝ))^3=X := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]

private theorem cube_lt_iff_lt_upper (X r : ℕ) : r ^ 3 < X ↔ r < markUpper X := by
  have hP := cube_root_power X
  rw [markUpper,Nat.lt_ceil]
  constructor
  · intro h
    by_contra! hh
    have h₀ := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg X) _) hh 3
    rw [hP] at h₀
    exact h.not_ge (by exact_mod_cast h₀)
  · intro h
    have h₀ := pow_lt_pow_left₀ h (Nat.cast_nonneg r) (by decide : (3:ℕ)≠0)
    rw [hP] at h₀
    exact_mod_cast h₀

private theorem upper_eq_of_cube_eq {X r : ℕ} (h : r^3=X) : r=markUpper X := by
  have hroot := cube_root_power X
  have hpow : (r:ℝ)^3=((X:ℝ)^(1/3:ℝ))^3 := by rw [hroot]; exact_mod_cast h
  have h₁ : (r:ℝ) = (X:ℝ)^(1/3:ℝ) :=
    (pow_left_inj₀ (Nat.cast_nonneg r) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
      (by decide : (3:ℕ)≠0)).mp hpow
  unfold markUpper
  rw [← h₁,Nat.ceil_natCast]

def rowMarks (X q : ℕ) : Finset ℕ :=
  (lowPrimes (markCut X) (markUpper X)).filter (fun r => r∣q+6)

/-- The sole possible upper endpoint is deleted by a single congruence. -/
theorem row_marks_eq_cube_marks {X q : ℕ} (ht : Clean (powerFloor X (91/1000)) (q+6))
    (hTop : ¬markUpper X∣q+6) : rowMarks X q = cubeMarks X (q+6) := by
  ext r
  simp only [rowMarks,lowPrimes,cubeMarks,mem_filter,mem_Ico,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨_,hrY⟩,hrP⟩,hrD⟩
    exact ⟨⟨hrP,hrD,by omega⟩,((cube_lt_iff_lt_upper X r).mpr hrY).le⟩
  · rintro ⟨⟨hrP,hrD,_⟩,hrCube⟩
    have hrLt : r^3<X := hrCube.lt_of_ne (fun h => hTop ((upper_eq_of_cube_eq h) ▸ hrD))
    have hrZ : markCut X≤r := by
      apply Nat.ceil_le.mpr
      by_contra! h
      have hrFloor : r≤powerFloor X (91/1000) := Nat.le_floor h.le
      exact ht r (Nat.mem_primesLE.mpr ⟨hrFloor,hrP⟩) hrD
    exact ⟨⟨⟨hrZ,(cube_lt_iff_lt_upper X r).mp hrLt⟩,hrP⟩,hrD⟩

end

end Chen39PrimeQForwardSupport

#print axioms Chen39PrimeQForwardSupport.low_gates
#print axioms Chen39PrimeQForwardSupport.clean_t_of_band
#print axioms Chen39PrimeQForwardSupport.row_marks_eq_cube_marks

