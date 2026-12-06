import Chen39SixCaiCorrection

namespace Chen39CaiPrimeCoupling

open Finset Chen39CaiPhysicalPointwise Chen39SixCaiCorrection
open Chen39CaiSlidingBudget (badTail succeeds)
open Chen39CaiPointwise (indicator)
open Chen39AsymptoticSieveSign (divisorBand incidenceCount)
open scoped Classical
noncomputable section

open private physical_sum_bounds from Chen39CaiPhysicalPointwise
open private high eligible from Chen39CaiSlidingEight

def primeWeight (t : ℕ) : ℝ :=
  if t.Prime then Real.log (t : ℝ) else 0

abbrev P2 (t : ℕ) : Prop := t.primeFactorsList.length ≤ 2

def coupledRight (q : ℕ) : Prop := (q + 6).Prime ∧ P2 (q + 8)

def gate (q : ℕ) : ℝ := primeWeight (q + 6) * (indicator (P2 (q + 8)) : ℝ)

theorem forced_five_p2_iff {q u : ℕ} (hu : 1 < u) (h : q + 8 = 5 * u) :
    P2 (q + 8) ↔ u.Prime := by
  have hLen := (Nat.perm_primeFactorsList_mul (a := 5) (b := u)
    (by decide) (show u ≠ 0 by omega)).length_eq
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hLen
  simp only [List.length_append, List.length_cons, List.length_nil] at hLen
  rw [h]
  change (5 * u).primeFactorsList.length ≤ 2 ↔ u.Prime
  rw [hLen]
  constructor
  · intro hP
    have hPos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr hu)
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (show u.primeFactorsList.length = 1 by omega)
    have hp' : p.Prime := Nat.prime_of_mem_primeFactorsList (n := u) (by simp [hp])
    have hEq : p = u := by
      simpa [hp] using Nat.prod_primeFactorsList (show u ≠ 0 by omega)
    exact hEq ▸ hp'
  · intro hp
    simp [Nat.primeFactorsList_prime hp]

theorem forced_five_window {q u b L U : ℕ} (hb : b = 347 ∨ b = 647)
    (h : q + 8 = 5 * u) :
    (q % 1050 = b ∧ q ∈ Ioc L U) ↔
      u % 210 = (b + 8) / 5 ∧ u ∈ Ioc ((L + 8) / 5) ((U + 8) / 5) := by
  simp only [mem_Ioc]
  rcases hb with rfl | rfl <;> omega

theorem theta_times_tail_zero (X q : ℕ) :
    primeWeight (q + 6) * (badTail X q : ℝ) = 0 := by
  by_cases ht : (q + 6).Prime
  · simp [badTail, indicator, Nat.primeFactorsList_prime ht]
  · simp [primeWeight, ht]

theorem prime_no_middle_divisors {X t : ℕ} (hX : 1 ≤ X) (ht : t.Prime)
    (hLarge : (X : ℝ) ^ (1 / 3 : ℝ) < (t : ℝ)) : incidenceCount X t = 0 := by
  unfold incidenceCount
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hdDvd, hdBand⟩ := mem_filter.mp hd
  rcases ht.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hdDvd) with h | h
  · subst d
    have hLower : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 7 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    exact (not_lt_of_ge hLower) hdBand.1
  · subst d
    exact (not_le_of_gt hLarge) hdBand.2

theorem original_window_middle_lt {X q : ℕ} (hX : 64 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    (X : ℝ) ^ (1 / 3 : ℝ) < (q + 6 : ℕ) := by
  have hLo := (mem_Ioc.mp hq).1
  have hT : (2 : ℝ) ≤ (q + 6 : ℕ) := by exact_mod_cast (show 2 ≤ q + 6 by omega)
  have hXT : (X : ℝ) ≤ 2 * ((q + 6 : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 2 * (q + 6) by omega)
  have hCube : (X : ℝ) < ((q + 6 : ℕ) : ℝ) ^ (3 : ℕ) := by
    have hP : 0 < (((q + 6 : ℕ) : ℝ) - 2) * ((q + 6 : ℕ) : ℝ)^2 +
        2 * (((q + 6 : ℕ) : ℝ) - 2) * ((q + 6 : ℕ) : ℝ) +
        2 * ((q + 6 : ℕ) : ℝ) := by positivity
    nlinarith only [hXT, hP]
  calc
    _ < ((((q + 6 : ℕ) : ℝ) ^ (3 : ℕ)) : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hCube (by norm_num)
    _ = (q + 6 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

theorem theta_times_mark_zero {X q : ℕ} (hX : 64 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    primeWeight (q + 6) * keptMarkSign X (q + 6) = 0 := by
  by_cases ht : (q + 6).Prime
  · have hMarks := prime_no_middle_divisors (show 1 ≤ X by omega) ht
      (original_window_middle_lt hX hq)
    simp [keptMarkSign, hMarks]
  · simp [primeWeight, ht]

theorem theta_times_companionWeight {X q : ℕ} (hX : 64 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    primeWeight (q + 6) * companionWeight X (q + 6) = primeWeight (q + 6) := by
  unfold companionWeight
  rw [mul_add, mul_one, ← mul_div_assoc, theta_times_mark_zero hX hq, zero_div, add_zero]

theorem gated_score_le {X q : ℕ} {D : ℝ} (hX : 64 ≤ X)
    (hWindow : q ∈ Ioc (5 * X / 6) (7 * X / 8))
    (hScore : score X D q ≤ 4 * (indicator (succeeds q) : ℝ)) :
    Real.log (q : ℝ) * score X D q * gate q ≤
      if P2 (q + 2) ∧ coupledRight q then 4 * Real.log (X : ℝ)^2 else 0 := by
  by_cases ht : (q + 6).Prime
  · by_cases h8 : P2 (q + 8)
    · have hK : (q + 6).primeFactorsList.length ≤ 11 := by
        simp [Nat.primeFactorsList_prime ht]
      have hQU := (mem_Ioc.mp hWindow).2
      have hQX : q ≤ X := by omega
      have hTX : q + 6 ≤ X := by omega
      have hQ0 : 0 < q := by
        exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hWindow).1
      have hL := Real.log_natCast_nonneg X
      have hQ := Real.log_natCast_nonneg q
      have hT := Real.log_natCast_nonneg (q + 6)
      have hQUp : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast hQ0)
        (by exact_mod_cast hQX)
      have hTUp : Real.log ((q + 6 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast ht.pos)
        (by exact_mod_cast hTX)
      by_cases h2 : P2 (q + 2)
      · have hS : succeeds q := ⟨h2, hK⟩
        have hValue : score X D q ≤ 4 := by simpa [indicator, hS] using hScore
        have hGate : gate q = Real.log ((q + 6 : ℕ) : ℝ) := by simp [gate, primeWeight, ht, h8, indicator]
        rw [ite_eq_left ⟨h2, ht, h8⟩, hGate]
        calc
          _ ≤ Real.log (q : ℝ) * 4 * Real.log ((q + 6 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hValue hQ) hT
          _ = 4 * (Real.log (q : ℝ) * Real.log ((q + 6 : ℕ) : ℝ)) := by ring
          _ ≤ 4 * Real.log (X : ℝ)^2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hQUp hTUp hT hL) (by norm_num)
      · have hS : ¬ succeeds q := fun hs => h2 hs.1
        have hValue : score X D q ≤ 0 := by simpa [indicator, hS] using hScore
        rw [ite_eq_right (fun h => h2 h.1)]
        have hGate : gate q = Real.log ((q + 6 : ℕ) : ℝ) := by simp [gate, primeWeight, ht, h8, indicator]
        rw [hGate]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hQ hValue) hT
    · simp [gate, indicator, coupledRight, h8]
  · simp [gate, primeWeight, coupledRight, ht]

theorem gated_mass_le {X : ℕ} {D : ℝ} (hX : 64 ≤ X) (hD : D ≤ 19 / 40)
    (Q : Finset ℕ) (hWindow : Q ⊆ Ioc (5 * X / 6) (7 * X / 8))
    (hSq : ∀ q ∈ Q, Squarefree (q + 2))
    (hCut : ∀ q ∈ Q, ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13) :
    (∑ q ∈ Q, Real.log (q : ℝ) * score X D q * gate q) ≤
      4 * Real.log (X : ℝ)^2 * ((Q.filter fun q => P2 (q + 2) ∧ coupledRight q).card : ℝ) := calc
  _ ≤ ∑ q ∈ Q, (if P2 (q + 2) ∧ coupledRight q then 4 * Real.log (X : ℝ)^2 else 0) :=
    sum_le_sum fun q hq =>
      gated_score_le hX (hWindow hq) (score_le (by omega) hD (hWindow hq) (hSq q hq) (hCut q hq))
  _ = _ := by rw [← sum_filter]; simp [mul_comm]

theorem score_four_of_prime_two {X q : ℕ} (D : ℝ) (hX : 32 ≤ X)
    (hWindow : q ∈ Ioc (5 * X / 6) (7 * X / 8)) (hm : (q + 2).Prime)
    (ht : (q + 6).primeFactorsList.length ≤ 11) : score X D q = 4 := by
  let v := exponent X (q + 2)
  have hE : exponents X (q + 2) = {v} := by
    rw [exponents, ← Nat.toFinset_factors, Nat.primeFactorsList_prime hm]
    simp [v]
  obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hWindow
  have hLog := (physical_sum_bounds (show 16 ≤ X by omega)
    (show X ≤ 2 * (q + 2) by omega) (show q + 2 < X by omega) hm.squarefree).1
  rw [hE, sum_singleton] at hLog
  have hMiddle : (23 / 200 : ℝ) ≤ v :=
    (by norm_num : (23 / 200 : ℝ) ≤ 3 / 4).trans hLog
  have hC : ¬ v < Chen39CaiPointwise.c :=
    not_lt_of_ge ((by norm_num : Chen39CaiPointwise.c ≤ 3 / 4).trans hLog)
  have hD : ¬ v < Chen39CaiPointwise.d :=
    not_lt_of_ge ((by norm_num : Chen39CaiPointwise.d ≤ 3 / 4).trans hLog)
  simp [score, hE, badTail, indicator, not_lt_of_ge ht, Chen39CaiSlidingEight.positive,
    Chen39CaiSlidingEight.debit, Chen39CaiSlidingEight.eight, Chen39CaiSlidingEight.shiftedCuts,
    Chen39CaiPointwise.below, Chen39CaiPointwise.s7, Chen39CaiPointwise.highPair,
    Chen39CaiPointwise.firstTwo, high, eligible, filter_singleton, hC, hD, hMiddle,
    not_lt_of_ge hMiddle, and_assoc]

theorem two_point_same_row :
    let X := 96397
    let n := 144796
    let Q : Finset ℕ := {81197, 84347}
    n ∈ Chen39CofactorChenCore.hardTargets X ∧
    (∀ q ∈ Q, q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧
      q % 1050 = Chen39TrueChenShiftTransfer.rightWheel n ∧
      q.Prime ∧ (q + 2).Prime ∧ (n - q).Prime ∧ P2 (n - q + 2)) ∧
    (81197 + 6 : ℕ).Prime ∧ ¬ P2 (81197 + 8) ∧
    ¬ (84347 + 6 : ℕ).Prime ∧ P2 (84347 + 8) ∧
    (Q.filter coupledRight).card = 0 := by
  dsimp only
  have hOne : (81197 + 6 : ℕ).Prime := by norm_num
  have hOne8 : ¬ P2 (81197 + 8) := by
    rw [forced_five_p2_iff (u := 16241) (by decide) (by decide)]
    norm_num
  have hTwo : ¬ (84347 + 6 : ℕ).Prime := by norm_num
  have hTwo8 : P2 (84347 + 8) := by
    rw [forced_five_p2_iff (u := 16871) (by decide) (by decide)]
    norm_num
  have hLeftOne : P2 ((144796 : ℕ) - 81197 + 2) := by
    change (63601 : ℕ).primeFactorsList.length ≤ 2
    simp [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 63601)]
  have hLeftTwo : P2 ((144796 : ℕ) - 84347 + 2) := by
    change (60451 : ℕ).primeFactorsList.length ≤ 2
    have hP : Nat.Prime 61 := by norm_num
    have hR : Nat.Prime 991 := by norm_num
    rw [show (60451 : ℕ) = 61 * 991 by decide,
      (Nat.perm_primeFactorsList_mul hP.ne_zero hR.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hP, Nat.primeFactorsList_prime hR]
  refine ⟨?_, ?_, hOne, hOne8, hTwo, hTwo8, ?_⟩
  · norm_num [Chen39CofactorChenCore.hardTargets, ChenPowerRows.window, mem_Icc]
  · intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, hLeftOne⟩ <;>
        norm_num [mem_Ioc, Chen39TrueChenShiftTransfer.rightWheel]
    · refine ⟨?_, ?_, ?_, ?_, ?_, hLeftTwo⟩ <;>
        norm_num [mem_Ioc, Chen39TrueChenShiftTransfer.rightWheel]
  · have hFirst : ¬ coupledRight 81197 := fun h => hOne8 h.2
    have hSecond : ¬ coupledRight 84347 := fun h => hTwo h.1
    simp [hFirst, hSecond]

theorem same_row_primes_score_four (D : ℝ) :
    score 96397 D 81197 = 4 ∧ score 96397 D 84347 = 4 := by
  have hOne : (81197 + 6 : ℕ).Prime := by norm_num
  have hTwo :
      (84347 + 6 : ℕ).primeFactorsList.length ≤ 11 := by
    have hP : (67 : ℕ).Prime := by norm_num
    have hR : (1259 : ℕ).Prime := by norm_num
    rw [show (84347 + 6 : ℕ) = 67 * 1259 by decide,
      (Nat.perm_primeFactorsList_mul hP.ne_zero hR.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime hP, Nat.primeFactorsList_prime hR]
  exact ⟨score_four_of_prime_two D (by decide) (by norm_num [mem_Ioc]) (by norm_num)
      (by simp [Nat.primeFactorsList_prime hOne]),
    score_four_of_prime_two D (by decide) (by norm_num [mem_Ioc]) (by norm_num) hTwo⟩

theorem coupling_constants :
    let C : ℚ := (1001 / 1000) * 6 * (19 / 40) * (1 / 40) * (4 / 10^17) / (3 / 40)^3
    C < 8 / 10^15 ∧ 81 * C < 1 / 10^12 ∧ 405 * C < 4 / 10^12 ∧
      (8 / 3 : ℚ)^40 > 10^17 / 8 := by
  norm_num

#print axioms forced_five_p2_iff
#print axioms forced_five_window
#print axioms theta_times_tail_zero
#print axioms theta_times_companionWeight
#print axioms gated_mass_le
#print axioms score_four_of_prime_two
#print axioms two_point_same_row
#print axioms same_row_primes_score_four
#print axioms coupling_constants

end
end Chen39CaiPrimeCoupling
