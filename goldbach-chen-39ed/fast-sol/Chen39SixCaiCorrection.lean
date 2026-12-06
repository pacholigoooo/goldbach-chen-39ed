import Chen39SixDivisorStock

namespace Chen39SixCaiCorrection

open Finset ArithmeticFunction Chen39AsymptoticSieveSign Chen39SixDivisorStock
open Chen39CaiSlidingBudget Chen39CaiSlidingEight Chen39CaiPhysicalPointwise
open Chen39CaiPointwise (indicator)
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def keptMarkSign (X t : ℕ) : ℝ :=
  if t.primeFactorsList.length ≤ 11 then (moebius t : ℝ) * (min 6 (incidenceCount X t) : ℕ) else 0

def companionWeight (X t : ℕ) : ℝ := 1 + keptMarkSign X t / 6

def score (X : ℕ) (D : ℝ) (q : ℕ) : ℝ :=
  let E := exponents X (q + 2)
  (positive shiftedCuts D E : ℝ) - (debit shiftedCuts D E : ℝ) - (badTail X q : ℝ)

theorem companionWeight_bounds (X t : ℕ) : 0 ≤ companionWeight X t ∧ companionWeight X t ≤ 2 := by
  unfold companionWeight keptMarkSign
  split
  · let K := min 6 (incidenceCount X t)
    have hCast : (K : ℝ) ≤ 6 := by exact_mod_cast (min_le_left 6 (incidenceCount X t))
    have hAbs : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := t)
    have hMu := abs_le.mp hAbs
    have hUpper := mul_le_mul_of_nonneg_right hMu.2 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    have hLower := mul_le_mul_of_nonneg_right hMu.1 (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
    change 0 ≤ 1 + (moebius t : ℝ) * K / 6 ∧ 1 + (moebius t : ℝ) * K / 6 ≤ 2
    constructor <;> linarith only [hUpper, hLower, hCast]
  · norm_num

theorem companionWeight_vanish {X t : ℕ} (hs : Squarefree t)
    (hK : t.primeFactorsList.length = 11) (hHit : 6 ≤ incidenceCount X t) :
    companionWeight X t = 0 := by
  unfold companionWeight keptMarkSign
  rw [ite_eq_left (le_of_eq hK), min_eq_left hHit, moebius_apply_of_squarefree hs, cardFactors_apply, hK]
  norm_num

theorem score_le {X q : ℕ} {D : ℝ} (hX : 32 ≤ X) (hD : D ≤ 19 / 40)
    (hWindow : q ∈ Ioc (5 * X / 6) (7 * X / 8)) (hSq : Squarefree (q + 2))
    (hCut : ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13) :
    score X D q ≤ 4 * (indicator (succeeds q) : ℝ) := by
  have h := pointwise_original (C := shiftedCuts) hX hWindow hD hSq hCut 11
  change _ ≤ _ + 4 * indicator (succeeds q) + _ at h
  have hTail : indicator ((q + 2).primeFactorsList.length ≤ 2 ∧
      11 < (q + 6).primeFactorsList.length) * tail shiftedCuts (exponents X (q + 2)) ≤ badTail X q := by
    unfold badTail indicator
    split <;> split <;> omega
  have h' : (positive shiftedCuts D (exponents X (q + 2)) : ℝ) ≤
      (debit shiftedCuts D (exponents X (q + 2)) : ℝ) +
        4 * (indicator (succeeds q) : ℝ) + (badTail X q : ℝ) := by
    exact_mod_cast (le_trans h (Nat.add_le_add_left hTail _))
  unfold score
  linarith only [h']

theorem weighted_score_le {X q : ℕ} {D : ℝ}
    (hScore : score X D q ≤ 4 * (indicator (succeeds q) : ℝ))
    (hSq : Squarefree (q + 6))
    (hHit : (q + 6).primeFactorsList.length = 11 → 6 ≤ incidenceCount X (q + 6)) :
    score X D q * companionWeight X (q + 6) ≤
      8 * (indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ goodFactors (q + 6)) : ℝ) := by
  obtain ⟨hLo, hUp⟩ := companionWeight_bounds X (q + 6)
  have hImp : ((q + 2).primeFactorsList.length ≤ 2 ∧ goodFactors (q + 6)) → succeeds q :=
    fun h => ⟨h.1, le_trans h.2 (by decide)⟩
  by_cases hGood : (q + 2).primeFactorsList.length ≤ 2 ∧ goodFactors (q + 6)
  · simp only [indicator, ite_eq_left hGood, Nat.cast_one, mul_one]
    have hBound : score X D q ≤ 4 := by simpa only [indicator, ite_eq_left (hImp hGood),
      Nat.cast_one, mul_one] using hScore
    exact (mul_le_mul_of_nonneg_right hBound hLo).trans
      (by linarith only [hUp])
  · simp only [indicator, ite_eq_right hGood, Nat.cast_zero, mul_zero]
    by_cases hS : succeeds q
    · have h11 : (q + 6).primeFactorsList.length = 11 := by
        unfold Chen39CaiSlidingBudget.succeeds at hS
        unfold goodFactors at hGood
        omega
      rw [companionWeight_vanish hSq h11 (hHit h11), mul_zero]
    · have hBound : score X D q ≤ 0 := by
        simpa only [indicator, ite_eq_right hS, Nat.cast_zero, mul_zero] using hScore
      exact mul_nonpos_of_nonpos_of_nonneg hBound hLo

def goodPoint (q : ℕ) : Prop :=
  (q + 2).primeFactorsList.length ≤ 2 ∧ goodFactors (q + 6)

theorem score_correction_identity (X : ℕ) (D : ℝ) (Q : Finset ℕ) :
    (∑ q ∈ Q, Real.log (q : ℝ) * (score X D q * companionWeight X (q + 6))) =
      (∑ q ∈ Q, Real.log (q : ℝ) * score X D q) +
        (∑ q ∈ Q, Real.log (q : ℝ) * score X D q * keptMarkSign X (q + 6)) / 6 := by
  rw [sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  unfold companionWeight
  ring

theorem count_from_correction {X : ℕ} {D K : ℝ} {Q : Finset ℕ} (hX : 1 < X)
    (hRange : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ X)
    (hScore : ∀ q ∈ Q, score X D q ≤ 4 * (indicator (succeeds q) : ℝ))
    (hSq : ∀ q ∈ Q, Squarefree (q + 6))
    (hHit : ∀ q ∈ Q, (q + 6).primeFactorsList.length = 11 → 6 ≤ incidenceCount X (q + 6))
    (hBase : 4 * Real.log (X : ℝ) * K ≤ ∑ q ∈ Q, Real.log (q : ℝ) * score X D q)
    (hCorr : -12 * Real.log (X : ℝ) * K ≤
      ∑ q ∈ Q, Real.log (q : ℝ) * score X D q * keptMarkSign X (q + 6)) :
    K / 4 ≤ ((Q.filter goodPoint).card : ℝ) := by
  have hSum :
      (∑ q ∈ Q, Real.log (q : ℝ) * (score X D q * companionWeight X (q + 6))) ≤
        8 * Real.log (X : ℝ) * ((Q.filter goodPoint).card : ℝ) := calc
    _ ≤ ∑ q ∈ Q, (if goodPoint q then 8 * Real.log (X : ℝ) else 0) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hPos, hHi⟩ := hRange q hq
      have hLogQ : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hPos)
      have hPoint := weighted_score_le (hScore q hq) (hSq q hq) (hHit q hq)
      change _ ≤ 8 * (indicator (goodPoint q) : ℝ) at hPoint
      by_cases hGood : goodPoint q
      · rw [ite_eq_left hGood]
        simp only [indicator, ite_eq_left hGood, Nat.cast_one, mul_one] at hPoint
        have hLogUp : Real.log (q : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hHi)
        have hMul := mul_le_mul_of_nonneg_left hPoint hLogQ
        linarith only [hMul, hLogUp]
      · rw [ite_eq_right hGood]
        simp only [indicator, ite_eq_right hGood, Nat.cast_zero, mul_zero] at hPoint
        exact mul_nonpos_of_nonneg_of_nonpos hLogQ hPoint
    _ = _ := by
      rw [← sum_filter]
      simp [mul_comm]
  rw [score_correction_identity] at hSum
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  apply le_of_mul_le_mul_left _ (show 0 < 8 * Real.log (X : ℝ) by positivity)
  linarith only [hSum, hBase, hCorr]

#print axioms companionWeight_bounds
#print axioms companionWeight_vanish
#print axioms score_le
#print axioms weighted_score_le
#print axioms count_from_correction

end
end Chen39SixCaiCorrection
