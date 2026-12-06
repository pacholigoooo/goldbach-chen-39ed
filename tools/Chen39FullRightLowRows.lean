import Chen39FullRightTail
import Chen39PhysicalRowStability
import Chen39FullSharedLeft

/-! Low denominators for the genuine right prefixes. -/

namespace Chen39FullRightLowRows

open Finset ArithmeticFunction Chen39PrefixEnergy Chen39FullRightTail
open Chen39FareyExceptional Chen39FareyLowRows Chen39FareyDispersion Chen39FareyDetector
open Chen39FareyPhysical Chen39FareyRows Chen39PhysicalRowKernel Chen39PhysicalRowStability
open ChenZeroTransfer ChenSquareSample Chen39OneDimensionalTransfer
open scoped BigOperators Classical

noncomputable section

def rows (X h n : ℕ) : ℕ :=
  ((allRight X).filter (fun q : Fin (targetLength X) => (q:ℕ)≤n ∧ h∣(n-q)*(n-q+2))).card

theorem prefix_congruence_card {X h n : ℕ} (hh : 0<h) :
    congruenceMass h (cutBefore (n+1) (allRightData X)) n = (rows X h n:ℂ) := by
  let B := cutBefore (n+1) (allRightData X)
  have hS (q : Fin (targetLength X)) (hq : B q≠0) : (q:ℕ)≤n := by
    by_contra hn
    have hl : ¬(q:ℕ)<n+1 := fun h => hn (Nat.lt_succ_iff.mp h)
    exact hq (by simp [B,cutBefore,hl])
  rw [congruence_physical hh B hS]
  let A := (allRight X).filter
    (fun q : Fin (targetLength X) => (q:ℕ)≤n ∧ h∣(n-q)*(n-q+2))
  have hA : (A.card:ℂ)=∑ q : Fin (targetLength X), if q∈A then (1:ℂ) else 0 := by
    rw [←sum_filter]
    simp
  change _ = (A.card:ℂ)
  rw [hA]
  apply sum_congr rfl
  intro q _
  by_cases hq : (q:ℕ)≤n
  · by_cases hR : q ∈ allRight X
    · simp [A,B,cutBefore,allRightData,hq,hR]
    · simp [A,B,cutBefore,allRightData,hR]
  · simp [A,B,cutBefore,hq]

def low (X D Y n : ℕ) (w : ℕ→ℝ) : ℝ :=
  (contribution (small D Y) (grouped D (fun d => (w d:ℂ)))
    (cutBefore (n+1) (allRightData X)) n).re

/-- The low comparison is on the same full prefix, with the reflection
through n inside the divisibility condition. -/
theorem low_eq_mix (X D Y n : ℕ) (w : ℕ→ℝ)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    low X D Y n w = mix D Y w (fun h => (rows X h n:ℝ)) := by
  let B := cutBefore (n+1) (allRightData X)
  have H := low_ap_identity D Y (fun d => (w d:ℂ)) B n
    (fun d hd hdw => hsf d hd (fun hz => hdw (by simp [hz])))
  have E :
      (∑ d ∈ Icc 1 D, ((w d:ℂ)/(d:ℂ))*∑ k ∈ d.divisors.filter (fun k => k≤Y),
        ∑ h ∈ k.divisors, (moebius (k/h):ℂ)*
          (((h:ℂ)*((roots (d/h)).card:ℂ))*congruenceMass h B n)) =
      (mix D Y w (fun h => (rows X h n:ℝ)):ℂ) := by
    unfold mix
    push_cast
    apply sum_congr rfl
    intro d _
    congr 1
    apply sum_congr rfl
    intro k _ 
    apply sum_congr rfl
    intro h hh
    rw [prefix_congruence_card (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hh).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2))]
  exact congrArg Complex.re (H.trans E)

theorem low_model_error (X D Y n : ℕ) (w A : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    |low X D Y n w - mix D Y w A| ≤
      (harmonic D:ℝ)^4*∑ h ∈ Icc 1 Y, |(rows X h n:ℝ)-A h| := by
  rw [low_eq_mix X D Y n w hsf]
  exact row_error D Y w _ A hw hsf

/-- This extra hypothesis makes the polynomial lower weight genuine at the
left endpoint. A bound only for rough integers does not imply it. -/
def TrueLowerWeights (X D : ℕ) (w : ℕ→ℝ) : Prop :=
  ∀ p≤2*X, leftValue D w p ≤ if IsChen p then 1 else 0

theorem shared_of_good_low {X D Y : ℕ} {n : Fin (targetLength X)} {w : ℕ→ℝ} {H : ℝ}
    (hH : 0<H) (hw : TrueLowerWeights X D w)
    (hLow : 2*H≤low X D Y n w)
    (hGood : n∉restrictedExceptions X D Y (fun d => (w d:ℂ)) (allRightData X) H) :
    Shared n := by
  have hNorm : ‖restrictedError X D Y (fun d => (w d:ℂ)) (allRightData X) n‖ < H :=
    lt_of_not_ge (fun h => hGood (mem_filter.mpr ⟨mem_univ n,h⟩))
  have hPos :
      0 < (sieveSum D (fun d => (w d:ℂ)) (cutBefore ((n:ℕ)+1) (allRightData X)) n).re := by
    have hE := Complex.abs_re_le_norm
      (restrictedError X D Y (fun d => (w d:ℂ)) (allRightData X) n)
    have hL := (abs_le.mp hE).1
    change -‖restrictedError X D Y (fun d => (w d:ℂ)) (allRightData X) n‖ ≤
      (sieveSum D (fun d => (w d:ℂ)) (cutBefore ((n:ℕ)+1) (allRightData X)) n).re -
        low X D Y n w at hL
    linarith only [hL,hNorm,hLow,hH]
  by_contra hNo
  rw [exact_full_sieve,Complex.re_sum] at hPos
  have hNonpos : (∑ q : Fin (targetLength X),
      (if (q:ℕ)≤n ∧ q∈allRight X then (leftValue D w (n-q):ℂ) else 0).re)≤0 := by
    apply sum_nonpos
    intro q _
    by_cases hq : (q:ℕ)≤(n:ℕ) ∧ q∈allRight X
    · rw [ite_eq_left hq,Complex.ofReal_re]
      obtain ⟨hqn,hqr⟩ := hq
      have hnMax : (n:ℕ)≤2*X := by
        have hLt := n.isLt
        unfold targetLength at hLt
        omega
      have hqp : IsTrueRight (q:ℕ) := (mem_filter.mp hqr).2
      change IsChen (q:ℕ) ∧ IsChen ((q:ℕ)+6) at hqp
      have hLeft : ¬ IsChen ((n:ℕ)-q) := by
        intro hChen
        exact hNo ⟨(n:ℕ)-q,mem_range.mpr (by omega),hChen,
          by simpa only [Nat.sub_sub_self hqn] using hqp⟩
      simpa only [ite_eq_right hLeft] using hw ((n:ℕ)-q) (by omega)
    · rw [ite_eq_right hq]
      norm_num
  exact hNonpos.not_gt hPos

/-- Every input with the same divisor labels as a rough non-Chen
integer pays the same constant term. -/
theorem one_weight_nonpos {X D p : ℕ} {w : ℕ→ℝ} (hD : 1≤D) (hp : p≤2*X)
    (hw : TrueLowerWeights X D w) (hNo : ¬IsChen p)
    (hOnly : ∀ d∈Icc 1 D, d∣p*(p+2) → d=1) :
    w 1 ≤ 0 := by
  have hv : leftValue D w p = w 1 := by
    unfold leftValue
    rw [sum_eq_single 1]
    · simp
    · intro d hd hne
      exact ite_eq_right (fun hz => hne (hOnly d hd hz))
    · exact fun hn => (hn (mem_Icc.mpr ⟨le_rfl,hD⟩)).elim
  simpa only [hv,ite_eq_right hNo] using hw p hp

#print axioms one_weight_nonpos
#print axioms prefix_congruence_card
#print axioms low_eq_mix
#print axioms low_model_error
#print axioms shared_of_good_low

end

end Chen39FullRightLowRows

