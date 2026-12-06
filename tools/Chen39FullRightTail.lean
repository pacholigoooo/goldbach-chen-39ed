import Chen39PrefixEnergy
import Chen39FareySharpTail
import Chen39FareyPhysical

/-! Farey tails for all true right endpoints, with the physical truncation
restored independently at each target. -/

namespace Chen39FullRightTail

open Finset Chen39PrefixEnergy Chen39FareyDispersion Chen39FareyDetector
open Chen39FareyExceptional Chen39FareyTail Chen39FareySharpTail Chen39FareyPhysical
open Chen39OneDimensionalTransfer ChenSquareSample ChenSquareSample.BrunCut
open scoped BigOperators Classical

noncomputable section

def allRight (X : ℕ) : Finset (Fin (targetLength X)) :=
  univ.filter fun q => IsTrueRight (q:ℕ)

def allRightData (X : ℕ) (q : Fin (targetLength X)) : ℂ :=
  if q ∈ allRight X then 1 else 0

theorem all_right_energy (X : ℕ) : energy (allRightData X) = ((allRight X).card:ℝ) := by
  unfold energy
  calc
    (∑ q : Fin (targetLength X), ‖allRightData X q‖^2) =
        ∑ q : Fin (targetLength X), if q∈allRight X then (1:ℝ) else 0 := by
          apply sum_congr rfl
          intro q _
          by_cases hq : q∈allRight X <;> simp [allRightData,hq]
    _ = _ := by rw [←sum_filter]; simp

private theorem error_zero (X D Y : ℕ) (w : ℕ→ℂ) :
    (fun n : Fin (targetLength X) =>
      error X D Y w (0 : Fin (targetLength X)→ℂ) n)=0 := by
  funext n
  simp [error,sieveSum,contribution,transform]

private theorem error_add (X D Y : ℕ) (w : ℕ→ℂ)
    (U V : Fin (targetLength X)→ℂ) (n : ℕ) :
    error X D Y w (U+V) n=error X D Y w U n+error X D Y w V n := by
  have hs : sieveSum D w (U+V) n=sieveSum D w U n+sieveSum D w V n := by
    simp only [sieveSum,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  have hc : contribution (small D Y) (grouped D w) (U+V) n=
      contribution (small D Y) (grouped D w) U n+
      contribution (small D Y) (grouped D w) V n := by
    simp only [contribution,transform,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  simp only [error,hs,hc]
  abel

def restrictedError (X D Y : ℕ) (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ) (n : ℕ) : ℂ :=
  error X D Y w (cutBefore (n+1) B) n

def restrictedExceptions (X D Y : ℕ) (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ) (H : ℝ) :
    Finset (Fin (targetLength X)) :=
  univ.filter fun n => H≤‖restrictedError X D Y w B n‖

/-- The analytical tail only sees the true right square mass and pays a
squared binary depth for the target-dependent truncation. -/
theorem full_left_cut_tail {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ (X D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ) (H : ℝ), 0≤H →
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      ((restrictedExceptions X D Y w B H).card:ℝ)*H^2 ≤
        ((Nat.clog 2 (targetLength X):ℝ)+1)^2*
          (sieveBound (targetLength X) D*sieveBound (targetLength X) D*
            (C*(harmonic D:ℝ)^2*(Y:ℝ)^(ε-1))^2)*energy B := by
  obtain ⟨C,hC,hTail⟩ := physical_sharp hε hε₁
  refine ⟨C,hC,?_⟩
  intro X D Y hD hY w B H hH hw hsf
  let T (B : Fin (targetLength X)→ℂ) (n : Fin (targetLength X)) :=
    error X D Y w B n
  let K := sieveBound (targetLength X) D*sieveBound (targetLength X) D*
    (C*(harmonic D:ℝ)^2*(Y:ℝ)^(ε-1))^2
  have hK : 0≤K := by dsimp only [K]; exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hAdd (U V : Fin (targetLength X)→ℂ) : T (U+V)=T U+T V := by
    funext n
    exact error_add X D Y w U V n
  have hOp (B : Fin (targetLength X)→ℂ) : energy (T B)≤K*energy B :=
    hTail (targetLength X) (targetLength X) D Y hD hY w B hw hsf
  have hPrefix := full_bound T (error_zero X D Y w) hAdd hK hOp (fun n => (n:ℕ)+1) B
  exact (exceptional_card (fun n : Fin (targetLength X) =>
    restrictedError X D Y w B n) hH).trans hPrefix

/-- The full right factor allows all q, including q+6 above 2X. The
left polynomial is evaluated only at genuine nonnegative differences. -/
theorem exact_full_sieve (X D n : ℕ) (w : ℕ→ℝ) :
    sieveSum D (fun d => (w d:ℂ)) (cutBefore (n+1) (allRightData X)) n =
      ∑ q : Fin (targetLength X),
        if (q:ℕ)≤n ∧ q∈allRight X then (leftValue D w (n-q):ℂ) else 0 := by
  unfold sieveSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases hql : (q:ℕ)≤n
  · by_cases hqr : q∈allRight X
    · rw [ite_eq_left ⟨hql,hqr⟩]
      have hcut : (q:ℕ)<n+1 := Nat.lt_succ_iff.mpr hql
      simp only [cutBefore,hcut,allRightData,hqr,ite_true,one_mul]
      unfold leftValue
      push_cast
      apply sum_congr rfl
      intro d hd
      rw [←mul_sum,physical_indicator (mem_Icc.mp hd).1 hql]
      split <;> simp_all
    · simp [cutBefore,allRightData,hqr]
  · have hcut : ¬(q:ℕ)<n+1 := fun h => hql (Nat.lt_succ_iff.mp h)
    simp [cutBefore,hql,hcut]

def roughFullCount (X Z n : ℕ) : ℕ :=
  ((allRight X).filter (fun q : Fin (targetLength X) => (q:ℕ)≤n ∧ Clean Z (n-q) ∧ Clean Z (n-q+2))).card

theorem rough_count_lower (X Z D n : ℕ) (w : ℕ→ℝ) (hw : LowerWeights D Z w) :
    (sieveSum D (fun d => (w d:ℂ)) (cutBefore (n+1) (allRightData X)) n).re ≤
      (roughFullCount X Z n:ℝ) := by
  rw [exact_full_sieve,Complex.re_sum]
  have hB : ((roughFullCount X Z n:ℕ):ℝ)=
      ∑ q : Fin (targetLength X),
        if (q:ℕ)≤n ∧ q∈allRight X then
          (if Clean Z (n-q) ∧ Clean Z (n-q+2) then (1:ℝ) else 0)
        else 0 := by
    have hE : (allRight X).filter (fun q : Fin (targetLength X) => (q:ℕ)≤n ∧ Clean Z (n-q) ∧ Clean Z (n-q+2)) =
        univ.filter (fun q : Fin (targetLength X) => ((q:ℕ)≤n ∧ q∈allRight X) ∧
          Clean Z (n-q) ∧ Clean Z (n-q+2)) := by
      apply Finset.ext
      intro q
      simp only [mem_filter,mem_univ,true_and]
      tauto
    unfold roughFullCount
    rw [hE,show (((univ : Finset (Fin (targetLength X))).filter
        (fun q : Fin (targetLength X) => ((q:ℕ)≤n ∧ q∈allRight X) ∧ Clean Z (n-q) ∧ Clean Z (n-q+2))).card:ℝ) =
      ∑ _q ∈ (univ : Finset (Fin (targetLength X))).filter
        (fun q : Fin (targetLength X) => ((q:ℕ)≤n ∧ q∈allRight X) ∧ Clean Z (n-q) ∧ Clean Z (n-q+2)), (1:ℝ) by simp,
      sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : (q:ℕ)≤n ∧ q∈allRight X <;> simp [hq]
  rw [hB]
  apply sum_le_sum
  intro q _
  by_cases hq : (q:ℕ)≤n ∧ q∈allRight X
  · simp only [ite_eq_left hq,Complex.ofReal_re]
    exact hw (n-q)
  · simp [hq]

#print axioms all_right_energy
#print axioms full_left_cut_tail
#print axioms exact_full_sieve
#print axioms rough_count_lower

end

end Chen39FullRightTail

