import Chen39FareyTail
import Chen39TrueRightRoughTransfer

namespace Chen39FareyPhysical

open Finset ChenSquareSample ChenSquareSample.BrunCut Chen39CofactorChenCore
open Chen39TrueRightRoughTransfer Chen39FareyDetector
open scoped Classical
noncomputable section

/-- Every prime and Chen condition on the right is evaluated at the same q. -/
def support (X Z : ℕ) :=
  (trueRights X Z).filter (fun q => q∈Ioc (5*X/6) (7*X/8))

def rightData (X Z : ℕ) (q : Fin (2*X+1)) : ℂ := if (q:ℕ)∈support X Z then 1 else 0

theorem norm_right (X Z : ℕ) (q : Fin (2*X+1)) : ‖rightData X Z q‖≤1 := by
  unfold rightData
  split <;> simp

def leftValue (D : ℕ) (w : ℕ→ℝ) (m : ℕ) :=
  ∑ d ∈ Icc 1 D, if d∣m*(m+2) then w d else 0

def LowerWeights (D Z : ℕ) (w : ℕ→ℝ) : Prop :=
  ∀ m, leftValue D w m ≤ if Clean Z m ∧ Clean Z (m+2) then 1 else 0

private theorem geometry {X Z n q : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (hq : q∈support X Z) :
    q≤n ∧ n-q∈Ioc (scale X) (2*scale X) ∧ q<2*X+1 := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).2
  obtain ⟨hl,hh⟩ := mem_Icc.mp (mem_filter.mp hn).1
  rw [mem_Ioc]
  unfold scale
  omega

theorem physical_sum {X Z n : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (D : ℕ) (w : ℕ→ℝ) :
    sieveSum D (fun d => (w d:ℂ)) (rightData X Z) n =
      ((∑ q ∈ support X Z,leftValue D w (n-q) : ℝ):ℂ) := by
  let S := support X Z
  have hF : (range (2*X+1)).filter (fun q => q∈S) = S := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => mem_range.mpr (geometry hX hn h).2.2))
  calc _ = ∑ q : Fin (2*X+1), if (q:ℕ)∈S then ((leftValue D w (n-q):ℝ):ℂ) else 0 := by
        unfold sieveSum
        simp only [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro q _
        by_cases hq : (q:ℕ)∈S
        · simp only [ite_eq_left hq,rightData,show (q:ℕ)∈support X Z from hq,ite_true,one_mul]
          unfold leftValue
          push_cast
          apply sum_congr rfl
          intro d hd
          rw [← mul_sum,physical_indicator (mem_Icc.mp hd).1 (geometry hX hn hq).1]
          split <;> simp
        · simp [rightData,S] at hq ⊢
          simp [hq]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => if q∈S then ((leftValue D w (n-q):ℝ):ℂ) else 0)]
      rw [← sum_filter,hF]
      push_cast
      rfl

/-- Any pointwise lower sieve on the left bounds the actual count on the
specified right interval. The true right support is independent of n. -/
theorem lower_count {X Z D n : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (w : ℕ→ℝ) (hw : LowerWeights D Z w) :
    (sieveSum D (fun d => (w d:ℂ)) (rightData X Z) n).re ≤
      ((roughFiber X n Z (trueRights X Z)).card:ℝ) := by
  rw [physical_sum hX hn,Complex.ofReal_re]
  let S := support X Z
  let good := S.filter (fun q => Clean Z (n-q) ∧ Clean Z (n-q+2))
  have hg : good ⊆ roughFiber X n Z (trueRights X Z) := by
    intro q hq
    obtain ⟨hs,hc⟩ := mem_filter.mp hq
    have h := geometry hX hn hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1,h.1,h.2.1,hc⟩
  calc _ ≤ ∑ q ∈ S, if Clean Z (n-q) ∧ Clean Z (n-q+2) then (1:ℝ) else 0 :=
          sum_le_sum (fun q _ => hw (n-q))
    _ = (good.card:ℝ) := by simp [good]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hg)

#print axioms physical_sum
#print axioms lower_count

end
end Chen39FareyPhysical
