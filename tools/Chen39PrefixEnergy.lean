import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! A finite prefix restriction estimate for an arbitrary bounded operator. -/

namespace Chen39PrefixEnergy

open Finset
open scoped BigOperators Classical

noncomputable section

def cutBefore {M : ℕ} (c : ℕ) (B : Fin M → ℂ) : Fin M → ℂ :=
  fun q => if (q : ℕ) < c then B q else 0

def energy {M : ℕ} (B : Fin M → ℂ) : ℝ :=
  ∑ q : Fin M, ‖B q‖^2

private theorem square_split (x y : ℂ) {l : ℝ} (hl : 0 ≤ l) :
    l * ‖x+y‖^2 ≤ (l+1)*‖x‖^2 + l*(l+1)*‖y‖^2 := by
  calc
    _ ≤ l*(‖x‖+‖y‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) hl
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖-l*‖y‖)]

/-- If the input lies in a block of length 2^L, a row-dependent prefix costs
at most (L+1)^2 in the squared norm. The row endpoints can be arbitrary. -/
theorem relative_bound {M N : ℕ} (T : (Fin M → ℂ) → (Fin N → ℂ))
    (hZero : T 0=0)
    (hAdd : ∀ U V, T (U+V)=T U+T V) {K : ℝ} (hK : 0 ≤ K)
    (hOp : ∀ B, energy (T B) ≤ K*energy B) (c : Fin N → ℕ)
    (L a : ℕ) (B : Fin M → ℂ)
    (hSupp : ∀ q : Fin M, (q : ℕ) < a ∨ a+2^L ≤ (q : ℕ) → B q=0) :
    (∑ n : Fin N, ‖T (cutBefore (c n) B) n‖^2) ≤
      ((L:ℝ)+1)^2*K*energy B := by
  induction L generalizing a B with
  | zero =>
      have hPref (n : Fin N) : cutBefore (c n) B = if c n ≤ a then 0 else B := by
        funext q
        by_cases hc : c n ≤ a
        · rw [ite_eq_left hc]
          by_cases hq : (q : ℕ) < c n
          · have hz := hSupp q (Or.inl (hq.trans_le hc))
            simp [cutBefore,hq,hz]
          · simp [cutBefore,hq]
        · rw [ite_eq_right hc]
          by_cases hq : (q : ℕ) < c n
          · simp [cutBefore,hq]
          · have hz := hSupp q (Or.inr (by simp only [pow_zero]; omega))
            simp [cutBefore,hq,hz]
      have hp : (∑ n : Fin N, ‖T (cutBefore (c n) B) n‖^2) ≤ energy (T B) := by
        apply sum_le_sum
        intro n _
        rw [hPref]
        split
        · simp [hZero]
        · exact le_rfl
      simpa using hp.trans (hOp B)
  | succ L ih =>
      let m := a+2^L
      let BL : Fin M → ℂ := fun q => if (q : ℕ)<m then B q else 0
      let BR : Fin M → ℂ := fun q => if (q : ℕ)<m then 0 else B q
      have hSplit : m+2^L = a+2^(L+1) := by dsimp only [m]; rw [pow_succ]; omega
      have hBL : ∀ q : Fin M, (q:ℕ)<a ∨ a+2^L≤(q:ℕ) → BL q=0 := by
        intro q hq
        rcases hq with hq | hq
        · simp [BL,hSupp q (Or.inl hq)]
        · exact ite_eq_right (not_lt_of_ge hq)
      have hBR : ∀ q : Fin M, (q:ℕ)<m ∨ m+2^L≤(q:ℕ) → BR q=0 := by
        intro q hq
        rcases hq with hq | hq
        · exact ite_eq_left hq
        · rw [hSplit] at hq
          simp [BR,hSupp q (Or.inr hq)]
      have hEnergy : energy BL + energy BR = energy B := by
        unfold energy
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro q _
        by_cases hq : (q:ℕ)<m <;> simp [BL,BR,hq]
      have hl : 0 < (L:ℝ)+1 := by positivity
      let f : Fin N → ℂ := fun n =>
        if c n≤m then T (cutBefore (c n) BL) n else T (cutBefore (c n) BR) n
      let g : Fin N → ℂ := fun n => if c n≤m then 0 else T BL n
      have hDecomp (n : Fin N) : T (cutBefore (c n) B) n = f n+g n := by
        by_cases hc : c n≤m
        · have hIn : cutBefore (c n) B = cutBefore (c n) BL := by
            funext q
            by_cases hq : (q:ℕ)<c n
            · simp [cutBefore,BL,hq,hq.trans_le hc]
            · simp [cutBefore,hq]
          simp [f,g,hc,hIn]
        · have hIn : cutBefore (c n) B = BL+cutBefore (c n) BR := by
            funext q
            by_cases hm : (q:ℕ)<m
            · have hq : (q:ℕ)<c n := hm.trans (lt_of_not_ge hc)
              simp [cutBefore,BL,BR,hm,hq]
            · simp [cutBefore,BL,BR,hm]
          rw [hIn,hAdd]
          simp [f,g,hc,add_comm]
      have hF : energy f ≤ ((L:ℝ)+1)^2*K*energy B := by
        calc
          _ ≤ (∑ n : Fin N, ‖T (cutBefore (c n) BL) n‖^2) +
              ∑ n : Fin N, ‖T (cutBefore (c n) BR) n‖^2 := by
                unfold energy
                rw [← sum_add_distrib]
                apply sum_le_sum
                intro n _
                by_cases hn : c n ≤ m <;> simp [f,hn]
          _ ≤ (((L:ℝ)+1)^2*K*energy BL)+(((L:ℝ)+1)^2*K*energy BR) :=
            add_le_add (ih a BL hBL) (ih m BR hBR)
          _ = _ := by rw [← mul_add,hEnergy]
      have hG : energy g ≤ K*energy B := by
        have hBR₀ : 0≤energy BR := sum_nonneg (fun _ _ => sq_nonneg _)
        have hLE : energy BL≤energy B := hEnergy ▸ le_add_of_nonneg_right hBR₀
        calc
          _ ≤ energy (T BL) := by
            unfold energy
            apply sum_le_sum
            intro n _
            by_cases hn : c n≤m <;> simp [g,hn]
          _ ≤ K*energy BL := hOp BL
          _ ≤ _ := mul_le_mul_of_nonneg_left hLE hK
      have hAll : ((L:ℝ)+1)*(∑ n : Fin N, ‖T (cutBefore (c n) B) n‖^2) ≤
          ((L:ℝ)+1+1)*energy f + ((L:ℝ)+1)*((L:ℝ)+1+1)*energy g := by
        unfold energy
        rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
        exact sum_le_sum (fun n _ => hDecomp n ▸ square_split (f n) (g n) hl.le)
      apply le_of_mul_le_mul_left _ hl
      calc
        _ ≤ _ := hAll
        _ ≤ ((L:ℝ)+1+1)*(((L:ℝ)+1)^2*K*energy B) +
          ((L:ℝ)+1)*((L:ℝ)+1+1)*(K*energy B) :=
          add_le_add (mul_le_mul_of_nonneg_left hF (by positivity))
            (mul_le_mul_of_nonneg_left hG (by positivity))
        _ = _ := by push_cast; ring

/-- Restricting to an arbitrary prefix in each row, with no support assumption
except that the input coordinate ranges over Fin M. -/
theorem full_bound {M N : ℕ} (T : (Fin M → ℂ) → (Fin N → ℂ))
    (hZero : T 0=0)
    (hAdd : ∀ U V, T (U+V)=T U+T V)
    {K : ℝ} (hK : 0≤K) (hOp : ∀ B, energy (T B)≤K*energy B)
    (c : Fin N → ℕ) (B : Fin M → ℂ) :
    (∑ n : Fin N, ‖T (cutBefore (c n) B) n‖^2) ≤
      ((Nat.clog 2 M:ℝ)+1)^2*K*energy B := by
  apply relative_bound T hZero hAdd hK hOp c _ 0 B
  intro q hq
  refine (not_lt_of_ge ?_ q.isLt).elim
  rcases hq with h | h
  · omega
  · exact (Nat.le_pow_clog (by decide : 1<2) M).trans (by simpa using h)

#print axioms relative_bound
#print axioms full_bound

end

end Chen39PrefixEnergy

