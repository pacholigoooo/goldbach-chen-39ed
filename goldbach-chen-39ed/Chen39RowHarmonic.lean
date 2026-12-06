import Chen39FareySharpBound
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Chen39RowHarmonic

open Finset ArithmeticFunction Chen39FareySharpBound
open scoped Classical
noncomputable section

theorem quotient_sum {D h : ℕ} (hD : 0<h) (T : Finset ℕ)
    (hd : ∀ m∈T, m∈Icc 1 D ∧ h∣m) (G : ℕ→ℝ) (hg : ∀ m, 0≤G m) :
    ∑ m∈T,G (m/h) ≤ ∑ e∈Icc 1 D,G e := by
  have hinj : Set.InjOn (fun m : ℕ => m/h) (↑T : Set ℕ) := by
    intro m hm n hn he
    exact (Nat.mul_div_cancel' (hd m hm).2).symm.trans ((congrArg (fun t : ℕ => h*t) he).trans
      (Nat.mul_div_cancel' (hd n hn).2))
  have hsub : T.image (fun m : ℕ => m/h) ⊆ Icc 1 D := by
    intro e he
    obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    obtain ⟨hi,hdiv⟩ := hd m hm
    obtain ⟨hp,hM⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hdiv) hD,(Nat.div_le_self ..).trans hM⟩
  rw [←sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hg e)

theorem convolution (D : ℕ) (F G : ℕ→ℝ) (hf : ∀ m,0≤F m) (hg : ∀ m,0≤G m) :
    (∑ m∈Icc 1 D,∑ d∈m.divisors,F d*G (m/d)) ≤
      (∑ d∈Icc 1 D,F d)*(∑ e∈Icc 1 D,G e) := by
  let S := Icc 1 D
  have he (m : ℕ) (hm : m∈S) : m.divisors=S.filter (fun d => d∣m) := by
    ext d
    obtain ⟨hp,hM⟩ := mem_Icc.mp hm
    rw [Nat.mem_divisors,and_iff_left (by omega : m≠0),mem_filter,mem_Icc]
    exact (and_iff_right_of_imp (fun h => ⟨Nat.pos_of_dvd_of_pos h hp,
      (Nat.le_of_dvd hp h).trans hM⟩)).symm
  calc _ = ∑ m∈S,∑ d∈S, if d∣m then F d*G (m/d) else 0 := by
          apply sum_congr rfl
          intro m hm
          rw [he m hm,sum_filter]
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro d hd
      rw [←sum_filter,←mul_sum]
      exact mul_le_mul_of_nonneg_left (quotient_sum (mem_Icc.mp hd).1 _
        (fun _ hm => mem_filter.mp hm) _ hg) (hf d)

def divisorWeight (m : ℕ) : ℝ := (m.divisors.card:ℝ)/(m:ℝ)

theorem fourth_harmonic (D : ℕ) :
    (∑ m∈(Icc 1 D).filter Squarefree,(m.divisors.card:ℝ)^2/(m:ℝ)) ≤ (harmonic D:ℝ)^4 := by
  let F := divisorWeight
  have hF (m : ℕ) : 0≤F m := by dsimp [F,divisorWeight]; positivity
  have hid (m : ℕ) (hs : Squarefree m) :
      (m.divisors.card:ℝ)^2/(m:ℝ) = ∑ d∈m.divisors,F d*F (m/d) := by
    have hterm (d : ℕ) (hd : d∈m.divisors) : F d*F (m/d)=F m := by
      obtain ⟨he,_⟩ := Nat.mem_divisors.mp hd
      have hmul := Nat.mul_div_cancel' he
      have hc : d.Coprime (m/d) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hs)
      have hcard := hc.card_divisors_mul
      rw [hmul] at hcard
      unfold F divisorWeight
      rw [div_mul_div_comm,←Nat.cast_mul,←Nat.cast_mul,hmul,hcard]
    rw [sum_congr rfl hterm,sum_const,nsmul_eq_mul]
    dsimp [F,divisorWeight]
    ring
  have hcoef : (∑ m∈Icc 1 D,F m) ≤ (harmonic D:ℝ)^2 := harmonic_divisors D
  have hFsum : 0≤∑ m∈Icc 1 D,F m := sum_nonneg (fun m _ => hF m)
  calc _ = ∑ m∈(Icc 1 D).filter Squarefree,∑ d∈m.divisors,F d*F (m/d) :=
          sum_congr rfl (fun m hm => hid m (mem_filter.mp hm).2)
    _ ≤ ∑ m∈Icc 1 D,∑ d∈m.divisors,F d*F (m/d) := sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun _ _ _ => sum_nonneg (fun d _ => mul_nonneg (hF d) (hF _)))
    _ ≤ _ := (convolution D F F hF hF).trans
      ((mul_le_mul hcoef hcoef hFsum (sq_nonneg _)).trans_eq (by ring))

#print axioms fourth_harmonic

end
end Chen39RowHarmonic
