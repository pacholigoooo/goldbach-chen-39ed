import Chen39PhysicalRowKernel
import Chen39RowHarmonic

namespace Chen39PhysicalRowStability

open Finset ArithmeticFunction Chen39FareyRows Chen39PhysicalRowKernel Chen39RowHarmonic
open scoped Classical
noncomputable section

private def tags (d Y h : ℕ) := d.divisors.filter (fun k => k≤Y ∧ h∣k)

private theorem tag_bound {d h : ℕ} (hd : 0<d) (hh : 0<h) (he : h∣d) (Y : ℕ) :
    |∑ k∈tags d Y h,(moebius (k/h):ℝ)| ≤ ((d/h).divisors.card:ℝ) := by
  have hpos := Nat.div_pos (Nat.le_of_dvd hd he) hh
  have hcard : (tags d Y h).card ≤ (d/h).divisors.card := by
    apply card_le_card_of_injOn (fun k : ℕ => k/h)
    · intro k hk
      obtain ⟨hk₁,_,hk₂⟩ := mem_filter.mp hk
      obtain ⟨b,hb⟩ := (Nat.mem_divisors.mp hk₁).1
      obtain ⟨a,ha⟩ := hk₂
      apply Nat.mem_divisors.mpr ⟨?_,hpos.ne'⟩
      change k/h∣d/h
      rw [hb,ha,Nat.mul_assoc,Nat.mul_div_cancel_left _ hh,Nat.mul_div_cancel_left _ hh]
      exact dvd_mul_right a b
    · intro k hk l hl hei
      exact (Nat.mul_div_cancel' (mem_filter.mp hk).2.2).symm.trans
        ((congrArg (fun t : ℕ => h*t) hei).trans (Nat.mul_div_cancel' (mem_filter.mp hl).2.2))
  have hm (k : ℕ) : |(moebius k:ℝ)|≤1 := by
    have hl : |moebius k|≤1 := by rw [abs_moebius]; split <;> norm_num
    exact_mod_cast hl
  calc _ ≤ ∑ k∈tags d Y h, |(moebius (k/h):ℝ)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _k∈tags d Y h,(1:ℝ) := sum_le_sum (fun k _ => hm (k/h))
    _ = ((tags d Y h).card:ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr hcard

/-- One uniform polylogarithmic constant controls each real local statistic.
No maximum over individual congruence classes or divisor loss in h is needed. -/
theorem kernel_bound (D Y : ℕ) {h : ℕ} (hh : 0<h) (w : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    |kernel D Y w h| ≤ (harmonic D:ℝ)^4 := by
  let S := (Icc 1 D).filter (fun d => h∣d ∧ w d≠0)
  let A (d : ℕ) := ((w d/d)*((h:ℝ)*((roots (d/h)).card:ℝ)))*
    ∑ k∈tags d Y h,(moebius (k/h):ℝ)
  have cut : kernel D Y w h=∑ d∈S,A d := by
    unfold kernel
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases H : h∣d ∧ w d≠0
    · rw [ite_eq_left H]
      rfl
    · rw [ite_eq_right H]
      by_cases he : h∣d
      · have hw₀ : w d=0 := not_ne_iff.mp (fun hn => H ⟨he,hn⟩)
        simp [hw₀]
      · have hemp : (tags d Y h)=∅ := eq_empty_iff_forall_notMem.mpr (fun k hk =>
          he ((mem_filter.mp hk).2.2.trans (Nat.mem_divisors.mp (mem_filter.mp hk).1).1))
        change _*(∑ k∈tags d Y h,(moebius (k/h):ℝ))=0
        rw [hemp,sum_empty,mul_zero]
  let f (m : ℕ) := (m.divisors.card:ℝ)^2/(m:ℝ)
  have sf {d : ℕ} (hd : d∈S) : Squarefree (d/h) := by
    obtain ⟨hi,he,hn⟩ := mem_filter.mp hd
    exact (hsf d hi hn).squarefree_of_dvd ⟨h,(Nat.mul_div_cancel' he).symm.trans (Nat.mul_comm ..)⟩
  have point (d : ℕ) (hd : d∈S) : |A d| ≤ f (d/h) := by
    obtain ⟨hi,he,_⟩ := mem_filter.mp hd
    have hp := (mem_Icc.mp hi).1
    have ht := tag_bound hp hh he Y
    have hc : ((roots (d/h)).card:ℝ)≤(d/h).divisors.card := Nat.cast_le.mpr (card_roots_le (sf hd))
    calc _ = (|w d| /(d:ℝ))*((h:ℝ)*((roots (d/h)).card:ℝ))*
            |∑ k∈tags d Y h,(moebius (k/h):ℝ)| := by simp [A,abs_mul,abs_div]
      _ ≤ (1/(d:ℝ))*((h:ℝ)*((d/h).divisors.card:ℝ))*((d/h).divisors.card:ℝ) := by
          apply mul_le_mul _ ht (abs_nonneg _) (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right (hw d hi) (Nat.cast_nonneg d))
            (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg h)) (by positivity) (by positivity)
      _ = _ := by
        have HE : (h:ℝ)*((d/h:ℕ):ℝ)=(d:ℝ) := by exact_mod_cast Nat.mul_div_cancel' he
        have Hh : (0:ℝ)<h := Nat.cast_pos.mpr hh
        dsimp only [f]
        conv_lhs => rw [←HE]
        field_simp
  have hinj : Set.InjOn (fun d : ℕ => d/h) (↑S : Set ℕ) := by
    intro d hd e he H
    exact (Nat.mul_div_cancel' (mem_filter.mp hd).2.1).symm.trans
      ((congrArg (fun t : ℕ => h*t) H).trans (Nat.mul_div_cancel' (mem_filter.mp he).2.1))
  have hsub : S.image (fun d : ℕ => d/h) ⊆ (Icc 1 D).filter Squarefree := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,he,_⟩ := mem_filter.mp hd
    obtain ⟨hp,hD⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp he) hh,
      (Nat.div_le_self ..).trans hD⟩,sf hd⟩
  rw [cut]
  calc _ ≤ ∑ d∈S,|A d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ d∈S,f (d/h) := sum_le_sum point
    _ ≤ ∑ m∈(Icc 1 D).filter Squarefree,f m := by
      rw [←sum_image hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by dsimp [f]; positivity)
    _ ≤ _ := fourth_harmonic D

theorem row_error (D Y : ℕ) (w A B : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    |mix D Y w A-mix D Y w B| ≤ (harmonic D:ℝ)^4*∑ h∈Icc 1 Y,|A h-B h| := by
  apply (perturbation D Y w A B).trans
  rw [mul_sum]
  exact sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
    (kernel_bound D Y (mem_Icc.mp hh).1 w hw hsf) (abs_nonneg _))

#print axioms kernel_bound
#print axioms row_error

end
end Chen39PhysicalRowStability
