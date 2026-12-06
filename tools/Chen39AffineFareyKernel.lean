import Chen39AffineFareyLowRows
import Chen39PhysicalRowStability

namespace Chen39AffineFareyKernel

open Finset ArithmeticFunction Chen39AffineFareyRoots Chen39RowHarmonic
open private Chen39PhysicalRowStability.tag_bound from Chen39PhysicalRowStability
open scoped Classical
noncomputable section

def kernel (D Y : ℕ) (w : ℕ→ℝ) (h : ℕ) : ℝ :=
  ∑ d∈Icc 1 D, ((w d/d)*((h:ℝ)*((roots (d/h)).card:ℝ)))*
    ∑ k∈d.divisors.filter (fun k => k≤Y ∧ h∣k), (moebius (k/h):ℝ)

def mix (D Y : ℕ) (w A : ℕ→ℝ) : ℝ :=
  ∑ d∈Icc 1 D, (w d/d)*∑ k∈d.divisors.filter (fun k => k≤Y),
    ∑ h∈k.divisors, (moebius (k/h):ℝ)*(((h:ℝ)*((roots (d/h)).card:ℝ))*A h)

theorem as_kernel (D Y : ℕ) (w A : ℕ→ℝ) :
    mix D Y w A = ∑ h∈Icc 1 Y,kernel D Y w h*A h := by
  let f (d k h : ℕ) := (w d/d)*((h:ℝ)*((roots (d/h)).card:ℝ))*(moebius (k/h):ℝ)*A h
  let K (d : ℕ) := d.divisors.filter (fun k => k≤Y)
  have divs {d k : ℕ} (hd : d∈Icc 1 D) (hk : k∈K d) :
      k.divisors=(Icc 1 Y).filter (fun h => h∣k) := by
    obtain ⟨hk₁,hkY⟩ := mem_filter.mp hk
    have hkp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk₁).1 (mem_Icc.mp hd).1
    ext h
    rw [mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left hkp.ne']
    exact (and_iff_right_of_imp (fun he => ⟨Nat.pos_of_dvd_of_pos he hkp,
      (Nat.le_of_dvd hkp he).trans hkY⟩)).symm
  calc _ = ∑ d∈Icc 1 D,∑ h∈Icc 1 Y,∑ k∈K d, if h∣k then f d k h else 0 := by
          unfold mix
          apply sum_congr rfl
          intro d hd
          rw [sum_comm (s:=Icc 1 Y),mul_sum]
          apply sum_congr rfl
          intro k hk
          rw [divs hd hk,mul_sum,sum_filter]
          apply sum_congr rfl
          intro h _
          split
          · unfold f
            ring
          · rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      unfold kernel
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      have H : (K d).filter (fun k => h∣k)=d.divisors.filter (fun k => k≤Y ∧ h∣k) := by
        ext k
        simp [K,and_assoc]
      rw [H,mul_sum,sum_mul]

theorem perturbation (D Y : ℕ) (w A B : ℕ→ℝ) :
    |mix D Y w A-mix D Y w B| ≤ ∑ h∈Icc 1 Y, |kernel D Y w h| * |A h-B h| := by
  rw [as_kernel,as_kernel,←sum_sub_distrib]
  simp_rw [←mul_sub,←abs_mul]
  exact abs_sum_le_sum_abs .. 

private def tags (d Y h : ℕ) := d.divisors.filter (fun k => k≤Y ∧ h∣k)

/-- One uniform polylogarithmic constant controls each real local statistic.
No maximum over individual congruence classes or divisor loss in h is needed. -/
theorem kernel_bound (D Y : ℕ) {h : ℕ} (hh : 0<h) (w : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    |kernel D Y w h| ≤ (harmonic (D/h):ℝ)^4 := by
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
    have ht := Chen39PhysicalRowStability.tag_bound hp hh he Y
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
  have hsub : S.image (fun d : ℕ => d/h) ⊆ (Icc 1 (D/h)).filter Squarefree := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,he,_⟩ := mem_filter.mp hd
    obtain ⟨hp,hD⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp he) hh,
      Nat.div_le_div_right hD⟩,sf hd⟩
  rw [cut]
  calc _ ≤ ∑ d∈S,|A d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ d∈S,f (d/h) := sum_le_sum point
    _ ≤ ∑ m∈(Icc 1 (D/h)).filter Squarefree,f m := by
      rw [←sum_image hinj]
      exact sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by dsimp [f]; positivity)
    _ ≤ _ := fourth_harmonic (D/h)

/-- Left normalization at the small wheel makes these particular rows
irrelevant to the exact comparison. -/
theorem kernel_zero_of_not_coprime (D Y h : ℕ) (w : ℕ → ℝ)
    (hC : ∀ d∈Icc 1 D, w d≠0 → d.Coprime 30) (hh : ¬h.Coprime 30) :
    kernel D Y w h=0 := by
  unfold kernel
  apply sum_eq_zero
  intro d hd
  by_cases hx : h∣d
  · have hz : w d=0 := by
      by_contra h0
      exact hh ((hC d hd h0).coprime_dvd_left hx)
    simp [hz]
  · have he : d.divisors.filter (fun k => k≤Y ∧ h∣k)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact hx ((mem_filter.mp hk).2.2.trans (Nat.mem_divisors.mp (mem_filter.mp hk).1).1)
    simp [he]

theorem reduced_row_error (D Y : ℕ) (w A B : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d)
    (hC : ∀ d∈Icc 1 D, w d≠0 → d.Coprime 30) :
    |mix D Y w A - mix D Y w B| ≤
      ∑ h∈(Icc 1 Y).filter (fun h => h.Coprime 30),
        (harmonic (D/h):ℝ)^4 * |A h-B h| := by
  apply (perturbation D Y w A B).trans
  have he : (∑ h∈Icc 1 Y, |kernel D Y w h| * |A h-B h|) =
      ∑ h∈(Icc 1 Y).filter (fun h => h.Coprime 30), |kernel D Y w h| * |A h-B h| := by
    symm
    apply sum_subset (filter_subset ..)
    intro h hh hOut
    have hNon : ¬h.Coprime 30 := fun hh' => hOut (mem_filter.mpr ⟨hh,hh'⟩)
    rw [kernel_zero_of_not_coprime D Y h w hC hNon,abs_zero,zero_mul]
  rw [he]
  exact sum_le_sum (fun h hh => mul_le_mul_of_nonneg_right
    (kernel_bound D Y (mem_Icc.mp (mem_filter.mp hh).1).1 w hw hsf) (abs_nonneg _))

#print axioms as_kernel
#print axioms kernel_bound
#print axioms reduced_row_error

end
end Chen39AffineFareyKernel

