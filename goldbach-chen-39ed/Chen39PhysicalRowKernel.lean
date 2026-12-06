import Chen39FareyPhysicalRows

namespace Chen39PhysicalRowKernel

open Finset ArithmeticFunction Chen39FareyRows Chen39FareyPhysicalRows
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

theorem physical {X Z D Y n : ℕ} (hX : 120≤X) (hn : n∈ChenPowerRows.window X)
    (w : ℕ→ℝ) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    Chen39FareyTrueTransfer.lowValue X Z D Y w n =
      ∑ h∈Icc 1 Y,kernel D Y w h*(rowCount X Z h n:ℝ) :=
  (physical_row_identity hX hn w hsf).trans (as_kernel D Y w _)

theorem perturbation (D Y : ℕ) (w A B : ℕ→ℝ) :
    |mix D Y w A-mix D Y w B| ≤ ∑ h∈Icc 1 Y, |kernel D Y w h| * |A h-B h| := by
  rw [as_kernel,as_kernel,←sum_sub_distrib]
  simp_rw [←mul_sub,←abs_mul]
  exact abs_sum_le_sum_abs .. 

#print axioms physical
#print axioms perturbation

end
end Chen39PhysicalRowKernel
