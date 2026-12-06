import Mathlib

open Finset

namespace Chen39LowWheelThreshold

/-- Restrict Cauchy's inequality to the part outside the true right set. -/
theorem complement_square {α : Type*} [DecidableEq α] {B F : Finset α} (hF : F ⊆ B)
    (w : α → ℝ) :
    ((∑ q ∈ B, w q) - ∑ q ∈ F, w q)^2 ≤ ((B \ F).card : ℝ) * ∑ q ∈ B, (w q)^2 := by
  rw [← sum_sdiff_eq_sub hF]
  have hrest : ∑ q ∈ B \ F, (w q)^2 ≤ ∑ q ∈ B, (w q)^2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q _ _ => sq_nonneg (w q))
  exact (sq_sum_le_card_mul_sum_sq (s := B \ F) (f := w)).trans
    (mul_le_mul_of_nonneg_left hrest (Nat.cast_nonneg _))

/-- One diagonal correction and a common off-diagonal bound control a whole set of targets. -/
theorem summed_pairs {α ι : Type*} [DecidableEq ι] (E : Finset ι) (B : Finset α)
    (H : ι → α → ℝ) {K D : ℝ}
    (h : ∀ i ∈ E, ∀ j ∈ E, (∑ q ∈ B, H i q * H j q) ≤ K + if i = j then D else 0) :
    (∑ q ∈ B, (∑ i ∈ E, H i q)^2) ≤ (E.card : ℝ)^2 * K + E.card * D := by
  classical
  calc
    _ = ∑ q ∈ B, ∑ i ∈ E, ∑ j ∈ E, H i q * H j q := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      exact sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i ∈ E, ∑ j ∈ E, ∑ q ∈ B, H i q * H j q := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ i ∈ E, ∑ j ∈ E, (K + if i = j then D else 0) :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => h i hi j hj))
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hs : ∀ i ∈ E, (∑ j ∈ E, if i = j then D else 0) = D := by
        intro i hi
        simp [hi]
      rw [sum_congr rfl hs, sum_const, nsmul_eq_mul]
      ring

/-- The resulting explicit bound for a nonempty set of targets with too few genuine hits. -/
theorem bad_target_bound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (E : Finset ι) (B F : Finset α) (H : ι → α → ℝ)
    (hE : E.Nonempty) (hB : B.Nonempty) (hFB : F ⊆ B) {a b γ K D : ℝ}
    (hab : b ≤ a) (hγ : 0 ≤ γ) (hgap : 0 < (a-b)^2 - γ*K)
    (hmiss : ((B \ F).card : ℝ) ≤ γ * B.card)
    (href : ∀ i ∈ E, a * B.card ≤ ∑ q ∈ B, H i q)
    (hbad : ∀ i ∈ E, (∑ q ∈ F, H i q) ≤ b * B.card)
    (hpair : ∀ i ∈ E, ∀ j ∈ E, (∑ q ∈ B, H i q * H j q) ≤
      K * B.card + if i = j then D * B.card else 0) :
    (E.card : ℝ) ≤ γ * D / ((a-b)^2 - γ*K) := by
  let N : ℝ := B.card
  let m : ℝ := E.card
  let w (q : α) := ∑ i ∈ E, H i q
  have hN : 0 < N := by
    change 0 < (B.card : ℝ)
    exact_mod_cast hB.card_pos
  have hm : 0 < m := by
    change 0 < (E.card : ℝ)
    exact_mod_cast hE.card_pos
  have hl : m * (a*N) ≤ ∑ q ∈ B, w q := by
    simpa only [w, sum_comm (s := B) (t := E), sum_const, nsmul_eq_mul, m, N]
      using sum_le_sum href
  have hr : (∑ q ∈ F, w q) ≤ m * (b*N) := by
    simpa only [w, sum_comm (s := F) (t := E), sum_const, nsmul_eq_mul, m, N]
      using sum_le_sum hbad
  have hdiff : N*m*(a-b) ≤ (∑ q ∈ B, w q) - ∑ q ∈ F, w q := by linarith only [hl, hr]
  have hnon : 0 ≤ N*m*(a-b) := mul_nonneg (mul_nonneg hN.le hm.le) (sub_nonneg.mpr hab)
  have hen : (∑ q ∈ B, (w q)^2) ≤ N*(m^2*K + m*D) := by
    convert summed_pairs E B H hpair using 1
    dsimp [w, m, N]
    ring
  have hsq : (N*m*(a-b))^2 ≤ (γ*N) * (N*(m^2*K + m*D)) := calc
    _ ≤ ((∑ q ∈ B, w q) - ∑ q ∈ F, w q)^2 := by gcongr
    _ ≤ _ := complement_square hFB w
    _ ≤ _ := mul_le_mul hmiss hen (sum_nonneg (fun q _ => sq_nonneg (w q)))
        (mul_nonneg hγ hN.le)
  have hcancel : N^2 * (m^2*(a-b)^2) ≤ N^2 * (γ*(m^2*K + m*D)) := by
    convert hsq using 1 <;> ring
  have hscaled := (mul_le_mul_iff_right₀ (sq_pos_of_pos hN)).mp hcancel
  apply (le_div_iff₀ hgap).mpr
  apply (mul_le_mul_iff_right₀ hm).mp
  change m * (m * ((a-b)^2 - γ*K)) ≤ m * (γ*D)
  linarith only [hscaled]

#print axioms complement_square
#print axioms summed_pairs
#print axioms bad_target_bound

end Chen39LowWheelThreshold
