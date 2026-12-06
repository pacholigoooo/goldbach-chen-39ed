import ChenFiniteShiftCounting
import ChenZeroTransfer

namespace ChenTrimmedShiftMoments

open Finset Filter ChenSquareSample ChenFiniteShiftCounting ChenZeroTransfer
open Sol39ChenObstruction (RightChens RightWindowHits FrozenClaim)
open scoped Classical Topology

open private ChenFiniteShiftCounting.card_le_shift_add from ChenFiniteShiftCounting

/-- All genuine right endpoints up to the cap, in the residue used by the frozen task. -/
noncomputable def rightEndpointsUpTo (H : ℕ) : Finset ℕ :=
  (range (H + 1)).filter fun q => q ∈ validRightEndpoints

theorem mem_rightEndpointsUpTo {H q : ℕ} :
    q ∈ rightEndpointsUpTo H ↔ q ≤ H ∧ q ∈ validRightEndpoints := by
  simp only [rightEndpointsUpTo, mem_filter, mem_range, Nat.lt_succ_iff]

/-- Removing a single upper strip makes every shift up to `H` admissible at the upper edge. -/
def trimmedLeft (X H : ℕ) (P : Finset ℕ) : Finset ℕ := P.filter fun p => p + H ≤ 2 * X

def trimmedTargets (X H : ℕ) (P : Finset ℕ) (q : ℕ) : Finset ℕ :=
  shiftTargets X (trimmedLeft X H P) q

theorem card_trimmed_targets {X H q : ℕ} {P : Finset ℕ} (hq : q ≤ H) :
    (trimmedTargets X H P q).card = (trimmedLeft X H P).card := by
  have h : (trimmedLeft X H P).filter (fun p => p + q ≤ 2 * X) = trimmedLeft X H P := by
    apply filter_eq_self.mpr
    intro p hp
    have := (mem_filter.mp hp).2
    omega
  rw [trimmedTargets, shiftTargets, h, card_image_of_injective _ (fun _ _ hp => Nat.add_right_cancel hp)]

theorem card_left_le_trimmed_add {X H : ℕ} {P : Finset ℕ} (hP : P ⊆ RightChens X) :
    P.card ≤ (trimmedLeft X H P).card + H := by
  have h := ChenFiniteShiftCounting.card_le_shift_add (q := H) hP
  rw [shiftTargets, card_image_of_injective _ (fun _ _ hp => Nat.add_right_cancel hp)] at h
  exact h

theorem trimmed_union_subset_frozen_hits {X H : ℕ} {P : Finset ℕ} (hP : P ⊆ RightChens X) :
    (rightEndpointsUpTo H).biUnion (trimmedTargets X H P) ⊆ RightWindowHits X := by
  exact union_shift_targets_subset_hits ((filter_subset _ _).trans hP)
    (fun _ hq => (mem_rightEndpointsUpTo.mp hq).2)

noncomputable def offDiagonal (F : Finset ℕ) (S : ℕ → Finset ℕ) : ℝ :=
  ∑ q ∈ F, ∑ r ∈ F.erase q, ((S q ∩ S r).card : ℝ)

noncomputable def totalPairs (X H : ℕ) (P : Finset ℕ) : ℝ :=
  ((rightEndpointsUpTo H).card : ℝ) * ((trimmedLeft X H P).card : ℝ)

noncomputable def totalCollisions (X H : ℕ) (P : Finset ℕ) : ℝ :=
  totalPairs X H P + offDiagonal (rightEndpointsUpTo H) (trimmedTargets X H P)

noncomputable def multiplicity (F : Finset ℕ) (S : ℕ → Finset ℕ) (n : ℕ) : ℝ :=
  ∑ q ∈ F, if n ∈ S q then 1 else 0

private theorem sum_indicator_eq_card {A B : Finset ℕ} (hB : B ⊆ A) :
    (∑ n ∈ A, if n ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) := by
  have hEq : A.filter (fun n => n ∈ B) = B := by
    ext n
    simp only [mem_filter]
    exact ⟨And.right, fun hn => ⟨hB hn, hn⟩⟩
  rw [← sum_filter, hEq]
  simp

private theorem first_moment {A F : Finset ℕ} {S : ℕ → Finset ℕ} (hS : ∀ q ∈ F, S q ⊆ A) :
    (∑ n ∈ A, multiplicity F S n) = ∑ q ∈ F, ((S q).card : ℝ) := by
  unfold multiplicity
  rw [sum_comm]
  exact sum_congr rfl (fun q hq => sum_indicator_eq_card (hS q hq))

private theorem second_moment {A F : Finset ℕ} {S : ℕ → Finset ℕ} (hS : ∀ q ∈ F, S q ⊆ A) :
    (∑ n ∈ A, multiplicity F S n ^ 2) = (∑ q ∈ F, ((S q).card : ℝ)) + offDiagonal F S := by
  calc
    _ = ∑ n ∈ A, ∑ q ∈ F, ∑ r ∈ F, if n ∈ S q ∩ S r then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n _
      rw [multiplicity, sq, sum_mul_sum]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      by_cases hq : n ∈ S q <;> by_cases hr : n ∈ S r <;> simp [mem_inter, hq, hr]
    _ = ∑ q ∈ F, ∑ r ∈ F, ∑ n ∈ A, if n ∈ S q ∩ S r then (1 : ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ = ∑ q ∈ F, ∑ r ∈ F, ((S q ∩ S r).card : ℝ) := by
      exact sum_congr rfl (fun q hq => sum_congr rfl (fun r _ =>
        sum_indicator_eq_card (fun _ hn => hS q hq (mem_inter.mp hn).1)))
    _ = ∑ q ∈ F, (((S q).card : ℝ) + ∑ r ∈ F.erase q, ((S q ∩ S r).card : ℝ)) := by
      apply sum_congr rfl
      intro q hq
      simpa only [inter_self, add_comm] using
        (sum_erase_add F (fun r => ((S q ∩ S r).card : ℝ)) hq).symm
    _ = _ := sum_add_distrib

private theorem sum_trimmed_target_cards (X H : ℕ) (P : Finset ℕ) :
    (∑ q ∈ rightEndpointsUpTo H, ((trimmedTargets X H P q).card : ℝ)) = totalPairs X H P := by
  unfold totalPairs
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun q hq => by rw [card_trimmed_targets (mem_rightEndpointsUpTo.mp hq).1]

theorem collisions_nonneg (X H : ℕ) (P : Finset ℕ) : 0 ≤ totalCollisions X H P := by
  unfold totalCollisions totalPairs offDiagonal
  positivity

theorem square_mass_le_trimmed_union_mul_collisions (X H : ℕ) (P : Finset ℕ) :
    totalPairs X H P ^ 2 ≤
      (((rightEndpointsUpTo H).biUnion (trimmedTargets X H P)).card : ℝ) * totalCollisions X H P := by
  let F := rightEndpointsUpTo H
  let S := trimmedTargets X H P
  have hS : ∀ q ∈ F, S q ⊆ F.biUnion S := fun q hq _ hn => mem_biUnion.mpr ⟨q, hq, hn⟩
  have h := sq_sum_le_card_mul_sum_sq (s := F.biUnion S) (f := multiplicity F S)
  rw [first_moment hS, second_moment hS] at h
  change (∑ q ∈ rightEndpointsUpTo H, ((trimmedTargets X H P q).card : ℝ)) ^ 2 ≤
    (((rightEndpointsUpTo H).biUnion (trimmedTargets X H P)).card : ℝ) *
    ((∑ q ∈ rightEndpointsUpTo H, ((trimmedTargets X H P q).card : ℝ)) + offDiagonal F S) at h
  rw [sum_trimmed_target_cards] at h
  exact h

theorem square_mass_le_frozen_hits_mul_collisions {X H : ℕ} {P : Finset ℕ} (hP : P ⊆ RightChens X) :
    totalPairs X H P ^ 2 ≤ ((RightWindowHits X).card : ℝ) * totalCollisions X H P := by
  exact (square_mass_le_trimmed_union_mul_collisions X H P).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (trimmed_union_subset_frozen_hits hP)))
      (collisions_nonneg X H P))

/-- Any upper estimate on the off-diagonal sum gives an explicit lower bound
on the number of targets represented by the trimmed common support. -/
theorem trimmed_union_lower_of_overlap {X H : ℕ} {P : Finset ℕ} {B : ℝ}
    (hB : offDiagonal (rightEndpointsUpTo H) (trimmedTargets X H P) ≤ B) :
    totalPairs X H P ^ 2 / (totalPairs X H P + B) ≤
      (((rightEndpointsUpTo H).biUnion (trimmedTargets X H P)).card : ℝ) := by
  have hUpper : totalCollisions X H P ≤ totalPairs X H P + B := add_le_add le_rfl hB
  have hNonneg := (collisions_nonneg X H P).trans hUpper
  rcases hNonneg.eq_or_lt with hZero | hPos
  · rw [← hZero, div_zero]
    exact Nat.cast_nonneg _
  · apply (div_le_iff₀ hPos).mpr
    exact (square_mass_le_trimmed_union_mul_collisions X H P).trans
      (mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg _))

private theorem hits_subset_window (X : ℕ) : RightWindowHits X ⊆ window X := by
  intro n hn
  obtain ⟨hW, hSix, _⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hW, hSix⟩

private theorem card_hits_add_failures (X : ℕ) :
    (RightWindowHits X).card + (failures X).card = (window X).card := by
  have hTrue : (window X).filter Shared = RightWindowHits X := by
    ext n
    simp only [window, RightWindowHits, mem_filter]
    exact and_assoc
  have hFalse : (window X).filter (fun n => ¬Shared n) = failures X := by
    ext n
    simp only [window, failures, mem_filter]
    exact and_assoc
  rw [← hTrue, ← hFalse]
  exact card_filter_add_card_filter_not (s := window X) Shared

/-- A relative collision bound implies an upper bound on the exact frozen
failures. The normalization uses the number of eligible targets in the window. -/
theorem failures_le_relative_collision_excess {X H : ℕ} {P : Finset ℕ} {ε : ℝ}
    (hP : P ⊆ RightChens X) (hε : 0 ≤ ε) (hPositive : 0 < totalPairs X H P)
    (hEnergy : ((window X).card : ℝ) * totalCollisions X H P ≤ (1 + ε) * totalPairs X H P ^ 2) :
    ((failures X).card : ℝ) ≤ ε * ((window X).card : ℝ) := by
  have hHit := square_mass_le_frozen_hits_mul_collisions (H := H) hP
  have hCompare : ((window X).card : ℝ) * totalPairs X H P ^ 2 ≤
      (((RightWindowHits X).card : ℝ) * (1 + ε)) * totalPairs X H P ^ 2 := by
    calc
      _ ≤ ((window X).card : ℝ) * (((RightWindowHits X).card : ℝ) * totalCollisions X H P) :=
        mul_le_mul_of_nonneg_left hHit (Nat.cast_nonneg _)
      _ = ((RightWindowHits X).card : ℝ) * (((window X).card : ℝ) * totalCollisions X H P) := by ring
      _ ≤ ((RightWindowHits X).card : ℝ) * ((1 + ε) * totalPairs X H P ^ 2) :=
        mul_le_mul_of_nonneg_left hEnergy (Nat.cast_nonneg _)
      _ = _ := by ring
  have hSmall := le_of_mul_le_mul_right hCompare (sq_pos_of_pos hPositive)
  have hSum : ((RightWindowHits X).card : ℝ) + ((failures X).card : ℝ) = ((window X).card : ℝ) := by
    exact_mod_cast card_hits_add_failures X
  calc
    _ ≤ ε * ((RightWindowHits X).card : ℝ) := by linarith only [hSmall, hSum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hits_subset_window X))) hε

private theorem window_card_le (X : ℕ) : (window X).card ≤ X := by
  have h := card_le_card (filter_subset (fun n : ℕ => n % 6 = 4) (Icc (X + X / 2 + 1) (2 * X)))
  rw [Nat.card_Icc] at h
  exact h.trans (by omega)

/-- Power-small relative excess, for any cap chosen at each scale, gives the
original power-saving failure bound. -/
theorem frozen_of_relative_collision_power {δ C : ℝ} (hδ : 0 < δ) (hδOne : δ < 1) (hC : 0 < C)
    (P : ℕ → Finset ℕ) (h : ∀ᶠ X : ℕ in atTop, ∃ H : ℕ,
      P X ⊆ RightChens X ∧ 0 < totalPairs X H (P X) ∧
      ((window X).card : ℝ) * totalCollisions X H (P X) ≤
        (1 + C * (X : ℝ) ^ (-δ)) * totalPairs X H (P X) ^ 2) : FrozenClaim := by
  refine ⟨δ, C, hδ, hδOne, hC, eventually_atTop.mp ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with X hX hOne
  obtain ⟨H, hP, hPositive, hEnergy⟩ := hX
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε : 0 ≤ C * (X : ℝ) ^ (-δ) := by positivity
  have hCount := failures_le_relative_collision_excess hP hε hPositive hEnergy
  change ((failures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)
  calc
    _ ≤ (C * (X : ℝ) ^ (-δ)) * ((window X).card : ℝ) := hCount
    _ ≤ (C * (X : ℝ) ^ (-δ)) * (X : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (window_card_le X)) hε
    _ = C * ((X : ℝ) ^ (-δ) * (X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one, mul_assoc]
    _ = _ := by rw [← Real.rpow_add hXPos]; congr 1; ring

end ChenTrimmedShiftMoments
