import Mathlib

open Finset
open scoped BigOperators

namespace Chen39FiniteShapeCounts

private lemma squares_as_pairs (u : ℕ) : u^2 = u*(u-1)+u := by
  cases u with
  | zero => rfl
  | succ u => simp only [Nat.add_sub_cancel]; ring

/-- The diagonal is the only loss in counting ordered distinct pairs inside bins. -/
theorem bin_pairs {ι : Type*} (cells : Finset ι) (occ : ι → ℕ) :
    (∑ i ∈ cells, occ i)^2 ≤
      cells.card * ((∑ i ∈ cells, occ i*(occ i-1)) + ∑ i ∈ cells, occ i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := cells) (f := occ)
  simpa only [Nat.cast_id, squares_as_pairs, sum_add_distrib] using h

/-- A first and second moment lower-bound the number of shapes with a
    specified minimum count. -/
theorem popular_shapes {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (t : ℝ) (ht : 0 ≤ t) :
    (max 0 ((∑ i ∈ s, v i) - s.card*t))^2 ≤
      ((s.filter (fun i => t ≤ v i)).card : ℝ) * ∑ i ∈ s, (v i)^2 := by
  classical
  let G := s.filter (fun i => t ≤ v i)
  let B := s.filter (fun i => ¬ t ≤ v i)
  have hg : G ⊆ s := filter_subset ..
  have hb : B ⊆ s := filter_subset ..
  have hsum : (∑ i ∈ G, v i) + ∑ i ∈ B, v i = ∑ i ∈ s, v i :=
    sum_filter_add_sum_filter_not s (fun i => t ≤ v i) v
  have hb' : ∑ i ∈ B, v i ≤ ∑ _i ∈ B, t := by
    apply sum_le_sum
    intro i hi
    exact le_of_lt (lt_of_not_ge ((mem_filter.mp hi).2))
  simp only [sum_const, nsmul_eq_mul] at hb'
  have hct : (B.card : ℝ) * t ≤ s.card * t :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) ht
  have ham : max 0 ((∑ i ∈ s, v i) - s.card*t) ≤ ∑ i ∈ G, v i :=
    max_le (sum_nonneg (fun i hi => hv i (hg hi))) (by linarith)
  have hsquare : ∑ i ∈ G, (v i)^2 ≤ ∑ i ∈ s, (v i)^2 :=
    sum_le_sum_of_subset_of_nonneg hg (fun i _ _ => sq_nonneg (v i))
  calc
    _ ≤ (∑ i ∈ G, v i)^2 := by gcongr
    _ ≤ (G.card : ℝ) * ∑ i ∈ G, (v i)^2 := sq_sum_le_card_mul_sum_sq ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _)

private theorem finite_horizon {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (H : ℝ) (k : ℕ) :
    (((univ : Finset ι).filter (fun i => 0 < birkhoffMax e (fun j => g j-H) k i)).card : ℝ)
      * H ≤ ∑ i, g i := by
  classical
  let b := birkhoffMax e (fun j => g j-H) k
  let B := (univ : Finset ι).filter (fun i => 0 < b i)
  have hB : B ⊆ (univ : Finset ι) := subset_univ _
  have htotal : ∑ i ∈ B, b i = ∑ i, b i := by
    apply sum_subset hB
    intro i _ hi
    have hz : ¬ 0 < b i := by simpa [B] using hi
    exact le_antisymm (le_of_not_gt hz) birkhoffMax_nonneg
  have hperm : ∑ i ∈ B, b (e i) ≤ ∑ i, b i :=
    (sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => birkhoffMax_nonneg)).trans_eq
      (Equiv.sum_comp e b)
  have hrec : ∑ i ∈ B, b i ≤ ∑ i ∈ B, (g i-H+b (e i)) := by
    apply sum_le_sum
    intro i hi
    exact birkhoffMax_le_self_add_comp (mem_filter.mp hi).2
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hrec
  have hweight : ∑ i ∈ B, g i ≤ ∑ i, g i :=
    sum_le_sum_of_subset_of_nonneg hB (fun i _ _ => hg i)
  change (B.card : ℝ)*H ≤ _
  linarith

/-- All positive horizon lengths at once, for any finite permutation and
    nonnegative gap sequence. A finite bad set admits a common witness horizon. -/
theorem every_horizon {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (H : ℝ) (hH : 0 ≤ H) :
    (Set.ncard {i | ∃ k : ℕ, (k : ℝ)*H < birkhoffSum e g k i} : ℝ) * H
      ≤ ∑ i, g i := by
  classical
  let F := (univ : Finset ι).filter (fun i => ∃ k : ℕ, (k : ℝ)*H < birkhoffSum e g k i)
  have hall : ∀ i, ∃ k : ℕ, i ∈ F → (k : ℝ)*H < birkhoffSum e g k i := by
    intro i
    by_cases hi : i ∈ F
    · obtain ⟨k, hk⟩ := (mem_filter.mp hi).2
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose k hk using hall
  let K := (univ : Finset ι).sup k
  let B := (univ : Finset ι).filter (fun i => 0 < birkhoffMax e (fun j => g j-H) K i)
  have hsub : F ⊆ B := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have hpos : 0 < birkhoffSum e (fun j => g j-H) (k i) i := by
      change 0 < birkhoffSum e (g - fun _ => H) (k i) i
      simpa [birkhoffSum_sub, birkhoffSum_const, sub_pos] using hk i hi
    have hcut : k i ≤ K := le_sup (f := k) (mem_univ i)
    exact lt_of_lt_of_le hpos (le_partialSups_of_le (birkhoffSum e (fun j => g j-H)) hcut i)
  have hset : {i | ∃ k : ℕ, (k : ℝ)*H < birkhoffSum e g k i} = (F : Set ι) := by
    ext i
    simp [F]
  rw [hset, Set.ncard_coe_finset]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hH).trans
    (finite_horizon e g hg H K)

end Chen39FiniteShapeCounts

#print axioms Chen39FiniteShapeCounts.bin_pairs
#print axioms Chen39FiniteShapeCounts.popular_shapes
#print axioms Chen39FiniteShapeCounts.every_horizon
