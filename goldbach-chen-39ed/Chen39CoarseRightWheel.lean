import Mathlib

namespace Chen39CoarseRightWheel

open Finset

def hits (F : Finset ℕ) (n l : ℕ) : Finset ℕ :=
  F.filter fun q => q % l = n % l ∨ q % l = (n + 2) % l

def remain (F P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  F \ P.biUnion (hits F n)

theorem mem_remain (F P : Finset ℕ) (q n : ℕ) :
    q ∈ remain F P n ↔ q ∈ F ∧ ∀ l ∈ P, q % l ≠ n % l ∧ q % l ≠ (n + 2) % l := by
  classical
  by_cases h : q ∈ F <;> simp [remain, hits, h, not_or]

theorem extend_eq (F base extra : Finset ℕ) (n : ℕ) :
    remain (remain F base n) extra n = remain F (base ∪ extra) n := by
  ext q
  simp only [mem_remain, mem_union]
  aesop

theorem one_prime_losses (F P : Finset ℕ) (n : ℕ) (cap : ℕ → ℕ)
    (hc : ∀ l ∈ P, (hits F n l).card ≤ cap l) :
    F.card ≤ (remain F P n).card + ∑ l ∈ P, cap l := by
  have h : (P.biUnion (hits F n)).card ≤ ∑ l ∈ P, cap l :=
    card_biUnion_le.trans (sum_le_sum hc)
  exact (card_le_card_sdiff_add_card (s := F) (t := P.biUnion (hits F n))).trans
    (Nat.add_le_add_left h _)

theorem half_after_extension (F base extra : Finset ℕ) (n : ℕ) (cap : ℕ → ℕ)
    (u : ℝ) (hs : 2 * u ≤ (remain F base n).card)
    (hc : ∀ l ∈ extra, (hits (remain F base n) n l).card ≤ cap l)
    (he : (∑ l ∈ extra, (cap l : ℝ)) ≤ u) : u ≤ (remain F (base ∪ extra) n).card := by
  have h := one_prime_losses (remain F base n) extra n cap hc
  rw [extend_eq] at h
  have hr : ((remain F base n).card : ℝ) ≤
      (remain F (base ∪ extra) n).card + ∑ l ∈ extra, (cap l : ℝ) := by exact_mod_cast h
  linarith

/-- Only terms where the signed measured count falls below its model spend the budget. -/
theorem one_sided_sieve {ι : Type*} (s : Finset ι) (coef model measured : ι → ℝ)
    (mass actual : ℝ) (hm : 3 * mass / 4 ≤ ∑ i ∈ s, coef i * model i)
    (hl : (∑ i ∈ s, max 0 (coef i * (model i - measured i))) ≤ mass / 4)
    (ha : (∑ i ∈ s, coef i * measured i) ≤ actual) : mass / 2 ≤ actual := by
  have e : (∑ i ∈ s, coef i * model i) - (∑ i ∈ s, coef i * measured i) ≤ mass / 4 := by
    rw [← sum_sub_distrib]
    refine (sum_le_sum fun i _ => ?_).trans hl
    rw [← mul_sub]
    exact le_max_right _ _
  linarith

theorem remain_mono {F G : Finset ℕ} (h : F ⊆ G) (P : Finset ℕ) (n : ℕ) :
    remain F P n ⊆ remain G P n := by
  intro q hq
  obtain ⟨hF, hp⟩ := (mem_remain F P q n).mp hq
  exact (mem_remain G P q n).mpr ⟨h hF, hp⟩

/-- Each label below threshold costs at most the threshold. The others
    account for the excess by their individual capacity. -/
theorem heavy_label_mass {ι : Type*} (s : Finset ι) (mass : ι → ℝ)
    (threshold cap : ℝ) (ht : 0 ≤ threshold) (hc : ∀ i ∈ s, mass i ≤ cap) :
    (∑ i ∈ s, mass i) ≤ (s.card : ℝ) * threshold +
      ((s.filter fun i => threshold ≤ mass i).card : ℝ) * cap := by
  classical
  calc
    _ ≤ ∑ i ∈ s, (threshold + if threshold ≤ mass i then cap else 0) := by
      apply sum_le_sum
      intro i hi
      by_cases h : threshold ≤ mass i
      · simpa [h] using (hc i hi).trans (le_add_of_nonneg_left ht)
      · simpa [h] using (le_of_lt (lt_of_not_ge h) : mass i ≤ threshold)
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul]

/-- The six paired, four triple and one quadruple centred terms. -/
def mixedFour (a b c d dx dy dz dw : ℝ) : ℝ :=
    dx*dy*c*d + dx*dz*b*d + dx*dw*b*c + dy*dz*a*d + dy*dw*a*c + dz*dw*a*b +
    dx*dy*dz*d + dx*dy*dw*c + dx*dz*dw*b + dy*dz*dw*a + dx*dy*dz*dw

theorem centered_four_sum {ι : Type*} (s : Finset ι) (x y z w : ι → ℝ) (a b c d : ℝ)
    (hx : ∑ i ∈ s, (x i - a) = 0) (hy : ∑ i ∈ s, (y i - b) = 0)
    (hz : ∑ i ∈ s, (z i - c) = 0) (hw : ∑ i ∈ s, (w i - d) = 0) :
    (∑ i ∈ s, x i*y i*z i*w i) = (s.card : ℝ)*(a*b*c*d) +
      ∑ i ∈ s, mixedFour a b c d (x i-a) (y i-b) (z i-c) (w i-d) := by
  calc
    _ = ∑ i ∈ s, (a*b*c*d + (x i-a)*(b*c*d) + (y i-b)*(a*c*d) +
        (z i-c)*(a*b*d) + (w i-d)*(a*b*c) +
        mixedFour a b c d (x i-a) (y i-b) (z i-c) (w i-d)) := by
      apply sum_congr rfl
      intro i _
      unfold mixedFour
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, hx, hy, hz, hw, sum_const, nsmul_eq_mul]
      ring

/-- For a single right residue with both quotients prime, the two triples
    count the tests on q and q+6 separately. -/
theorem shared_quotient_bound {C A B : Finset ℕ} (ha : A ⊆ C) (hb : B ⊆ C) :
    A.card + B.card - C.card ≤ (A ∩ B).card := by
  have hsum := card_union_add_card_inter A B
  have hcap := card_le_card (union_subset ha hb)
  omega

/-- The four separate prime counts give a lower bound within one residue. -/
theorem four_single_counts {U A B C D : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ U)
    (hc : C ⊆ U) (hd : D ⊆ U) :
    A.card + B.card + C.card + D.card - 3 * U.card ≤ ((A ∩ B) ∩ (C ∩ D)).card := by
  have hab := shared_quotient_bound ha hb
  have hcd := shared_quotient_bound hc hd
  have habU : A ∩ B ⊆ U := inter_subset_left.trans ha
  have hcdU : C ∩ D ⊆ U := inter_subset_left.trans hc
  have hboth := shared_quotient_bound habU hcdU
  omega

/-- Each occupied cell in this index contains its one assigned rough point. -/
theorem exact_on_assigned_cells {ι : Type*} (u : Finset ι) (a b c d : ι → Bool) :
    (∑ i ∈ u, ((a i).toNat + (b i).toNat + (c i).toNat + (d i).toNat - 3)) =
      (u.filter fun i => a i && b i && c i && d i).card := by
  classical
  calc
    _ = ∑ i ∈ u, (if a i && b i && c i && d i then 1 else 0) := by
      apply sum_congr rfl
      intro i hi
      cases a i <;> cases b i <;> cases c i <;> cases d i <;> decide
    _ = _ := by rw [← sum_filter]; simp

#print axioms mem_remain
#print axioms extend_eq
#print axioms one_prime_losses
#print axioms half_after_extension
#print axioms one_sided_sieve
#print axioms remain_mono
#print axioms heavy_label_mass
#print axioms centered_four_sum
#print axioms shared_quotient_bound
#print axioms four_single_counts
#print axioms exact_on_assigned_cells

end Chen39CoarseRightWheel
