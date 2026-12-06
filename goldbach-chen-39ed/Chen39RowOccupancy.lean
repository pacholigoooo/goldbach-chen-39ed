import Mathlib

namespace Chen39RowOccupancy

open Finset
open scoped BigOperators

/-- A point removed in more than one coordinate contributes at least once to the sum. -/
theorem surviving_or_charged {α ι : Type*} [DecidableEq α] (F : Finset α)
    (P : Finset ι) (blocked : ι → Finset α) :
    F.card ≤ (F \ P.biUnion blocked).card + ∑ p ∈ P, (blocked p).card := by
  have sub : F ⊆ (F \ P.biUnion blocked) ∪ P.biUnion blocked := by
    intro x hx
    by_cases h : x ∈ P.biUnion blocked
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

/-- Factor the exponential count on a product of complete prime residue classes. -/
theorem local_exponential_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)
    (loads : (i : ι) → Fin (p i) → ℕ) :
    (∑ f : (i : ι) → Fin (p i), (3 : ℝ) ^ (∑ i, loads i (f i))) =
    ∏ i, ∑ r : Fin (p i), (3 : ℝ) ^ loads i r := by
  classical
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro f _
  exact (Finset.prod_pow_eq_pow_sum univ (fun i => loads i (f i)) (3 : ℝ)).symm

theorem bad_row_moment {α : Type*} (rows bad : Finset α) (loads : α → ℕ) (k : ℕ)
    (hs : bad ⊆ rows) (h : ∀ a ∈ bad, k ≤ loads a) :
    (bad.card : ℝ) * (3 : ℝ)^k ≤ ∑ a ∈ rows, (3 : ℝ)^loads a := by
  calc
    _ = ∑ _a ∈ bad, (3 : ℝ)^k := by simp
    _ ≤ ∑ a ∈ bad, (3 : ℝ)^loads a := sum_le_sum fun a ha =>
      pow_le_pow_right₀ (by norm_num) (h a ha)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)

private theorem all_dvd_iff {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (j : ℕ) :
    (∀ p ∈ P, p ∣ j+1) ↔ (∏ p ∈ P, p) ∣ j+1 := by
  constructor
  · intro h
    have sub : P ⊆ (j+1).primeFactors := fun p hmem =>
      Nat.mem_primeFactors.mpr ⟨hp p hmem,h p hmem,by omega⟩
    exact (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  · intro h p hmem
    exact (dvd_prod_of_mem id hmem).trans h

/-- Average over the actual finite list of moduli; divisibility events need no independence. -/
theorem modulus_product_mean (D : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hp : ∀ p ∈ P, p.Prime) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ j ∈ range D, ∏ p ∈ P, (1 + if p ∣ j+1 then w p else 0)) ≤
      (D : ℝ) * ∏ p ∈ P, (1 + w p / (p : ℝ)) := by
  classical
  simp_rw [prod_one_add]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro T hT
  have hs := mem_powerset.mp hT
  have expand (j : ℕ) : (∏ p ∈ T, if p ∣ j+1 then w p else 0) =
      if (∏ p ∈ T, p) ∣ j+1 then ∏ p ∈ T, w p else 0 := by
    rw [prod_ite_zero]
    simp only [all_dvd_iff (P := T) (fun p ht => hp p (hs ht))]
  simp_rw [expand]
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  have hn := Nat.cast_div_le (α := ℝ) (m := D) (n := ∏ p ∈ T, p)
  calc
    _ ≤ ((D : ℝ)/((∏ p ∈ T, p : ℕ) : ℝ)) * ∏ p ∈ T, w p :=
      mul_le_mul_of_nonneg_right hn (prod_nonneg fun p ht => hw p (hs ht))
    _ = _ := by rw [prod_div_distrib,Nat.cast_prod]; ring

/-- A colliding actual representation uses the obstructing prime as its left endpoint. -/
theorem forced_left_or_uncovered_right {n p q r M : ℕ} (P : Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime) (hM : ∀ l ∈ P, l ∣ M)
    (hn : n ≡ r [MOD M]) (hsum : p + q = n) (hp : p.Prime) :
    p ∈ P ∨ ∀ l ∈ P, ¬ q ≡ r [MOD l] := by
  by_cases hmem : p ∈ P
  · exact Or.inl hmem
  · right
    intro l hl hq
    have hcancel : p + q ≡ 0 + q [MOD l] := by
      simpa only [hsum, zero_add] using (hn.of_dvd (hM l hl)).trans hq.symm
    have hdiv : l ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' q hcancel)
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact (hP l hl).ne_one h
    · exact hmem (h ▸ hl)

/-- Count distinct targets by the obstructing left primes and the remaining genuine right endpoints. -/
theorem target_count_of_forced_or_free {α β : Type*} [DecidableEq α] (H : Finset α)
    (P T : Finset β) (left right : β → Finset α)
    (h : ∀ n ∈ H, (∃ p ∈ P, n ∈ left p) ∨ (∃ q ∈ T, n ∈ right q)) :
    H.card ≤ (∑ p ∈ P, (left p).card) + ∑ q ∈ T, (right q).card := by
  have sub : H ⊆ P.biUnion left ∪ T.biUnion right := by
    intro n hn
    rcases h n hn with hl | hr
    · exact mem_union_left _ (mem_biUnion.mpr hl)
    · exact mem_union_right _ (mem_biUnion.mpr hr)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))

#print axioms surviving_or_charged
#print axioms local_exponential_sum
#print axioms bad_row_moment
#print axioms modulus_product_mean
#print axioms forced_left_or_uncovered_right
#print axioms target_count_of_forced_or_free

end Chen39RowOccupancy
