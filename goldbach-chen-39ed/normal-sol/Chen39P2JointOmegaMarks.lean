import Chen39CofactorP2MomentDiscrete
import Mathlib.Combinatorics.KatonaCircle

/-! Pointwise counts of products of distinct prime factors below the available level. -/

namespace Chen39P2JointOmegaMarks

open Finset
open Chen39CofactorP2MomentDiscrete (logExponent)
open scoped Classical

noncomputable section

def retainedOn (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) (δ : ℝ) : Finset (Finset ℕ) :=
  (s.powersetCard k).filter fun A => ∑ r ∈ A, x r ≤ δ

def retained (X m k : ℕ) (δ : ℝ) : Finset (Finset ℕ) :=
  retainedOn m.primeFactors k (logExponent X) δ

theorem sum_powersetCard_sums (s : Finset ℕ) (k : ℕ) (x : ℕ → ℝ) :
    (∑ A ∈ s.powersetCard (k + 1), ∑ r ∈ A, x r) =
      ((s.card - 1).choose k : ℝ) * ∑ r ∈ s, x r := by
  calc
    _ = ∑ A ∈ s.powersetCard (k + 1), ∑ r ∈ s, if r ∈ A then x r else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hA).1]
    _ = ∑ r ∈ s, ∑ A ∈ s.powersetCard (k + 1), if r ∈ A then x r else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h : ((s.powersetCard (k + 1)).filter (fun A => r ∈ A)).card =
          (s.card - 1).choose k := by
        simpa only [singleton_subset_iff, card_singleton, Nat.add_sub_cancel] using
          card_filter_powersetCard_subset ({r} : Finset ℕ) s (k + 1)
            (singleton_subset_iff.mpr hr) (by simp)
      rw [h]

theorem cutoff_iff_product {X : ℕ} (hX : 1 < X) {A : Finset ℕ} {δ : ℝ}
    (hPrime : ∀ r ∈ A, r.Prime) :
    (∑ r ∈ A, logExponent X r) ≤ δ ↔ ((A.prod id : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxPos := zero_lt_one.trans hx
  have hP : 0 < A.prod id := prod_pos fun r hr => (hPrime r hr).pos
  unfold logExponent
  rw [← sum_div, div_le_iff₀ (Real.log_pos hx),
    ← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (hPrime r hr).ne_zero), ← Nat.cast_prod,
    ← Real.log_rpow hxPos]
  exact Real.log_le_log_iff (by exact_mod_cast hP) (Real.rpow_pos_of_pos hxPos _)

theorem retainedOn_card_lower {s : Finset ℕ} (k : ℕ) {x : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hNonneg : ∀ r ∈ s, 0 ≤ x r) (hTotal : ∑ r ∈ s, x r ≤ 1) :
    (s.card.choose (k + 1) : ℝ) - ((s.card - 1).choose k : ℝ) / δ ≤
      ((retainedOn s (k + 1) x δ).card : ℝ) := by
  let F := s.powersetCard (k + 1)
  let G := retainedOn s (k + 1) x δ
  let B := F \ G
  have hGF : G ⊆ F := filter_subset _ _
  have hBC : B.card = F.card - G.card := card_sdiff_of_subset hGF
  have hFC : F.card = s.card.choose (k + 1) := card_powersetCard _ _
  have hB : (B.card : ℝ) * δ ≤ ∑ A ∈ B, ∑ r ∈ A, x r := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun A hA => by
      obtain ⟨hAF, hAG⟩ := mem_sdiff.mp hA
      exact le_of_not_ge (fun h => hAG (mem_filter.mpr ⟨hAF, h⟩)))
  have hFTotal : (∑ A ∈ F, ∑ r ∈ A, x r) ≤ ((s.card - 1).choose k : ℝ) := by
    rw [sum_powersetCard_sums]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hTotal
  have hPart : (∑ A ∈ B, ∑ r ∈ A, x r) ≤ ∑ A ∈ F, ∑ r ∈ A, x r := by
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    exact fun A hAF _ => sum_nonneg (fun r hr => hNonneg r ((mem_powersetCard.mp hAF).1 hr))
  have hC := (le_div_iff₀ hδ).mpr (hB.trans (hPart.trans hFTotal))
  rw [hBC, Nat.cast_sub (card_le_card hGF), hFC] at hC
  linarith only [hC]

private theorem factors_with_log_budget {X m R : ℕ} (hX : 1 < X) (hm : m ≤ X)
    (hSq : Squarefree m) (hR : R ≤ m.primeFactorsList.length) :
    ∃ s ⊆ m.primeFactors, s.card = R ∧ ∑ r ∈ s, logExponent X r ≤ 1 := by
  have hCard : R ≤ m.primeFactors.card := by
    rwa [← Nat.toFinset_factors, List.toFinset_card_of_nodup hSq.nodup_primeFactorsList]
  obtain ⟨s, hs, hR⟩ := exists_subset_card_eq hCard
  have hPrime (r : ℕ) (hr : r ∈ s) : r.Prime := Nat.prime_of_mem_primeFactors (hs hr)
  have hDvd : s.prod id ∣ m :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd m)
  have hProd : s.prod id ≤ X := (Nat.le_of_dvd (Nat.pos_of_ne_zero hSq.ne_zero) hDvd).trans hm
  have hSum : ∑ r ∈ s, logExponent X r ≤ 1 := by
    apply (cutoff_iff_product hX hPrime).mpr
    rw [Real.rpow_one]
    exact_mod_cast hProd
  exact ⟨s, hs, hR, hSum⟩

/-- The logarithmic mass is taken on the chosen factors of the actual
integer. Retained products give distinct usable divisors. -/
theorem retained_card_of_many_factors {X m R : ℕ} (k : ℕ) {δ : ℝ}
    (hX : 1 < X) (hm : m ≤ X) (hSq : Squarefree m) (hR : R ≤ m.primeFactorsList.length)
    (hδ : 0 < δ) :
    (R.choose (k + 1) : ℝ) - ((R - 1).choose k : ℝ) / δ ≤
      ((retained X m (k + 1) δ).card : ℝ) := by
  obtain ⟨s, hs, hR, hSum⟩ := factors_with_log_budget hX hm hSq hR
  have hPos (r : ℕ) (hr : r ∈ s) : 0 ≤ logExponent X r :=
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hSmall := retainedOn_card_lower k hδ hPos hSum
  rw [hR] at hSmall
  apply hSmall.trans
  exact_mod_cast (card_le_card (filter_subset_filter _ (powersetCard_mono hs)))

/-- The cutoff is usable as a physical modulus and the labels are its
distinct prime factors. -/
theorem retained_product {X m k : ℕ} {δ : ℝ} {A : Finset ℕ}
    (hX : 1 < X) (hA : A ∈ retained X m k δ) :
    Squarefree (A.prod id) ∧ (A.prod id).primeFactors = A ∧ A.card = k ∧
      A.prod id ∣ m ∧ ((A.prod id : ℕ) : ℝ) ≤ (X : ℝ) ^ δ := by
  obtain ⟨hP, hCut⟩ := mem_filter.mp hA
  obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp hP
  have hr (p : ℕ) (hp : p ∈ A) : p.Prime := Nat.prime_of_mem_primeFactors (hSub hp)
  refine ⟨?_, Nat.primeFactors_prod hr, hCard,
    (prod_dvd_prod_of_subset _ _ id hSub).trans (Nat.prod_primeFactors_dvd m),
    (cutoff_iff_product hX hr).mp hCut⟩
  exact squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne => Nat.coprime_iff_isRelPrime.mp ((hr p hp).coprime_iff_not_dvd.mpr
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (hr p hp) (hr q hq)).mp hd))))
    (fun p hp => (hr p hp).squarefree)

private theorem one_third_cover {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (k : ℕ) (hk : 3 * k ≤ Fintype.card α)
    (hCard : ∀ A ∈ F, A.card = k)
    (hCover : ∀ A B C : Finset α, A.card = k → B.card = k → C.card = k →
      Disjoint A B → Disjoint A C → Disjoint B C → A ∈ F ∨ B ∈ F ∨ C ∈ F) :
    (Fintype.card α).choose k ≤ 3 * F.card := by
  let n := Fintype.card α
  let part (j : Fin 3) : Fin k ↪ Fin n :=
    ⟨fun i => ⟨j.val * k + i.val, by
          have hJ : (j.val + 1) * k ≤ 3 * k := Nat.mul_le_mul_right k (by omega)
          rw [Nat.add_mul, one_mul] at hJ
          omega⟩,
      fun i i' h => Fin.ext (by have hh := congrArg Fin.val h; dsimp at hh; omega)⟩
  let J (j : Fin 3) : Finset (Fin n) := univ.map (part j)
  have hJ (j : Fin 3) : (J j).card = k := by simp [J]
  have hRange (j : Fin 3) (i : Fin n) (hi : i ∈ J j) :
      j.val * k ≤ i.val ∧ i.val < (j.val + 1) * k := by
    obtain ⟨l, _, rfl⟩ := mem_map.mp hi
    change j.val * k ≤ j.val * k + l.val ∧ j.val * k + l.val < (j.val + 1) * k
    rw [Nat.add_mul, one_mul]
    omega
  have hD : Pairwise fun j l => Disjoint (J j) (J l) := by
    intro j l hne
    rw [Finset.disjoint_left]
    intro i hij hil
    have hji := hRange j i hij
    have hli := hRange l i hil
    rcases lt_or_gt_of_ne (fun h : j.val = l.val => hne (Fin.ext h)) with h | h
    · exact (not_le_of_gt hji.2) ((Nat.mul_le_mul_right k h).trans hli.1)
    · exact (not_le_of_gt hli.2) ((Nat.mul_le_mul_right k h).trans hji.1)
  have hPref (j : Fin 3) : (Numbering.prefixed (J j)).Nonempty := by
    rw [← card_pos, Numbering.card_prefixed]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  choose g hg using hPref
  let move (j : Fin 3) : Equiv.Perm (Fin n) :=
    (g j).trans (finCongr (Fintype.card_fin n))
  have hMove (j : Fin 3) (i : Fin n) : i ∈ J j ↔ (move j i).val < k := by
    simpa only [move, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hJ j] using
      Numbering.mem_prefixed.mp (hg j) i
  let action (j : Fin 3) : Equiv.Perm (Numbering α) :=
    { toFun := fun f => f.trans (move j)
      invFun := fun f => f.trans (move j).symm
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  let B := F.biUnion Numbering.prefixed
  have hBC : B.card = F.card * (k.factorial * (n - k).factorial) := by
    rw [card_biUnion, ← Nat.nsmul_eq_mul, ← sum_const]
    · exact sum_congr rfl fun A hA => by rw [Numbering.card_prefixed, hCard A hA]
    · intro A hA C hC hne
      have hSub (D E : Finset α) (hDE : D ≠ E) (hDc : D.card = k) (hEc : E.card = k) : ¬ D ⊆ E :=
        fun h => hDE (eq_of_subset_of_card_le h (by rw [hDc, hEc]))
      exact Numbering.disjoint_prefixed_prefixed (hSub A C hne (hCard A hA) (hCard C hC))
        (hSub C A hne.symm (hCard C hC) (hCard A hA))
  have hAll : (univ : Finset (Numbering α)) ⊆
      univ.biUnion (fun j : Fin 3 => B.map (action j).symm.toEmbedding) := by
    intro f _
    let A (j : Fin 3) : Finset α := (J j).map f.symm.toEmbedding
    have hAC (j : Fin 3) : (A j).card = k := by rw [card_map, hJ]
    have hAD (j l : Fin 3) (hjl : j ≠ l) : Disjoint (A j) (A l) :=
      (disjoint_map f.symm.toEmbedding).mpr (hD hjl)
    have hHit := hCover (A 0) (A 1) (A 2) (hAC 0) (hAC 1) (hAC 2)
      (hAD 0 1 (by decide)) (hAD 0 2 (by decide)) (hAD 1 2 (by decide))
    obtain ⟨j, hj⟩ : ∃ j, A j ∈ F := hHit.elim
      (fun h => ⟨0, h⟩) (fun h => h.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩))
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_map.mpr ⟨action j f, ?_, (action j).symm_apply_apply f⟩⟩
    refine mem_biUnion.mpr ⟨A j, hj, Numbering.mem_prefixed.mpr (fun x => ?_)⟩
    change x ∈ (J j).map f.symm.toEmbedding ↔ (move j (f x)).val < (A j).card
    rw [hAC, ← hMove]
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      simpa using hi
    · intro hx
      exact mem_map.mpr ⟨f x, hx, f.symm_apply_apply x⟩
  have hK : k ≤ n := by omega
  have hN : n.factorial ≤ 3 * (F.card * (k.factorial * (n - k).factorial)) := by
    calc
      _ = (univ : Finset (Numbering α)).card := by simp [n]
      _ ≤ _ := (card_le_card hAll).trans card_biUnion_le
      _ = _ := by simp [hBC]
  rw [← Nat.choose_mul_factorial_mul_factorial hK, mul_assoc, ← mul_assoc 3] at hN
  exact Nat.le_of_mul_le_mul_right hN (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

/-- Three disjoint equally sized groups cannot all exceed a cutoff of
more than one third of the available logarithmic mass. -/
theorem retainedOn_three_groups {s : Finset ℕ} (k : ℕ) {x : ℕ → ℝ} {δ : ℝ}
    (hk : 3 * k ≤ s.card) (hδ : (1 / 3 : ℝ) < δ)
    (hNonneg : ∀ r ∈ s, 0 ≤ x r) (hTotal : ∑ r ∈ s, x r ≤ 1) :
    s.card.choose k ≤ 3 * (retainedOn s k x δ).card := by
  let val : s ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let F := ((univ : Finset s).powersetCard k).filter fun A => ∑ r ∈ A, x r.val ≤ δ
  have hF (A : Finset s) (hA : A ∈ F) : A.card = k := (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hUnionMap : (univ : Finset s).map val = s := by
    ext r
    constructor
    · intro hr
      obtain ⟨u, _, rfl⟩ := mem_map.mp hr
      exact u.property
    · intro hr
      exact mem_map.mpr ⟨⟨r, hr⟩, mem_univ _, rfl⟩
  have hCover (A B C : Finset s) (hA : A.card = k) (hB : B.card = k) (hC : C.card = k)
      (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : A ∈ F ∨ B ∈ F ∨ C ∈ F := by
    by_contra! h
    have hHit (D : Finset s) (hD : D.card = k) (hNot : D ∉ F) : δ < ∑ r ∈ D, x r.val :=
      lt_of_not_ge fun h => hNot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hD⟩, h⟩)
    have hBound : (∑ r ∈ (A ∪ B) ∪ C, x r.val) ≤ ∑ r ∈ (univ : Finset s), x r.val :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ => hNonneg r.val r.property)
    rw [sum_union (disjoint_union_left.mpr ⟨hAC, hBC⟩), sum_union hAB] at hBound
    have hSum : (∑ r ∈ (univ : Finset s), x r.val) = ∑ r ∈ s, x r := by
      calc
        _ = ∑ r ∈ (univ : Finset s).map val, x r := (sum_map (f := x) ..).symm
        _ = _ := by rw [hUnionMap]
    linarith only [hBound, hSum, hTotal, hHit A hA h.1, hHit B hB h.2.1, hHit C hC h.2.2, hδ]
  have h := one_third_cover F k (by simpa using hk) hF hCover
  rw [Fintype.card_coe] at h
  apply h.trans (Nat.mul_le_mul_left 3 ?_)
  apply card_le_card_of_injOn (fun A : Finset s => A.map val)
  · intro A hA
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, (card_map _).trans (hF A hA)⟩, ?_⟩
    · intro r hr
      obtain ⟨i, _, rfl⟩ := mem_map.mp hr
      exact i.property
    · rw [sum_map]
      exact (mem_filter.mp hA).2
  · intro A _ B _ hAB
    exact map_injective val hAB

theorem retained_large_omega {X m : ℕ} (hX : 1 < X) (hm : m ≤ X) (hSq : Squarefree m)
    (hBad : 32 < m.primeFactorsList.length) :
    64512240 ≤ (retained X m 11 (167 / 500)).card := by
  obtain ⟨s, hs, hR, hSum⟩ := factors_with_log_budget hX hm hSq
    (show 33 ≤ m.primeFactorsList.length by omega)
  have hC := retainedOn_three_groups 11 (by rw [hR]) (by norm_num : (1 / 3 : ℝ) < 167 / 500)
    (x := logExponent X) (fun r _ => div_nonneg (Real.log_natCast_nonneg r) (Real.log_natCast_nonneg X)) hSum
  have hA : (retainedOn s 11 (logExponent X) (167 / 500)).card ≤
      (retained X m 11 (167 / 500)).card :=
    card_le_card (filter_subset_filter _ (powersetCard_mono hs))
  have hN : (33 : ℕ).choose 11 = 193536720 := by decide
  rw [hR, hN] at hC
  omega

def omegaPenalty (X m : ℕ) : ℝ := ((retained X m 11 (167 / 500)).card : ℝ) / 64512240

theorem omegaPenalty_of_large_omega {X m : ℕ} (hX : 1 < X) (hm : m ≤ X) (hSq : Squarefree m)
    (hBad : 32 < m.primeFactorsList.length) : 1 ≤ omegaPenalty X m := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64512240)).mpr
  rw [one_mul]
  exact_mod_cast retained_large_omega hX hm hSq hBad

#print axioms retained_card_of_many_factors
#print axioms retained_product
#print axioms retainedOn_three_groups
#print axioms omegaPenalty_of_large_omega

end
end Chen39P2JointOmegaMarks
