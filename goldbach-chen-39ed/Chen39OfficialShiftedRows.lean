import GapSixNecessary

namespace Chen39OfficialShiftedRows

open Finset Sol39Chen
open scoped Classical
noncomputable section

/-- The single-prime condition in the official ChenForcedThree conclusion. -/
abbrev forcedOk (p : ℕ) : Prop :=
  3 < p ∧ p.Prime ∧ ¬ 9 ∣ p+2 ∧
    ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2

def officialMiss (Y : ℕ) : Finset ℕ :=
  (Icc 4 Y).filter fun m => Even m ∧ ¬ ∃ p q : ℕ, forcedOk p ∧ forcedOk q ∧ p+q=m

abbrev OfficialBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
    ((officialMiss Y).card : ℝ) ≤ C*(Y : ℝ)^(1-(1/10000 : ℝ))

/-- Exact type of the registered declaration at upstream commit 7038cd12. -/
theorem official_type_agrees : (
by
  classical
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))
) ↔ OfficialBound := Iff.rfl

def lefts (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => ChenPrime p ∧ ChenPrime (n-p)

def targets (X : ℕ) : Finset ℕ :=
  (Ioc (X+X/2) (2*X)).filter fun n => n%6=4

def missingRows (X : ℕ) : Finset ℕ :=
  (targets X).filter fun n => ¬(lefts n).Nonempty ∨ ¬(lefts (n+6)).Nonempty

def occupiedDisjoint (X : ℕ) : Finset ℕ :=
  (targets X).filter fun n => (lefts n).Nonempty ∧ (lefts (n+6)).Nonempty ∧
    ¬(lefts n ∩ lefts (n+6)).Nonempty

theorem common_left_iff (n : ℕ) :
    (lefts n ∩ lefts (n+6)).Nonempty ↔ HasRepresentation n := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h₀, h₆⟩ := mem_inter.mp hp
    obtain ⟨hr, hcp, hcq⟩ := mem_filter.mp h₀
    have hpn := mem_range.mp hr
    have ht := (mem_filter.mp h₆).2.2
    rw [show n+6-p = n-p+6 by omega] at ht
    exact ⟨p, hr, hcp, hcq, ht⟩
  · rintro ⟨p, hr, hcp, hcq, hct⟩
    have hpn := mem_range.mp hr
    refine ⟨p, ?_⟩
    apply mem_inter.mpr
    refine ⟨mem_filter.mpr ⟨hr, hcp, hcq⟩, mem_filter.mpr ⟨mem_range.mpr (by omega), hcp, ?_⟩⟩
    simpa only [show n+6-p = n-p+6 by omega] using hct

private theorem prime_mod_three_ne_zero {p : ℕ} (hp : 3 < p) (hprime : p.Prime) :
    p%3 ≠ 0 := by
  intro hz
  obtain h | h := (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero hz)
  all_goals omega

theorem forced_hits {n : ℕ} (hn : n%6=4)
    (hit : ∃ p q : ℕ, forcedOk p ∧ forcedOk q ∧ p+q=n) : (lefts n).Nonempty := by
  obtain ⟨p, q, ⟨hp, hp', _, lp⟩, ⟨hq, hq', _, lq⟩, hsum⟩ := hit
  have hp₃ := prime_mod_three_ne_zero hp hp'
  have hq₃ := prime_mod_three_ne_zero hq hq'
  have pn : ¬3 ∣ p+2 := by omega
  have qn : ¬3 ∣ q+2 := by omega
  have cp : ChenPrime p := ⟨hp', by simpa [pn] using lp⟩
  have cq : ChenPrime q := ⟨hq', by simpa [qn] using lq⟩
  refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), cp, ?_⟩⟩
  simpa only [show n-p=q by omega] using cq

private theorem miss_mem {n Y : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ Y) (hn : n%6=4)
    (hm : ¬(lefts n).Nonempty) : n ∈ officialMiss Y := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, ⟨n/2, by omega⟩, fun h => hm (forced_hits hn h)⟩

theorem shifted_missing_card (X : ℕ) :
    (missingRows X).card ≤ 2*(officialMiss (2*X+6)).card := by
  let A := (targets X).filter fun n => ¬(lefts n).Nonempty
  let B := (targets X).filter fun n => ¬(lefts (n+6)).Nonempty
  have sub : missingRows X ⊆ A ∪ B := by
    intro n hn
    obtain ⟨ht, h₀ | h₆⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h₀⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, h₆⟩)
  have a : A ⊆ officialMiss (2*X+6) := by
    intro n hn
    obtain ⟨ht, hm⟩ := mem_filter.mp hn
    obtain ⟨hi, hmod⟩ := mem_filter.mp ht
    obtain ⟨lo, up⟩ := mem_Ioc.mp hi
    exact miss_mem (by omega) (by omega) hmod hm
  have b : B.card ≤ (officialMiss (2*X+6)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n+6)
    · intro n hn
      obtain ⟨ht, hm⟩ := mem_filter.mp hn
      obtain ⟨hi, hmod⟩ := mem_filter.mp ht
      obtain ⟨lo, up⟩ := mem_Ioc.mp hi
      change n+6 ∈ officialMiss (2*X+6)
      exact miss_mem (by omega) (by omega) (by omega) hm
    · intro n _ m _ he
      change n+6=m+6 at he
      omega
  have h := (card_le_card sub).trans (card_union_le A B)
  have ha := card_le_card a
  omega

/-- The input is definitionally the conclusion of Conjectures.Goldbach.ChenForcedThree. -/
theorem two_occupied_rows (official : OfficialBound) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      ((missingRows X).card : ℝ) ≤ K*((2*X+6 : ℕ) : ℝ)^(1-(1/10000 : ℝ)) := by
  obtain ⟨C, hc, bound⟩ := official
  refine ⟨2*C, by positivity, ?_⟩
  intro X
  have h₁ : ((missingRows X).card : ℝ) ≤ 2*((officialMiss (2*X+6)).card : ℝ) := by
    exact_mod_cast shifted_missing_card X
  have h₂ := bound (2*X+6) (by omega)
  linarith only [h₁, h₂]

private theorem occupied_of_common {n : ℕ} (h : (lefts n ∩ lefts (n+6)).Nonempty) :
    (lefts n).Nonempty ∧ (lefts (n+6)).Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨⟨p, (mem_inter.mp hp).1⟩, ⟨p, (mem_inter.mp hp).2⟩⟩

theorem bad_card_exact (X : ℕ) :
    ((targets X).filter fun n => ¬HasRepresentation n).card =
      (missingRows X).card + (occupiedDisjoint X).card := by
  have d : Disjoint (missingRows X) (occupiedDisjoint X) := by
    apply disjoint_left.mpr
    intro n hm ho
    obtain ⟨_, h₀, h₆, _⟩ := mem_filter.mp ho
    rcases (mem_filter.mp hm).2 with h | h
    · exact h h₀
    · exact h h₆
  have eq : ((targets X).filter fun n => ¬HasRepresentation n) =
      missingRows X ∪ occupiedDisjoint X := by
    ext n
    simp only [missingRows, occupiedDisjoint, mem_filter, mem_union, ← common_left_iff]
    constructor
    · rintro ⟨ht, hm⟩
      by_cases h₀ : (lefts n).Nonempty
      · by_cases h₆ : (lefts (n+6)).Nonempty
        · exact Or.inr ⟨ht, h₀, h₆, hm⟩
        · exact Or.inl ⟨ht, Or.inr h₆⟩
      · exact Or.inl ⟨ht, Or.inl h₀⟩
    · rintro (⟨ht, h₀ | h₆⟩ | ⟨ht, _, _, hm⟩)
      · exact ⟨ht, fun h => h₀ (occupied_of_common h).1⟩
      · exact ⟨ht, fun h => h₆ (occupied_of_common h).2⟩
      · exact ⟨ht, hm⟩
  rw [eq, card_union_of_disjoint d]

private def frozenBad (X : ℕ) : Finset ℕ :=
  (Icc (X+X/2+1) (2*X)).filter fun n => n%6=4 ∧ ¬HasRepresentation n

private theorem frozen_bad_card (X : ℕ) :
    (frozenBad X).card = (missingRows X).card + (occupiedDisjoint X).card := by
  have eq : frozenBad X = (targets X).filter fun n => ¬HasRepresentation n := by
    ext n
    simp only [frozenBad, targets, mem_filter, mem_Icc, mem_Ioc, Nat.add_one_le_iff]
    tauto
  rw [eq, bad_card_exact]

def PowerExceptional (rows : ℕ → Finset ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    ((rows X).card : ℝ) ≤ C*(X : ℝ)^(1-δ)

/-- Once the registered single-row theorem is available, the frozen target is equivalent
to a power saving for disjoint pairs of occupied rows. -/
theorem frozen_iff_occupied_disjoint (official : OfficialBound) :
    FrozenRightBound ↔ PowerExceptional occupiedDisjoint := by
  change PowerExceptional frozenBad ↔ PowerExceptional occupiedDisjoint
  constructor
  · rintro ⟨δ, C, hδ, hδ₁, hC, T, h⟩
    refine ⟨δ, C, hδ, hδ₁, hC, T, fun X hx => ?_⟩
    have le : (occupiedDisjoint X).card ≤ (frozenBad X).card := by
      rw [frozen_bad_card]
      omega
    exact (Nat.cast_le.mpr le).trans (h X hx)
  · rintro ⟨η, C, hη, hη₁, hC, T, h⟩
    obtain ⟨K, hK, hmiss⟩ := two_occupied_rows official
    let a : ℝ := 1/10000
    let δ := min η a
    let A : ℝ := K * (8 : ℝ)^(1-a)
    have ha : 0 < a := by norm_num [a]
    have ha₁ : a ≤ 1 := by norm_num [a]
    have hA : 0 < A := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
    refine ⟨δ, A+C, lt_min hη ha, (min_le_left η a).trans_lt hη₁, add_pos hA hC,
      max 1 T, fun X hx => ?_⟩
    have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_left 1 T).trans hx
    have hxT := (le_max_right 1 T).trans hx
    have scale : ((2*X+6 : ℕ) : ℝ)^(1-a) ≤ (8 : ℝ)^(1-a)*(X : ℝ)^(1-a) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg X)]
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (sub_nonneg.mpr ha₁)
      push_cast
      linarith
    have h₀ : ((missingRows X).card : ℝ) ≤ A*(X : ℝ)^(1-δ) := calc
      _ ≤ K*((2*X+6 : ℕ) : ℝ)^(1-a) := hmiss X
      _ ≤ K*((8 : ℝ)^(1-a)*(X : ℝ)^(1-a)) := mul_le_mul_of_nonneg_left scale hK.le
      _ = A*(X : ℝ)^(1-a) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁
        (sub_le_sub_left (min_le_right η a) 1)) hA.le
    have h₆ : ((occupiedDisjoint X).card : ℝ) ≤ C*(X : ℝ)^(1-δ) :=
      (h X hxT).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁
        (sub_le_sub_left (min_le_left η a) 1)) hC.le)
    rw [frozen_bad_card, Nat.cast_add, add_mul]
    exact add_le_add h₀ h₆

#print axioms official_type_agrees
#print axioms common_left_iff
#print axioms forced_hits
#print axioms shifted_missing_card
#print axioms two_occupied_rows
#print axioms bad_card_exact
#print axioms frozen_iff_occupied_disjoint

end
end Chen39OfficialShiftedRows
