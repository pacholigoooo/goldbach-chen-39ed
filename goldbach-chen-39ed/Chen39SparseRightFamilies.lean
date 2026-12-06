import Chen39TwinFactorLoss

namespace Chen39SparseRightFamilies

open Finset Chen39RoughWitnessCount Chen39GapSixStock
open scoped BigOperators

def chenBool (p : ℕ) : Bool :=
  decide p.Prime && decide ((p+2).primeFactorsList.length ≤ 2)

@[simp] theorem chenBool_iff (p : ℕ) : chenBool p = true ↔ chen p := by
  simp [chenBool, chen]

def literalSet (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun p => chenBool p && chenBool (n-p) && chenBool (n-p+6))

theorem literalSet_eq (n : ℕ) : literalSet n = representations n := by
  classical
  ext p
  simp [literalSet, representations, and_assoc]

theorem originalHit_iff (n : ℕ) : originalHit n ↔ 0 < (literalSet n).card := by
  classical
  rw [card_pos, literalSet_eq]
  simp [originalHit, representations, Finset.Nonempty]

-- These are actual equalities of the complete sets of left endpoints.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem three_boundaries :
    literalSet 4 = ∅ ∧ literalSet 10 = {3,5} ∧ literalSet 226 = {179} := by
  decide +kernel

theorem exact_window_failure {N X : ℕ} (hX : 2*X ≤ N)
    (h : ∀ n ≤ N, n%6=4 → (0 < (literalSet n).card ↔ n ≠ 4)) :
    failures X originalHit = if X=2 then {4} else ∅ := by
  classical
  ext n
  simp only [failures, failuresIn, mem_filter, mem_Icc, originalHit_iff]
  split_ifs with he
  · simp only [mem_singleton]
    constructor
    · rintro ⟨⟨hl,hu⟩,hr,hn⟩
      omega
    · rintro rfl
      have hh := h 4 (by omega) (by decide)
      simp_all
  · simp only [notMem_empty, iff_false]
    rintro ⟨⟨hl,hu⟩,hr,hn⟩
    have hh := h n (by omega) hr
    omega

theorem window_below_three_iff {N X : ℕ} (hX : 2*X ≤ N)
    (h : ∀ n ≤ N, n%6=4 → ((literalSet n).card < 3 ↔ n=4 ∨ n=10 ∨ n=226)) :
    (∃ n, X+X/2 < n ∧ n ≤ 2*X ∧ n%6=4 ∧ (literalSet n).card < 3) ↔
       X=2 ∨ X=5 ∨ X=6 ∨ (113 ≤ X ∧ X ≤ 150) := by
  constructor
  · rintro ⟨n,hl,hu,hr,hn⟩
    have hh := (h n (by omega) hr).mp hn
    omega
  · intro hs
    rcases hs with h₂ | h₅ | h₆ | hbig
    · exact ⟨4, by omega, by omega, by decide, (h 4 (by omega) (by decide)).mpr (by omega)⟩
    · exact ⟨10, by omega, by omega, by decide, (h 10 (by omega) (by decide)).mpr (by omega)⟩
    · exact ⟨10, by omega, by omega, by decide, (h 10 (by omega) (by decide)).mpr (by omega)⟩
    · exact ⟨226, by omega, by omega, by decide, (h 226 (by omega) (by decide)).mpr (by omega)⟩

-- S q n is the incidence of the true left summand n-q for a specified right q.
def degree (F : Finset ℕ) (S : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := ∑ q ∈ F, S q n

theorem first_moment (I F : Finset ℕ) (S : ℕ → ℕ → ℕ) :
    ∑ n ∈ I, degree F S n = ∑ q ∈ F, ∑ n ∈ I, S q n := by
  exact sum_comm

theorem second_moment (I F : Finset ℕ) (S : ℕ → ℕ → ℕ) :
    ∑ n ∈ I, (degree F S n)^2 =
      ∑ q ∈ F, ∑ t ∈ F, ∑ n ∈ I, S q n * S t n := by
  simp only [degree, sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun n _ => Nat.mul_comm _ _

theorem incidence_coverage (I F : Finset ℕ) (S : ℕ → ℕ → ℕ) :
    (∑ q ∈ F, ∑ n ∈ I, S q n)^2 ≤
      (I.filter (fun n => 0 < degree F S n)).card *
        (∑ q ∈ F, ∑ t ∈ F, ∑ n ∈ I, S q n*S t n) := by
  rw [← first_moment, ← second_moment]
  let U := I.filter (fun n => 0 < degree F S n)
  have hU : U ⊆ I := filter_subset ..
  have e₁ : ∑ n ∈ U, degree F S n = ∑ n ∈ I, degree F S n := by
    apply sum_subset hU
    intro n hn hnot
    simpa [U, hn, Nat.not_lt] using hnot
  have e₂ : ∑ n ∈ U, (degree F S n)^2 = ∑ n ∈ I, (degree F S n)^2 := by
    apply sum_subset hU
    intro n hn hnot
    have hz : degree F S n = 0 := by simpa [U, hn, Nat.not_lt] using hnot
    simp [hz]
  have hc := sq_sum_le_card_mul_sum_sq (s := U) (f := degree F S)
  simpa only [e₁, e₂, Nat.cast_id] using hc

theorem balanced_assignment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Finset ℕ) (d : ℕ)
    (h : ∀ G : Finset ι, G.card*d ≤ (G.biUnion A).card) :
    ∃ f : ι × Fin d → ℕ, Function.Injective f ∧ ∀ i, f i ∈ A i.1 := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : ι × Fin d => A i.1)).mp
  intro s
  let G := s.image Prod.fst
  have hsub : s ⊆ G ×ˢ (univ : Finset (Fin d)) := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
  have he : G.biUnion A = s.biUnion (fun i => A i.1) := by
    ext n
    constructor
    · intro hn
      obtain ⟨q,hq,ha⟩ := mem_biUnion.mp hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
      exact mem_biUnion.mpr ⟨i,hi,ha⟩
    · intro hn
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp hn
      exact mem_biUnion.mpr ⟨i.1,mem_image_of_mem _ hi,ha⟩
  calc
    s.card ≤ (G ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
    _ = G.card*d := by simp
    _ ≤ _ := he ▸ h G

def separated (S : Finset ℕ) (near : ℕ → Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ near x

theorem separated_packing (T : Finset ℕ) (near : ℕ → Finset ℕ) (D : ℕ)
    (hrefl : ∀ x ∈ T, x ∈ near x)
    (hsym : ∀ x ∈ T, ∀ y ∈ T, y ∈ near x → x ∈ near y)
    (hcap : ∀ x ∈ T, (near x).card ≤ D) :
    ∃ S ⊆ T, separated S near ∧ T.card ≤ S.card*D := by
  classical
  let pool := T.powerset.filter (fun S => separated S near)
  have hp : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [separated]⟩
  obtain ⟨S,hS,hm⟩ := exists_max_image pool Finset.card ⟨∅,hp⟩
  obtain ⟨hsub,hs⟩ := mem_filter.mp hS
  have hST := mem_powerset.mp hsub
  refine ⟨S,hST,hs,?_⟩
  have hcover : T ⊆ S.biUnion near := by
    intro x hx
    by_contra hn
    have hfar : ∀ y ∈ S, x ∉ near y := fun y hy he => hn (mem_biUnion.mpr ⟨y,hy,he⟩)
    have hxs : x ∉ S := fun hy => hfar x hy (hrefl x hx)
    have hnew : insert x S ∈ pool := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hST),?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with heqa | has
      · subst a
        rcases mem_insert.mp hb with heqb | hbs
        · exact (hab heqb.symm).elim
        · exact fun he => hfar b hbs (hsym x hx b (hST hbs) he)
      · rcases mem_insert.mp hb with heqb | hbs
        · subst b
          exact hfar a has
        · exact hs a has b hbs hab
    have hle := hm (insert x S) hnew
    simp [hxs] at hle
  exact (card_le_card hcover).trans (card_biUnion_le_card_mul S near D fun x hx => hcap x (hST hx))

def targetSet (F : Finset ℕ) (p : ℕ) : Finset ℕ := F.image (p+·)

theorem translates_disjoint_iff (F : Finset ℕ) (p t : ℕ) :
    Disjoint (targetSet F p) (targetSet F t) ↔
      ∀ q ∈ F, ∀ u ∈ F, p+q ≠ t+u := by
  constructor
  · intro hd q hq u hu he
    have h₁ : p+q ∈ targetSet F p := mem_image_of_mem _ hq
    have h₂ : p+q ∈ targetSet F t := he ▸ mem_image_of_mem _ hu
    exact disjoint_left.mp hd h₁ h₂
  · intro h
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨q,hq,hqn⟩ := mem_image.mp hn
    obtain ⟨u,hu,hun⟩ := mem_image.mp hm
    exact h q hq u hu (hqn.trans hun.symm)

theorem simultaneous_targets (P F : Finset ℕ) (hp : ∀ p ∈ P, chen p)
    (hf : ∀ q ∈ F, chen q ∧ chen (q+6))
    (hs : ∀ p ∈ P, ∀ t ∈ P, p ≠ t → ∀ q ∈ F, ∀ u ∈ F, p+q ≠ t+u) :
    (P.biUnion (targetSet F)).card = P.card*F.card ∧
      ∀ n ∈ P.biUnion (targetSet F), originalHit n := by
  constructor
  · have hd : (P : Set ℕ).PairwiseDisjoint (targetSet F) :=
      fun p h₁ t h₂ hne => (translates_disjoint_iff F p t).mpr (hs p h₁ t h₂ hne)
    rw [card_biUnion hd]
    have hh (p : ℕ) : (targetSet F p).card = F.card :=
      card_image_of_injective F (fun _ _ h => Nat.add_left_cancel h)
    simp [hh]
  · intro n hn
    obtain ⟨p,h₁,h₂⟩ := mem_biUnion.mp hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h₂
    obtain ⟨hqr,hqt⟩ := hf q hq
    exact Chen39TwinFactorLoss.hit_of_true_seed (by omega : q ≤ p+q)
      (by simpa only [Nat.add_sub_cancel] using hp p h₁) hqr hqt

end Chen39SparseRightFamilies
