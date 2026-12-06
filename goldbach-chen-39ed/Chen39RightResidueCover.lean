import Mathlib

namespace Chen39RightResidueCover

open Finset
open scoped BigOperators

structure Column (α : Type*) where
  choices : Finset ℕ
  hits : ℕ → Finset α

variable {α : Type*} [DecidableEq α]

/-- Count residue profiles that hit every label in the given finite set. -/
def coverCount (need : Finset α) : List (Column α) → ℕ
  | [] => if need = ∅ then 1 else 0
  | c :: rest => ∑ b ∈ c.choices, coverCount (need \ c.hits b) rest

/-- The order of two independent residue choices has no effect. -/
theorem count_swap (need : Finset α) (a b : Column α) (rest : List (Column α)) :
    coverCount need (a :: b :: rest) = coverCount need (b :: a :: rest) := by
  simp only [coverCount]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro u _
  congr 1
  ext x
  simp only [mem_sdiff]
  tauto

private theorem move_to_end (a : Column α) (rest : List (Column α)) (need : Finset α) :
    coverCount need (a :: rest) = coverCount need (rest ++ [a]) := by
  induction rest generalizing need with
  | nil => rfl
  | cons b rest ih =>
    rw [count_swap, List.cons_append]
    simp only [coverCount]
    exact sum_congr rfl (fun u _ => ih (need \ b.hits u))

private theorem last_mono (a b : Column α) (rest : List (Column α))
    (h : ∀ F, coverCount F [a] ≤ coverCount F [b]) (need : Finset α) :
    coverCount need (rest ++ [a]) ≤ coverCount need (rest ++ [b]) := by
  induction rest generalizing need with
  | nil => exact h need
  | cons c rest ih =>
    simp only [List.cons_append, coverCount]
    exact sum_le_sum (fun u _ => ih (need \ c.hits u))

/-- A single-column comparison for every set of unhit labels persists over independent choices. -/
theorem replace_columns {a b : List (Column α)}
    (h : List.Forall₂ (fun x y => ∀ F, coverCount F [x] ≤ coverCount F [y]) a b)
    (need : Finset α) : coverCount need a ≤ coverCount need b := by
  induction h generalizing need with
  | nil => exact le_rfl
  | @cons x y xs ys head _ ih =>
    calc
      coverCount need (x :: xs) = coverCount need (xs ++ [x]) := move_to_end _ _ _
      _ ≤ coverCount need (xs ++ [y]) := last_mono _ _ _ head _
      _ = coverCount need (y :: xs) := (move_to_end _ _ _).symm
      _ ≤ coverCount need (y :: ys) := by
        simp only [coverCount]
        exact sum_le_sum (fun u _ => ih (need \ y.hits u))

variable [Fintype α]

/-- The real residues belonging to one label are given by a single value per column. -/
def labelColumn (choices : Finset ℕ) (code : α → ℕ) : Column α :=
  ⟨choices, fun b => univ.filter (fun a => code a = b)⟩

private theorem one_column (choices : Finset ℕ) (code : α → ℕ) (need : Finset α) :
    coverCount need [labelColumn choices code] =
      (choices.filter (fun b => ∀ a ∈ need, code a = b)).card := by
  classical
  have hsub (b : ℕ) : need \ (univ.filter fun a => code a = b) = ∅ ↔ ∀ a ∈ need, code a = b := by
    constructor
    · intro hz a ha
      by_contra hne
      have hm : a ∈ need \ (univ.filter fun v => code v = b) := mem_sdiff.mpr ⟨ha, by simpa using hne⟩
      simp [hz] at hm
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hn, hb⟩ := mem_sdiff.mp ha
      exact hb (mem_filter.mpr ⟨mem_univ _,h a hn⟩)
  simp only [coverCount, labelColumn, hsub]
  simp

/-- Collisions of residue labels can only increase the number of wholly covered profiles. -/
theorem collisions_help (choices : Finset ℕ) (ideal actual : α → ℕ)
    (hi : Function.Injective ideal) (hiS : ∀ a, ideal a ∈ choices)
    (haS : ∀ a, actual a ∈ choices) (need : Finset α) :
    coverCount need [labelColumn choices ideal] ≤ coverCount need [labelColumn choices actual] := by
  classical
  rw [one_column, one_column]
  by_cases he : need = ∅
  · simp [he]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
  by_cases same : ∀ t ∈ need, t = a
  · have hs : need = {a} := by
      ext t
      constructor
      · intro ht
        simpa only [mem_singleton] using same t ht
      · intro ht
        exact (mem_singleton.mp ht) ▸ ha
    simp [hs, eq_comm]
    rw [Finset.filter_eq', Finset.filter_eq', ite_eq_left (hiS a), ite_eq_left (haS a)]
    simp
  · have empty : (choices.filter (fun b => ∀ t ∈ need, ideal t = b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have ht := (mem_filter.mp hb).2
      exact same (fun t h => hi ((ht t h).trans (ht a ha).symm))
    simp [empty]

/-- A label can be individually prescribed, independently of the other labels. -/
def HasSingletonCodes (c : Column α) : Prop :=
  ∃ code : α → ℕ, Function.Injective code ∧ ∀ a, code a ∈ c.choices ∧ c.hits (code a) = {a}

omit [Fintype α] in
/-- Assign the distinct labels to the distinct columns in any permutation. -/
theorem factorial_lower (cols : List (Column α)) (need : Finset α)
    (hcols : ∀ c ∈ cols, HasSingletonCodes c) (hlen : need.card = cols.length) :
    cols.length.factorial ≤ coverCount need cols := by
  classical
  induction cols generalizing need with
  | nil =>
    have hz : need = ∅ := card_eq_zero.mp (by simpa using hlen)
    simp [coverCount, hz]
  | cons c cs ih =>
    obtain ⟨code, hinj, hcode⟩ := hcols c (by simp)
    have htail : ∀ x ∈ cs, HasSingletonCodes x := fun x hx => hcols x (by simp [hx])
    have hlen' : need.card = cs.length + 1 := by simpa using hlen
    calc
      (c :: cs).length.factorial = ∑ _a ∈ need, cs.length.factorial := by
        simp [Nat.factorial_succ,hlen']
      _ ≤ ∑ a ∈ need, coverCount (need \ c.hits (code a)) cs := by
        apply sum_le_sum
        intro a ha
        apply ih _ htail
        rw [(hcode a).2, Finset.sdiff_singleton_eq_erase, card_erase_of_mem ha, hlen']
        omega
      _ = ∑ b ∈ need.image code, coverCount (need \ c.hits b) cs := by
        rw [sum_image (fun a _ b _ hab => hinj hab)]
      _ ≤ coverCount need (c :: cs) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨a,_,rfl⟩ := mem_image.mp hb
          exact (hcode a).1
        · intros
          omega

theorem singleton_codes_of_injective (choices : Finset ℕ) (code : α → ℕ)
    (hi : Function.Injective code) (hS : ∀ a, code a ∈ choices) :
    HasSingletonCodes (labelColumn choices code) := by
  refine ⟨code, hi, fun a => ⟨hS a, ?_⟩⟩
  ext b
  simp [labelColumn,hi.eq_iff]

/-- With as many independent columns as required labels, actual collisions
    preserve the factorial lower bound for the number of covering profiles. -/
theorem actual_factorial_lower (cols : List (Finset ℕ × (α → ℕ))) (ideal : α → ℕ)
    (hi : Function.Injective ideal) (need : Finset α) (hlen : need.card = cols.length)
    (hS : ∀ c ∈ cols, (∀ a, ideal a ∈ c.1) ∧ (∀ a, c.2 a ∈ c.1)) :
    cols.length.factorial ≤ coverCount need (cols.map fun c => labelColumn c.1 c.2) := by
  let ref := fun c : Finset ℕ × (α → ℕ) => labelColumn c.1 ideal
  let raw := fun c : Finset ℕ × (α → ℕ) => labelColumn c.1 c.2
  have pairs (xs : List (Finset ℕ × (α → ℕ)))
      (hx : ∀ c ∈ xs, (∀ a, ideal a ∈ c.1) ∧ (∀ a, c.2 a ∈ c.1)) :
      List.Forall₂ (fun u v => ∀ F, coverCount F [u] ≤ coverCount F [v]) (xs.map ref) (xs.map raw) := by
    induction xs with
    | nil => exact List.Forall₂.nil
    | cons c xs ih =>
      apply List.Forall₂.cons
      · exact collisions_help c.1 ideal c.2 hi (hx c (by simp)).1 (hx c (by simp)).2
      · exact ih (fun u hu => hx u (by simp [hu]))
  have hsingle : ∀ c ∈ cols.map ref, HasSingletonCodes c := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
    exact singleton_codes_of_injective u.1 ideal hi (hS u hu).1
  have hb := factorial_lower (cols.map ref) need hsingle (by simpa using hlen)
  exact (by simpa using hb : cols.length.factorial ≤ coverCount need (cols.map ref)).trans
    (replace_columns (pairs cols hS) need)

/-- An average bound for the number of remaining labels suffices even when individual
    rows exhaust all available coordinates. -/
theorem affine_mean_cover {ι : Type*} (rows : Finset ι) (m : ι → ℕ) (value : ι → ℝ)
    (j : ℕ) {unit : ℝ} (hu : 0 ≤ unit) (hv : ∀ a ∈ rows, 0 ≤ value a)
    (lower : ∀ a ∈ rows, m a ≤ j → (2 : ℝ) ^ (j - m a) * unit ≤ value a) :
    (((j : ℝ) + 1) * rows.card - ∑ a ∈ rows, (m a : ℝ)) * unit ≤ ∑ a ∈ rows, value a := by
  calc
    _ = ∑ a ∈ rows, (((j : ℝ) + 1) - (m a : ℝ)) * unit := by
      rw [← sum_mul, sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      by_cases hm : m a ≤ j
      · have hn : j - m a + 1 ≤ 2 ^ (j - m a) := (j - m a).lt_two_pow_self
        have hc : ((j - m a : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (j - m a) := by exact_mod_cast hn
        rw [Nat.cast_sub hm] at hc
        exact (mul_le_mul_of_nonneg_right (by linarith : (j : ℝ) + 1 - m a ≤ 2 ^ (j - m a)) hu).trans
          (lower a ha hm)
      · have hn : (j : ℝ) + 1 ≤ m a := by exact_mod_cast (by omega : j + 1 ≤ m a)
        exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hu).trans (hv a ha)

/-- The two hard branches make independent choices at each of the small primes. -/
theorem tag_vertex_min {ι : Type*} (wheel : Finset ι) (a b : ι → ℝ) :
    ∃ choose : ι → Bool,
      (∑ i ∈ wheel, if choose i then a i else b i) = (∑ i ∈ wheel, min (a i) (b i)) ∧
      ∀ other : ι → Bool, (∑ i ∈ wheel, min (a i) (b i)) ≤
        ∑ i ∈ wheel, if other i then a i else b i := by
  classical
  refine ⟨fun i => decide (a i ≤ b i), ?_, ?_⟩
  · apply sum_congr rfl
    intro i _
    by_cases h : a i ≤ b i
    · simp [h]
    · simp [h, min_eq_right (le_of_lt (lt_of_not_ge h))]
  · intro other
    apply sum_le_sum
    intro i _
    split
    · exact min_le_left _ _
    · exact min_le_right _ _

#print axioms count_swap
#print axioms replace_columns
#print axioms collisions_help
#print axioms factorial_lower
#print axioms singleton_codes_of_injective
#print axioms actual_factorial_lower
#print axioms affine_mean_cover
#print axioms tag_vertex_min

end Chen39RightResidueCover
