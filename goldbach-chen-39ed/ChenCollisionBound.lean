import ChenZeroTransfer
import GoldbachCircleToolkit.PolynomialMomentBarrierKit

/-!
# A finite collision bound for genuine shared Chen representations

The collision inequality is from Crescent12138's Apache-2.0 circle toolkit,
revision 79efb8015892a4e3e3447f5b40eb5a2d42e492ca.
-/

namespace ChenCollisionBound

noncomputable section

open Finset ChenSquareSample ChenZeroTransfer GoldbachCircleToolkit
open scoped Classical

def pairs (N : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range (N + 1)) ×ˢ (range (N + 1))).filter
    (fun z => z.1 + z.2 ∈ S ∧ IsChen z.1 ∧ IsChen z.2 ∧ IsChen (z.2 + 6))

def total (z : ℕ × ℕ) : ℕ := z.1 + z.2

theorem image_eq_hits {N : ℕ} {S : Finset ℕ} (hS : ∀ n ∈ S, n ≤ N) :
    (pairs N S).image total = S.filter Shared := by
  ext n
  constructor
  · intro hn
    obtain ⟨⟨p,q⟩, hPair, hSum⟩ := mem_image.mp hn
    obtain ⟨_, hTarget, hp, hq, hSix⟩ := mem_filter.mp hPair
    change p + q = n at hSum
    subst n
    exact mem_filter.mpr ⟨hTarget, p, mem_range.mpr (by omega), hp, by simpa using And.intro hq hSix⟩
  · intro hn
    obtain ⟨hnS, p, hpRange, hp, hq, hSix⟩ := mem_filter.mp hn
    have hpLe := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hsum : p + (n - p) = n := Nat.add_sub_of_le hpLe
    have hnN := hS n hnS
    refine mem_image.mpr ⟨(p, n-p), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by omega), mem_range.mpr (by dsimp; omega)⟩, ?_, hp, hq, hSix⟩, hsum⟩
    simpa only [hsum] using hnS

def collisions (N : ℕ) (S : Finset ℕ) : ℕ := collisionCount (pairs N S) total

def deficit (N : ℕ) (S : Finset ℕ) : ℝ :=
  (S.card : ℝ) - ((pairs N S).card : ℝ) ^ 2 / (collisions N S : ℝ)

/-- The zero-denominator case also holds: then there are no witness pairs. -/
theorem missing_le_deficit {N : ℕ} {S : Finset ℕ} (hS : ∀ n ∈ S, n ≤ N) :
    ((S.filter (fun n => ¬ Shared n)).card : ℝ) ≤ deficit N S := by
  have hCol := collisionCount_ge_sq_div_image (pairs N S) total
  rw [image_eq_hits hS] at hCol
  change ((pairs N S).card : ℝ) ^ 2 ≤ ((S.filter Shared).card : ℝ) * (collisions N S : ℝ) at hCol
  have hCard : ((S.filter Shared).card : ℝ) + ((S.filter (fun n => ¬ Shared n)).card : ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) Shared
  unfold deficit
  by_cases hZero : collisions N S = 0
  · simp only [hZero, Nat.cast_zero, div_zero, sub_zero]
    exact_mod_cast card_filter_le S (fun n => ¬ Shared n)
  · have hpos : (0 : ℝ) < collisions N S := by exact_mod_cast Nat.pos_of_ne_zero hZero
    linarith only [hCard, (div_le_iff₀ hpos).mpr hCol]

/-- The computable bounds may be summed after stratification by any modulus. -/
theorem frozen_failures_le_residue_deficits (X d : ℕ) (hd : 0 < d) :
    ((failures X).card : ℝ) ≤ ∑ r ∈ range d,
      deficit (2 * X) ((window X).filter (fun n => n % d = r)) := by
  have hMap : (failures X : Set ℕ).MapsTo (fun n => n % d) (range d) :=
    fun n _ => mem_range.mpr (Nat.mod_lt n hd)
  have hpart : ((failures X).card : ℝ) =
      ∑ r ∈ range d, (((failures X).filter (fun n => n % d = r)).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hMap
  rw [hpart]
  apply sum_le_sum
  intro r _
  let S := (window X).filter (fun n => n % d = r)
  have hEq : (failures X).filter (fun n => n % d = r) = S.filter (fun n => ¬ Shared n) := by
    ext n
    simp only [S, failures, window, mem_filter]
    tauto
  rw [hEq]
  apply missing_le_deficit
  intro n hn
  exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2

/-- Number of genuine first summands for a target in the frozen statement. -/
def multiplicity (n : ℕ) : ℕ :=
  ((range (n + 1)).filter (fun p => IsChen p ∧ IsChen (n - p) ∧ IsChen (n - p + 6))).card

theorem multiplicity_pos_iff (n : ℕ) : 0 < multiplicity n ↔ Shared n := by
  simp [multiplicity, Finset.card_pos, Finset.Nonempty, Shared]

/-- A polynomial equal to one at zero bounds the number of failures using its
squared values on the multiplicities. A different polynomial may be chosen per residue. -/
theorem missing_le_polynomial_square (S : Finset ℕ) (P : ℕ → Polynomial ℝ)
    (hP : ∀ n ∈ S, (P n).eval 0 = 1) :
    ((S.filter (fun n => ¬ Shared n)).card : ℝ) ≤
      ∑ n ∈ S, ((P n).eval (multiplicity n : ℝ)) ^ 2 := by
  let F := S.filter (fun n => ¬ Shared n)
  have hsub : F ⊆ S := filter_subset .. 
  calc
    _ = ∑ n ∈ F, (1 : ℝ) := by simp [F]
    _ = ∑ n ∈ F, ((P n).eval (multiplicity n : ℝ)) ^ 2 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hnS, hfailed⟩ := mem_filter.mp hn
      have hzero : multiplicity n = 0 := Nat.eq_zero_of_not_pos (fun h => hfailed ((multiplicity_pos_iff n).mp h))
      simp [hzero, hP n hnS]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem frozen_failures_le_polynomial_square (X d : ℕ) (P : ℕ → Polynomial ℝ)
    (hP : ∀ r, (P r).eval 0 = 1) :
    ((failures X).card : ℝ) ≤ ∑ n ∈ window X, ((P (n % d)).eval (multiplicity n : ℝ)) ^ 2 := by
  have hF : failures X = (window X).filter (fun n => ¬ Shared n) := by
    ext n
    simp only [failures, window, mem_filter]
    tauto
  rw [hF]
  exact missing_le_polynomial_square _ (fun n => P (n % d)) (fun _ _ => hP _)

end
end ChenCollisionBound
