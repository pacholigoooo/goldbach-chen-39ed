import Mathlib

namespace Chen39GapSixPathLaw

def hit (b : Bool) : ℤ := if b then 1 else 0

/-- Four observations in order. The last may concern the right endpoint alone. -/
theorem path_debit (a b c d : Bool) :
    hit a + hit b + hit c + hit d - 1 -
        (hit a * hit c + hit a * hit d + hit b * hit d) ≤
      hit a * hit b + hit b * hit c + hit c * hit d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The same inequality on the three surviving sites in the hard congruence class. -/
theorem three_debit (a b c : Bool) :
    hit a + hit b + hit c - 1 - hit a * hit c ≤ hit a * hit b + hit b * hit c := by
  cases a <;> cases b <;> cases c <;> decide

def edge (a b c d : Bool) : Bool := (a && b) || (b && c) || (c && d)

/-- The six linear expressions whose maximum is the four-site certificate. -/
def pathForm (a b c d : Bool) : Fin 6 → ℤ :=
  let x := hit a
  let y := hit b
  let z := hit c
  let t := hit d
  ![0, y+z+t-1-y*t, x+y+z-1-x*z, x+y+z+t-1-x*z-x*t-y*t,
    x*z+x*t-x, x*t+y*t-t]

theorem each_debit (a b c d : Bool) (j : Fin 6) :
    pathForm a b c d j ≤ hit (edge a b c d) := by
  fin_cases j <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem weighted_debit {α : Type*} (s : Finset α) (w : α → ℝ)
    (a b c d : α → Bool) (j : Fin 6) (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * (pathForm (a x) (b x) (c x) (d x) j : ℝ)) ≤
    ∑ x ∈ s, w x * (hit (edge (a x) (b x) (c x) (d x)) : ℝ) := by
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  exact_mod_cast each_debit (a x) (b x) (c x) (d x) j

/-- In cell 00, the two kinds first use separate slots and overlap only when forced. -/
theorem free_cell {x y cap : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ cap) :
    (x-min x cap) + (y-min y cap) + max 0 (min x cap + min y cap - cap) =
      max 0 (x+y-cap) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- A four-site path cannot have independent non-neighbours of common density above 1/3
    while each adjacent pair is empty. The inequalities come from the first two sites
    and from the four-site debit, respectively. -/
theorem third_is_sharp {r : ℝ} (hhalf : 2 * r ≤ 1)
    (hnone : 4 * r - 1 - 3 * r ^ 2 ≤ 0) : r ≤ 1 / 3 := by
  by_contra! h
  have hprod : 0 < (1-r)*(3*r-1) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Nine equally likely sets of vertex indices. A repeated set has repeated mass. -/
def outcomes : List (Finset (Fin 4)) :=
  [{0, 2}, {0, 3}, {1, 3}, {0}, {1}, {1}, {2}, {2}, {3}]

def hits (s : Finset (Fin 4)) : ℕ := (outcomes.filter (fun a => decide (s ⊆ a))).length

theorem nine_outcomes :
    hits ∅ = 9 ∧ (∀ i : Fin 4, hits {i} = 3) ∧
    hits {0, 1} = 0 ∧ hits {1, 2} = 0 ∧ hits {2, 3} = 0 ∧
    hits {0, 2} = 1 ∧ hits {0, 3} = 1 ∧ hits {1, 3} = 1 := by
  decide

#print axioms path_debit
#print axioms three_debit
#print axioms weighted_debit
#print axioms free_cell
#print axioms third_is_sharp
#print axioms nine_outcomes

end Chen39GapSixPathLaw
