import Mathlib.Tactic.Primality.Lucas

/-!
Pratt certificates for the four entries of the fixed pattern
1000000123691 + {0, 2, 6, 8}. Each row records a number, a Lucas
witness and the complete factorization of the number minus one.
-/

namespace ChenTrillionPair

open Mathlib.Tactic.Primality (lucasCheck prime_of_lucasCheck)

private abbrev Row := ℕ × ℕ × List (ℕ × ℕ)

private def rows : List Row :=
  [ (3, 2, [(2, 1)])
  , (5, 2, [(2, 2)])
  , (7, 3, [(2, 1), (3, 1)])
  , (11, 2, [(2, 1), (5, 1)])
  , (13, 2, [(2, 2), (3, 1)])
  , (17, 3, [(2, 4)])
  , (19, 2, [(2, 1), (3, 2)])
  , (29, 2, [(2, 2), (7, 1)])
  , (37, 2, [(2, 2), (3, 2)])
  , (43, 3, [(2, 1), (3, 1), (7, 1)])
  , (59, 2, [(2, 1), (29, 1)])
  , (71, 7, [(2, 1), (5, 1), (7, 1)])
  , (101, 2, [(2, 2), (5, 2)])
  , (163, 2, [(2, 1), (3, 4)])
  , (197, 2, [(2, 2), (7, 2)])
  , (233, 3, [(2, 3), (29, 1)])
  , (467, 2, [(2, 1), (233, 1)])
  , (607, 3, [(2, 1), (3, 1), (101, 1)])
  , (709, 2, [(2, 2), (3, 1), (59, 1)])
  , (2699, 2, [(2, 1), (19, 1), (71, 1)])
  , (5399, 7, [(2, 1), (2699, 1)])
  , (88651, 3, [(2, 1), (3, 2), (5, 2), (197, 1)])
  , (94693, 5, [(2, 2), (3, 1), (13, 1), (607, 1)])
  , (187441, 13, [(2, 4), (3, 1), (5, 1), (11, 1), (71, 1)])
  , (1124647, 3, [(2, 1), (3, 1), (187441, 1)])
  , (166666687283, 2, [(2, 1), (163, 1), (5399, 1), (94693, 1)])
  , (1000000123691, 2, [(2, 1), (5, 1), (37, 1), (43, 1), (709, 1), (88651, 1)])
  , (1000000123693, 2, [(2, 2), (3, 1), (163, 1), (5399, 1), (94693, 1)])
  , (1000000123697, 3, [(2, 4), (7, 1), (17, 1), (467, 1), (1124647, 1)])
  , (1000000123699, 2, [(2, 1), (3, 1), (166666687283, 1)]) ]

private def check (row : Row) : Bool :=
  lucasCheck row.1 row.2.1 row.2.2 &&
    row.2.2.all (fun f =>
      decide (f.1 < row.1) && (f.1 == 2 || rows.any (fun child => child.1 == f.1)))

private theorem rows_checked : rows.all check = true := by decide +kernel

private theorem prime_of_row (p : ℕ) :
    ∀ row ∈ rows, row.1 = p → p.Prime := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro row hrow hvalue
    have h := List.all_eq_true.mp rows_checked row hrow
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨hLucas, hFactors⟩ := h
    rw [← hvalue]
    refine prime_of_lucasCheck ?_ hLucas
    intro f hf
    have hFactor := List.all_eq_true.mp hFactors f hf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hFactor
    obtain ⟨hLess, hChild⟩ := hFactor
    have hlt : f.1 < p := by simpa only [hvalue] using (of_decide_eq_true hLess)
    rcases hChild with htwo | hsome
    · simpa only [beq_iff_eq.mp htwo] using Nat.prime_two
    · obtain ⟨child, hmem, heq⟩ := List.any_eq_true.mp hsome
      exact ih f.1 hlt child hmem (beq_iff_eq.mp heq)

private theorem prime_of_node (p : ℕ) (h : (rows.any (fun row => row.1 == p)) = true) :
    p.Prime := by
  obtain ⟨row, hrow, heq⟩ := List.any_eq_true.mp h
  exact prime_of_row p row hrow (beq_iff_eq.mp heq)

theorem four_primes :
    Nat.Prime 1000000123691 ∧ Nat.Prime 1000000123693 ∧
      Nat.Prime 1000000123697 ∧ Nat.Prime 1000000123699 :=
  ⟨prime_of_node 1000000123691 (by decide),
    prime_of_node 1000000123693 (by decide),
    prime_of_node 1000000123697 (by decide),
    prime_of_node 1000000123699 (by decide)⟩

end ChenTrillionPair
