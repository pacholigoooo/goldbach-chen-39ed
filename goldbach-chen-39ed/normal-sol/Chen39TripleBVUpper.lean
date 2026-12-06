import Chen39TripleBVAssembly

/-! The signed row remainder in the upper majorant of the reverse sieve. -/

namespace Chen39TripleBVUpper

open Finset
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleBVAssembly (switchStockWeight)
open Chen39TripleBVCompression (SieveRow rowCondition)
open scoped Classical

private theorem switchStockWeight_nonneg (X Z Y t : ℕ) : 0 ≤ switchStockWeight X Z Y t := by
  rw [switchStockWeight]
  exact div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by norm_num)

private theorem sum_upper_of_signed_remainder {α β : Type*} (I : Finset α) (Rows : Finset β)
    (stock : α → ℝ) (hs : ∀ t ∈ I, 0 ≤ stock t) (hit : β → α → Prop)
    (weight principal : β → ℝ) (keep : α → Prop) [DecidablePred keep] {err : ℝ}
    (hMajorant : ∀ t ∈ I,
      (if keep t then (1 : ℝ) else 0) ≤
        ∑ R ∈ Rows, if hit R t then weight R else 0)
    (hErr : |∑ R ∈ Rows, weight R *
      ((∑ t ∈ I with hit R t, stock t) - principal R)| ≤ err) :
    (∑ t ∈ I with keep t, stock t) ≤
      (∑ R ∈ Rows, weight R * principal R) + err := by
  let remainder := ∑ R ∈ Rows, weight R *
    ((∑ t ∈ I with hit R t, stock t) - principal R)
  have hErr' : remainder ≤ err := (le_abs_self remainder).trans hErr
  calc
    _ = ∑ t ∈ I, (if keep t then (1 : ℝ) else 0) * stock t := by
      change (∑ t ∈ I.filter keep, stock t) = _
      rw [sum_filter]
      simp only [ite_mul, one_mul, zero_mul]
    _ ≤ ∑ t ∈ I, (∑ R ∈ Rows, if hit R t then weight R else 0) * stock t :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hMajorant t ht) (hs t ht)
    _ = ∑ R ∈ Rows, weight R * (∑ t ∈ I with hit R t, stock t) := by
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro R _
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases ht : hit R t <;> simp [ht]
    _ = (∑ R ∈ Rows, weight R * principal R) + remainder := by
      dsimp only [remainder]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro R _
      ring
    _ ≤ _ := add_le_add le_rfl hErr'

theorem stock_upper_of_signed_remainder {X Z Y n : ℕ} (Rows : Finset SieveRow)
    (weight principal : SieveRow → ℝ) (keep : ℕ → Prop) [DecidablePred keep] {err : ℝ}
    (hMajorant : ∀ t ∈ Ioc (lowerShift X) (upperShift X),
      (if keep t then (1 : ℝ) else 0) ≤
        ∑ R ∈ Rows, if rowCondition n R t then weight R else 0)
    (hErr : |∑ R ∈ Rows, weight R *
      ((∑ t ∈ Ioc (lowerShift X) (upperShift X) with rowCondition n R t,
        switchStockWeight X Z Y t) - principal R)| ≤ err) :
    (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep t, switchStockWeight X Z Y t) ≤
      (∑ R ∈ Rows, weight R * principal R) + err :=
  sum_upper_of_signed_remainder (Ioc (lowerShift X) (upperShift X)) Rows
    (switchStockWeight X Z Y) (fun t _ => switchStockWeight_nonneg X Z Y t)
    (rowCondition n) weight principal keep hMajorant hErr

#print axioms stock_upper_of_signed_remainder

end Chen39TripleBVUpper
