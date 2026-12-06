import Mathlib

namespace Chen39ExcludedPrimeBand

/-- Distinct actual prime factors in the half-open band. -/
def markedFactors (p lo hi : ℕ) : Finset ℕ :=
  p.primeFactors.filter fun r => lo < r ∧ r ≤ hi

def noHit (j : ℕ) : ℝ := if j = 0 then 1 else 0

def quadratic (j : ℕ) : ℝ := 1 - (j : ℝ) + (j.choose 2 : ℝ)

theorem prime_survives {p lo hi : ℕ} (hp : p.Prime) (h : hi < p) :
    noHit (markedFactors p lo hi).card = 1 := by
  simp [noHit, markedFactors, hp.primeFactors, Nat.not_le_of_lt h]

theorem factor_removes_row {p r lo hi : ℕ} (hp : p ≠ 0) (hr : r.Prime)
    (hd : r ∣ p) (hl : lo < r) (hh : r ≤ hi) :
    noHit (markedFactors p lo hi).card = 0 := by
  have hm : r ∈ markedFactors p lo hi :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hd, hp⟩, hl, hh⟩
  simp [noHit, (Finset.card_pos.mpr ⟨r, hm⟩).ne']

theorem positive_count_remainder (j : ℕ) :
    quadratic (j+1) - noHit (j+1) = (j.choose 2 : ℝ) := by
  have hc : (j+1).choose 2 = j + j.choose 2 := by
    simpa using Nat.choose_succ_succ j 1
  simp [quadratic, noHit, hc]

theorem remainder_bounds (j : ℕ) :
    0 ≤ quadratic j - noHit j ∧ quadratic j - noHit j ≤ (j.choose 3 : ℝ) := by
  cases j with
  | zero => norm_num [quadratic, noHit]
  | succ j =>
    rw [positive_count_remainder]
    constructor
    · positivity
    · have hc : (j+1).choose 3 = j.choose 2 + j.choose 3 := Nat.choose_succ_succ j 2
      exact_mod_cast (show j.choose 2 ≤ (j+1).choose 3 by rw [hc]; omega)

/-- Each side of the error is charged to just one nonnegative component. -/
theorem signed_remainder (j : ℕ) (prime two : ℝ) (hp : 0 ≤ prime) (ht : 0 ≤ two) :
    -two * (j.choose 3 : ℝ) ≤ (two-prime)*(noHit j-quadratic j) ∧
    (two-prime)*(noHit j-quadratic j) ≤ prime * (j.choose 3 : ℝ) := by
  obtain ⟨h0, h1⟩ := remainder_bounds j
  have hp0 := mul_nonneg hp h0
  have ht0 := mul_nonneg ht h0
  have hp1 := mul_le_mul_of_nonneg_left h1 hp
  have ht1 := mul_le_mul_of_nonneg_left h1 ht
  constructor <;> nlinarith only [hp0, ht0, hp1, ht1]

theorem selected_rows {ι : Type*} (s : Finset ι) (j : ι → ℕ)
    (weight prime two : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ weight i)
    (hp : ∀ i ∈ s, 0 ≤ prime i) (ht : ∀ i ∈ s, 0 ≤ two i) :
    (∑ i ∈ s, weight i * (-two i * ((j i).choose 3 : ℝ))) ≤
        ∑ i ∈ s, weight i * ((two i-prime i)*(noHit (j i)-quadratic (j i))) ∧
    (∑ i ∈ s, weight i * ((two i-prime i)*(noHit (j i)-quadratic (j i)))) ≤
        ∑ i ∈ s, weight i * (prime i * ((j i).choose 3 : ℝ)) := by
  constructor
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (signed_remainder _ _ _ (hp i hi) (ht i hi)).1 (hw i hi)
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (signed_remainder _ _ _ (hp i hi) (ht i hi)).2 (hw i hi)

/-- A failed fit in both bins contradicts the prefix bound. -/
theorem mark_fits {first second used weight level : ℝ}
    (capacity : level < first+second+used) (hbound : used+2*weight ≤ level) :
    weight ≤ first ∨ weight ≤ second := by
  by_contra! h
  linarith

theorem level_margins :
    (4*(110/1000 : ℝ) < 499/1000) ∧
    2*(110/1000 : ℝ)+2*(71/1000) < 499/1000 ∧
    2*(104/1000 : ℝ)+2*(85/1000) < 499/1000 := by norm_num

theorem seven_factor_margin {vp vm q delta err : ℝ}
    (hv : 11*vm ≤ 10*vp) (hn : 0 ≤ vp+vm) (hq : q ≤ (15/1000)*(vp+vm))
    (h : vp-vm-(448/14655)*(vp+vm)-q-err ≤ 2*delta) :
    (vp+vm)/1000-err/2 ≤ delta := by linarith

theorem six_factor_margin {vp vm q delta err : ℝ}
    (hv : 115*vm ≤ 100*vp) (hn : 0 ≤ vp+vm) (hq : q ≤ (3/1000)*(vp+vm))
    (h : vp-vm-(947/14655)*(vp+vm)-q-err ≤ 2*delta) :
    (vp+vm)/1000-err/2 ≤ delta := by linarith

#print axioms prime_survives
#print axioms factor_removes_row
#print axioms positive_count_remainder
#print axioms remainder_bounds
#print axioms signed_remainder
#print axioms selected_rows
#print axioms mark_fits
#print axioms level_margins
#print axioms seven_factor_margin
#print axioms six_factor_margin

end Chen39ExcludedPrimeBand
