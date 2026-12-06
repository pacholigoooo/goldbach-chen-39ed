import Mathlib

namespace Chen39SecondCenterTests

/-- After division by `j * (j + 1)` for positive `j`, this bounds a hit from below. -/
theorem integral_tag_cost (j k : ℤ) :
    2 * j * k - k * (k - 1) ≤ if k = 0 then 0 else j * (j + 1) := by
  by_cases hk : k = 0
  · simp [hk]
  simp only [hk, ↓reduceIte]
  by_cases h : k ≤ j
  · have hp : 0 ≤ (j - k) * (j - k + 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · have hp : 0 ≤ (k - j) * (k - j - 1) := mul_nonneg (by omega) (by omega)
    nlinarith

theorem mark_floor {c w : ℝ} (hc : c ≤ 1) (hw : 0 ≤ w) :
    c ≤ w + c * max (1 - w) 0 := by
  rcases le_total w 1 with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hc)]
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
    exact hc.trans h

/-- A zero prime mass works in any finite collection of angular bins with these costs. -/
theorem semiprime_test {ι : Type*} (s : Finset ι) (m w b : ι → ℝ) {c F : ℝ}
    (hc : c ≤ 1) (hm : ∀ i ∈ s, 0 ≤ m i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hF : F ≤ c * ∑ i ∈ s, m i) :
    F - (∑ i ∈ s, m i * w i) - c * (∑ i ∈ s, m i * (max (1 - w i) 0 - b i)) ≤
      c * ∑ i ∈ s, m i * b i := by
  have hsum := Finset.sum_le_sum (s := s) (fun i hi => calc
    c * m i = m i * c := mul_comm ..
    _ ≤ m i * (w i + c * max (1 - w i) 0) :=
      mul_le_mul_of_nonneg_left (mark_floor hc (hw i hi)) (hm i hi)
    _ = m i * w i + c * (m i * (max (1 - w i) 0 - b i)) + c * (m i * b i) := by ring)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

#print axioms integral_tag_cost
#print axioms mark_floor
#print axioms semiprime_test

end Chen39SecondCenterTests
