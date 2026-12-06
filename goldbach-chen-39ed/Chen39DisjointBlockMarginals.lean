import Mathlib

open MeasureTheory
open scoped BigOperators Interval

namespace Chen39DisjointBlockMarginals

/-- After summing the coordinates in a block of size m+1, its reciprocal
    Cauchy weight has this integral. -/
theorem radial_integral (m : ℕ) (v : ℝ) :
    (∫ s in v..1, s ^ m / (m.factorial : ℝ)) =
      (1 - v ^ (m+1)) / ((m+1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
  push_cast
  simp only [one_pow, div_div]

/-- The sum of the pointwise Cauchy weights is bounded for any collection of
    disjoint blocks, each of size at least two. -/
theorem radial_budget {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (k : ι → ℕ) {s : ℝ} (hs : 0 < s)
    (hu : ∀ i, 0 ≤ u i) (hsum : ∑ i, u i ≤ s) :
    ∑ i, (u i / s) ^ (k i + 1) ≤ 1 := by
  calc
    _ ≤ ∑ i, u i / s := by
      apply Finset.sum_le_sum
      intro i _
      have hlow : 0 ≤ u i / s := div_nonneg (hu i) hs.le
      have hui : u i ≤ ∑ j, u j :=
        Finset.single_le_sum (f := u) (fun j _ => hu j) (Finset.mem_univ i)
      have hhigh : u i / s ≤ 1 := (div_le_one hs).2 (hui.trans hsum)
      rw [pow_succ]
      exact mul_le_of_le_one_left hlow (pow_le_one₀ hlow hhigh)
    _ ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hs).2 hsum

/-- The local squared integrals can be assembled on a common measure space.
    In the application j is d! times the marginal and w the radial weight. -/
theorem sum_marginals {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} (j : ι → ℝ) (w : ι → α → ℝ) (f : α → ℝ)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hw : ∀ i, Integrable (fun x => w i x * f x ^ 2) μ)
    (hbudget : ∀ x, ∑ i, w i x ≤ 1)
    (hmarg : ∀ i, j i ≤ ∫ x, w i x * f x ^ 2 ∂μ) :
    ∑ i, j i ≤ ∫ x, f x ^ 2 ∂μ := by
  classical
  calc
    _ ≤ ∑ i, ∫ x, w i x * f x ^ 2 ∂μ := Finset.sum_le_sum (fun i _ => hmarg i)
    _ = ∫ x, ∑ i, w i x * f x ^ 2 ∂μ :=
      (integral_finsetSum Finset.univ (fun i _ => hw i)).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hw i)) hf
      intro x
      change (∑ i, w i x * f x^2) ≤ f x^2
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (hbudget x)

/-- Cauchy on one fibre, with signed functions. The factorisation is chosen
    by the caller and does not assume positivity of the sieve kernel. -/
theorem fibre_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  let a := ∫ x, f x ^ 2 ∂μ
  let b := ∫ x, g x ^ 2 ∂μ
  let c := ∫ x, f x * g x ∂μ
  have hb : 0 ≤ b := integral_nonneg (fun x => sq_nonneg _)
  have hq (u v : ℝ) : 0 ≤ u ^ 2 * a + (2 * u * v) * c + v ^ 2 * b := by
    have hpoint (x : α) :
        0 ≤ u^2 * f x^2 + (2*u*v) * (f x*g x) + v^2*g x^2 := by
      nlinarith only [sq_nonneg (u*f x+v*g x)]
    have hz := integral_nonneg (μ := μ) hpoint
    have hfirst : Integrable (fun x => u^2 * f x^2) μ := hf.const_mul _
    have hmid : Integrable (fun x => (2*u*v) * (f x*g x)) μ := hfg.const_mul _
    have hlast : Integrable (fun x => v^2 * g x^2) μ := hg.const_mul _
    have hpair : Integrable (fun x => u^2 * f x^2 + (2*u*v) * (f x*g x)) μ :=
      hfirst.add hmid
    rw [integral_add hpair hlast, integral_add hfirst hmid] at hz
    simpa only [integral_const_mul] using hz
  change c^2 ≤ a*b
  by_cases hb0 : b = 0
  · by_cases hc0 : c = 0
    · simp [hb0, hc0]
    · have h := hq 1 (-(a+1)/(2*c))
      have he : 2 * 1 * (-(a+1)/(2*c)) * c = -(a+1) := by
        field_simp [hc0]
      rw [he, hb0] at h
      linarith
  · have h := hq b (-c)
    have hprod : 0 ≤ b * (a*b - c^2) := by nlinarith only [h]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod (lt_of_le_of_ne hb (Ne.symm hb0)))

#print axioms radial_integral
#print axioms radial_budget
#print axioms sum_marginals
#print axioms fibre_cauchy

end Chen39DisjointBlockMarginals
