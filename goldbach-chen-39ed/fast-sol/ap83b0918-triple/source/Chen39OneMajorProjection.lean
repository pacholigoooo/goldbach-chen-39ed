import Chen39SharedCoreFourier

namespace Chen39OneMajorProjection

open Finset MeasureTheory Chen39ModFiveAP83
open GoldbachFourthMoment (phase)
open scoped Classical ComplexConjugate
noncomputable section

open private GoldbachWindow.phase_conj from Conjectures.Goldbach.FrontierGrhMediumZones

def projectedWeight (A : Set ℝ) (f : ℝ → ℂ) (u : ℕ) : ℂ :=
  lagCoefficient (A.indicator f) (u : ℤ)

theorem projected_cross {A : Set ℝ} {f : ℝ → ℂ} (N : ℕ) (d : ℕ → ℂ)
    (hf : IntervalIntegrable (A.indicator f) volume (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, A.indicator f x * conj (GoldbachWindow.poly N d x)) =
      ∑ u ∈ range N, conj (d u) * projectedWeight A f u := by
  let term (u : ℕ) (x : ℝ) :=
    conj (d u) * (phase (-(u : ℝ) * x) * A.indicator f x)
  have hsum (x : ℝ) :
      A.indicator f x * conj (GoldbachWindow.poly N d x) =
        ∑ u ∈ range N, term u x := by
    simp only [GoldbachWindow.poly, map_sum, mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [map_mul, GoldbachWindow.phase_conj, term]
    rw [show -((u : ℝ) * x) = -(u : ℝ) * x by ring]
    ring
  have hint (u : ℕ) : IntervalIntegrable (term u) volume (0 : ℝ) 1 := by
    have hphase : Continuous (fun x : ℝ => phase (-(u : ℝ) * x)) := by
      unfold phase
      fun_prop
    exact (hf.continuousOn_mul hphase.continuousOn).const_mul _
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum (fun u _ => hint u)]
  apply sum_congr rfl
  intro u _
  rw [show term u = (fun x => conj (d u) * (phase (-(u : ℝ) * x) * A.indicator f x))
    from rfl, intervalIntegral.integral_const_mul, projectedWeight, lag_coefficient_integral]
  simp

def stripIntegral (A : Set ℝ) (N : ℕ) (a b c : ℕ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, A.indicator (fun t => ∫ y in (0 : ℝ)..1,
    GoldbachWindow.poly N b t *
      (GoldbachWindow.poly N c y * conj (GoldbachWindow.poly N a (t+y)))) x

/-- A full transverse strip retains the product of the two actual coefficients
at the same index, even for a general measurable mask in the distinguished frequency. -/
theorem strip_projects_same_index {A : Set ℝ} (hA : MeasurableSet A)
    (N : ℕ) (a b c : ℕ → ℂ) :
    stripIntegral A N a b c =
      ∑ u ∈ range N, (c u * conj (a u)) *
        projectedWeight A (GoldbachWindow.poly N b) u := by
  have hb : Continuous (GoldbachWindow.poly N b) := by
    unfold GoldbachWindow.poly phase
    fun_prop
  have hInt : IntervalIntegrable (A.indicator (GoldbachWindow.poly N b)) volume (0 : ℝ) 1 := by
    have h := hb.intervalIntegrable (μ := volume) (0 : ℝ) 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
    exact h.indicator hA
  unfold stripIntegral
  simp_rw [triple_poly_inner N a b c]
  have hmask (x : ℝ) :
      A.indicator (fun t => GoldbachWindow.poly N b t *
        conj (GoldbachWindow.poly N (fun k => a k * conj (c k)) t)) x =
      A.indicator (GoldbachWindow.poly N b) x *
        conj (GoldbachWindow.poly N (fun k => a k * conj (c k)) x) := by
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  simp_rw [hmask]
  rw [projected_cross N (fun k => a k * conj (c k)) hInt]
  apply sum_congr rfl
  intro u _
  simp only [map_mul, starRingEnd_apply, star_star]
  ring

theorem strip_zero_of_missing_pair {A : Set ℝ} (hA : MeasurableSet A)
    (N : ℕ) (a b c : ℕ → ℂ)
    (h : ∀ u ∈ range N, a u = 0 ∨ c u = 0) :
    stripIntegral A N a b c = 0 := by
  rw [strip_projects_same_index hA]
  apply sum_eq_zero
  intro u hu
  rcases h u hu with ha | hc
  · simp [ha]
  · simp [hc]

/-- A signed projection of positive mass and a second moment estimate
force an actual support count, even when the projection kernel has both signs. -/
theorem support_count_of_signed_moment (S : Finset ℕ) (b w : ℕ → ℝ)
    {M B K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hb : ∀ u ∈ S, 0 ≤ b u) (hB : ∀ u ∈ S, b u ≤ B)
    (hmass : M ≤ ∑ u ∈ S, b u * w u)
    (hmoment : (∑ u ∈ S, b u * (w u)^2) ≤ K) :
    M^2 ≤ B * K * ((S.filter fun u => 0 < b u).card : ℝ) := by
  have hbNonneg : 0 ≤ ∑ u ∈ S, b u := sum_nonneg hb
  have hsum : (∑ u ∈ S, b u) ≤ ((S.filter fun u => 0 < b u).card : ℝ) * B := by
    calc
      _ = ∑ u ∈ S.filter (fun u => 0 < b u), b u := by
        rw [sum_filter]
        apply sum_congr rfl
        intro u hu
        by_cases hp : 0 < b u
        · simp [hp]
        · simp [le_antisymm (le_of_not_gt hp) (hb u hu)]
      _ ≤ _ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun u hu => hB u (mem_filter.mp hu).1
  let v (u : ℕ) := Real.sqrt (b u)
  have hv (u : ℕ) (hu : u ∈ S) : (v u)^2 = b u := Real.sq_sqrt (hb u hu)
  have h1 : (∑ u ∈ S, v u * (v u * w u)) = ∑ u ∈ S, b u * w u := by
    apply sum_congr rfl
    intro u hu
    rw [← hv u hu]
    ring
  have h2 : (∑ u ∈ S, (v u)^2) = ∑ u ∈ S, b u :=
    sum_congr rfl hv
  have h3 : (∑ u ∈ S, (v u * w u)^2) = ∑ u ∈ S, b u * (w u)^2 := by
    apply sum_congr rfl
    intro u hu
    rw [mul_pow, hv u hu]
  have hC := sum_mul_sq_le_sq_mul_sq S v (fun u => v u * w u)
  rw [h1, h2, h3] at hC
  calc
    M^2 ≤ (∑ u ∈ S, b u * w u)^2 := pow_le_pow_left₀ hM hmass _
    _ ≤ (∑ u ∈ S, b u) * (∑ u ∈ S, b u * (w u)^2) := hC
    _ ≤ (∑ u ∈ S, b u) * K := mul_le_mul_of_nonneg_left hmoment hbNonneg
    _ ≤ ((S.filter fun u => 0 < b u).card : ℝ) * B * K :=
      mul_le_mul_of_nonneg_right hsum hK
    _ = _ := by ring

/-- The product form of the normalized squarefree Ramanujan kernel. -/
def squarefreeKernel (A Q t : ℕ) : ℚ :=
  ∑ q ∈ (Icc 1 Q).filter (fun q => q.Coprime A ∧ Squarefree q),
    ∏ p ∈ q.primeFactors, if p ∣ t then (-1 : ℚ) else 1 / ((p : ℚ) - 1)

/-- A finite cutoff can give negative kernel weight to a physical true pair. -/
theorem actual_pair_negative_small_cutoff :
    (75 : ℕ) ∈ Ioc (uLower 427) (uUpper 427) ∧
    (5 * 75 - 8 : ℕ).Prime ∧ (5 * 75 - 2 : ℕ).Prime ∧
    squarefreeKernel 1 6 75 = -1 := by
  have hS2 : Squarefree (2 : ℕ) := (Nat.prime_iff.mp (by norm_num)).squarefree
  have hS3 : Squarefree (3 : ℕ) := (Nat.prime_iff.mp (by norm_num)).squarefree
  have hS4 : ¬Squarefree (4 : ℕ) := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp h 2 (by norm_num)) (by decide)
  have hS5 : Squarefree (5 : ℕ) := (Nat.prime_iff.mp (by norm_num)).squarefree
  have hS6 : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨hS2, hS3⟩
  have hSmall : (Icc (1 : ℕ) 6).filter (fun q => q.Coprime 1 ∧ Squarefree q) =
      {1, 2, 3, 5, 6} := by
    ext q
    by_cases hq : q ≤ 6
    · interval_cases q <;> norm_num [hS2, hS3, hS4, hS5, hS6]
    · simp [hq, show q ≠ 1 by omega, show q ≠ 2 by omega,
        show q ≠ 3 by omega, show q ≠ 5 by omega, show q ≠ 6 by omega]
  have h2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors (by norm_num)
  have h3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
  have h5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    change (2 * 3 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide) (by decide), h2, h3]
    ext q
    simp
  refine ⟨by norm_num [uLower, uUpper, mem_Ioc], by norm_num, by norm_num, ?_⟩
  rw [squarefreeKernel, hSmall]
  norm_num [h2, h3, h5, h6, sum_insert, prod_insert]

#print axioms strip_projects_same_index
#print axioms strip_zero_of_missing_pair
#print axioms support_count_of_signed_moment
#print axioms actual_pair_negative_small_cutoff

end
end Chen39OneMajorProjection
