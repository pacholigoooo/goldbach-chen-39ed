import Chen39QuadraticMobius

namespace Chen39SiftedParity

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The two local Ramanujan sums evaluated at an integer. -/
def primeFrame (p w : ℕ) : ℤ := (if p ∣ w then (p : ℤ) else 0) - 1

def squareFrame (p w : ℕ) : ℤ :=
  (if p^2 ∣ w then (p : ℤ)^2 else 0) - (if p ∣ w then (p : ℤ) else 0)

/-- Fourier inversion of a local density which is C on units, D on the
exact-valuation-one class and zero on multiples of the square. -/
theorem local_inversion (p w : ℕ) (C D : ℝ) :
    (p : ℝ)^2 * (if p ∣ w then (if p^2 ∣ w then 0 else D) else C) =
    p*(p-1 : ℝ)*C + (p-1 : ℝ)*D +
    (-(p : ℝ)*C + (p-1 : ℝ)*D) * primeFrame p w - D * squareFrame p w := by
  by_cases hp : p ∣ w
  · by_cases hs : p^2 ∣ w <;>
      simp [primeFrame, squareFrame, hp, hs] <;> ring
  · have hs : ¬p^2 ∣ w := fun h => hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h)
    simp [primeFrame, squareFrame, hp, hs]
    ring

/-- The linear prime frame agrees on the two rows, whereas the square
frame differs by p squared. -/
theorem square_separates {p u v : ℕ} (hu : p^2 ∣ u) (hv : p ∣ v) (hv' : ¬p^2 ∣ v) :
    primeFrame p u = primeFrame p v ∧
    squareFrame p u - squareFrame p v = (p : ℤ)^2 := by
  have hpu := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hu
  simp [primeFrame, squareFrame, hpu, hu, hv, hv']

theorem abs_moebius_square (w : ℕ) : |(μ w : ℝ)| = (μ w : ℝ)^2 := by
  by_cases h : μ w = 0
  · simp [h]
  rcases moebius_ne_zero_iff_eq_or.mp h with hp | hn
  · norm_num [hp]
  · norm_num [hn]

/-- This uses the actual divisor sum, including the nonsquarefree cases. -/
theorem unsigned_from_signed {w : ℕ} (hw : 1 < w) :
    |(μ w : ℝ)| * Chen39QuadraticMobius.divisorWeight w =
      (μ w : ℝ) * Chen39QuadraticMobius.divisorWeight w + (if w.Prime then 2 else 0) := by
  by_cases hs : Squarefree w
  · rw [abs_moebius_square, Chen39QuadraticMobius.weight_on_squarefree hs]
    linarith [Chen39QuadraticMobius.prime_selector hw]
  · have hn : ¬w.Prime := fun hp => hs hp.squarefree
    simp [hn, moebius_eq_zero_of_not_squarefree hs]

/-- The interval can be multiplied by a signed row. The absolute value
cost only has to be paid for the width of the interval. -/
theorem midpoint_cost {ι : Type*} (rows : Finset ι) (a lo hi q : ι → ℝ)
    (hl : ∀ i ∈ rows, lo i ≤ q i) (hu : ∀ i ∈ rows, q i ≤ hi i) :
    2 * |∑ i ∈ rows, a i * q i| ≤
      |∑ i ∈ rows, a i * hi i| + |∑ i ∈ rows, a i * lo i| +
        ∑ i ∈ rows, |a i| * (hi i - lo i) := by
  have pieces : 2 * (∑ i ∈ rows, a i*q i) =
      (∑ i ∈ rows, a i*hi i) + (∑ i ∈ rows, a i*lo i) +
      ∑ i ∈ rows, a i*(2*q i-hi i-lo i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrow : ∀ i ∈ rows, |a i*(2*q i-hi i-lo i)| ≤ |a i| * (hi i-lo i) := by
    intro i hi'
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hl i hi'], by linarith [hu i hi']⟩
  calc
    _ = |2 * (∑ i ∈ rows, a i*q i)| := by rw [abs_mul]; norm_num
    _ ≤ |(∑ i ∈ rows, a i*hi i) + (∑ i ∈ rows, a i*lo i)| +
        |∑ i ∈ rows, a i*(2*q i-hi i-lo i)| := by rw [pieces]; apply abs_add_le
    _ ≤ _ := add_le_add (abs_add_le ..)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow))

/-- On the same target the surviving composite rows complement the
prime rows exactly, including the sign of each chosen right weight. -/
theorem rough_partition (rows : Finset ℕ) (weight : ℕ → ℝ) (rough : ℕ → Prop)
    [DecidablePred rough] (hprime : ∀ w ∈ rows, (5*w-2).Prime → rough (5*w-2)) :
    (∑ w ∈ rows, if rough (5*w-2) then weight w else 0) =
      (∑ w ∈ rows, if (5*w-2).Prime then weight w else 0) +
      ∑ w ∈ rows, if rough (5*w-2) ∧ ¬(5*w-2).Prime then weight w else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hp : (5*w-2).Prime
  · simp [hp, hprime w hw hp]
  · simp [hp]

theorem four_factor_incidence {ι : Type*} (s : Finset ι) (weight : ι → ℝ) :
    (∑ t ∈ s.powersetCard 4, ∑ i ∈ t, weight i) =
      ((s.card - 1).choose 3 : ℝ) * ∑ i ∈ s, weight i := by
  classical
  have member (i : ι) (hi : i ∈ s) :
      ((s.powersetCard 4).filter fun t => i ∈ t).card = (s.card - 1).choose 3 := by
    simpa using Finset.card_filter_powersetCard_subset {i} s 4 (by simpa) (by simp)
  calc
    _ = ∑ t ∈ s.powersetCard 4, ∑ i ∈ s, if i ∈ t then weight i else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_filter]
      have heq : s.filter (fun i => i ∈ t) = t := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun h => ⟨(Finset.mem_powersetCard.mp ht).1 h, h⟩⟩
      rw [heq]
    _ = ∑ i ∈ s, ∑ t ∈ s.powersetCard 4, if i ∈ t then weight i else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_filter]
      simp [member i hi, nsmul_eq_mul]

theorem four_marker_lower {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    (cap : ℝ) (h : ∑ i ∈ s, weight i ≤ 1) :
    (s.card.choose 4 : ℝ) * cap - ((s.card - 1).choose 3 : ℝ) ≤
      ∑ t ∈ s.powersetCard 4, max 0 (cap - ∑ i ∈ t, weight i) := by
  calc
    _ ≤ (s.card.choose 4 : ℝ) * cap -
        ((s.card - 1).choose 3 : ℝ) * ∑ i ∈ s, weight i := by
      gcongr
      exact mul_le_of_le_one_right (by positivity) h
    _ = ∑ t ∈ s.powersetCard 4, (cap - ∑ i ∈ t, weight i) := by
      rw [Finset.sum_sub_distrib, four_factor_incidence]
      simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_right _ _

theorem certified_coefficients :
    (65/10000 : ℝ) < (45/1000)*(14655/100000) ∧
    (3/1000 : ℝ) < (21/1000)*(14655/100000) ∧
    (63/10000 : ℝ) < (43/1000)*(14655/100000) ∧
    (45/10000 : ℝ) < (31/1000)*(14655/100000) := by norm_num

theorem composite_surplus {vp vm q delta err : ℝ}
    (hv : 11*vm ≤ 10*vp) (hq : q ≤ (vp+vm)/500)
    (h : vp-vm-q - (45/1000)*(vp+vm) - err ≤ 2*delta) :
    (13/42000)*(vp+vm) - err/2 ≤ delta := by linarith

theorem twelve_factor_surplus {vp vm q delta err : ℝ}
    (hv : 11*vm ≤ 10*vp) (hq : q ≤ (4/1000)*(vp+vm))
    (h : vp-vm-q - (43/1000)*(vp+vm) - err ≤ 2*delta) :
    (13/42000)*(vp+vm) - err/2 ≤ delta := by linarith

theorem reciprocal_simplex {ι : Type*} (s : Finset ι) [DecidableEq ι]
    (x : ι → ℝ) (hn : ∀ i ∈ s, x i ≠ 0) (hs : ∑ i ∈ s, x i = 1) :
    (∑ i ∈ s, 1 / ∏ j ∈ s.erase i, x j) = 1 / ∏ i ∈ s, x i := by
  have ht : ∏ i ∈ s, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  calc
    _ = ∑ i ∈ s, x i / ∏ j ∈ s, x j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have he : ∏ j ∈ s.erase i, x j ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj => hn j (Finset.mem_of_mem_erase hj)
      apply (div_eq_div_iff he ht).mpr
      rw [one_mul, Finset.mul_prod_erase _ _ hi]
    _ = _ := by rw [← Finset.sum_div, hs]

theorem eight_factor_surplus {vp vm q delta err : ℝ}
    (hv : 11*vm ≤ 10*vp) (hq : q ≤ (16/1000)*(vp+vm))
    (h : vp-vm-q - (31/1000)*(vp+vm) - err ≤ 2*delta) :
    (13/42000)*(vp+vm) - err/2 ≤ delta := by linarith

theorem six_factor_surplus {vp vm q delta err : ℝ}
    (hn : 0 ≤ vm) (hv : 112*vm ≤ 100*vp) (hq : q ≤ (3/1000)*(vp+vm))
    (h : (1-7738/146550)*vp - (1+7728/146550)*vm - q - err ≤ 2*delta) :
    (4/10000)*(vp+vm) - err/2 ≤ delta := by linarith

end Chen39SiftedParity
