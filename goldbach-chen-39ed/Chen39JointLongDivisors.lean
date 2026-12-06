import Chen39QuadraticMobius

namespace Chen39JointLongDivisors

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem complementary_mobius {w d : ℕ} (hs : Squarefree w) (hd : d ∣ w) :
    (μ w : ℝ) * (μ d : ℝ) = (μ (w/d) : ℝ) := by
  have he : w/d*d = w := Nat.div_mul_cancel hd
  have hds : Squarefree (w/d*d) := (congrArg (fun n : ℕ => Squarefree n) he).mpr hs
  have hc : (w/d).Coprime d := Nat.coprime_of_squarefree_mul hds
  have hm : μ w = μ (w/d)*μ d := (congrArg (fun n : ℕ => μ n) he.symm).trans
    (isMultiplicative_moebius.map_mul_of_coprime hc)
  have hr : (μ w : ℝ) = (μ (w/d) : ℝ)*(μ d : ℝ) := by exact_mod_cast hm
  have hsq : (μ d : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hd)
  rw [hr, mul_assoc, ← sq, hsq, mul_one]

noncomputable def leftTerm (w d : ℕ) : ℝ :=
  (μ w : ℝ)^2 * ((μ d : ℝ)*Real.log (d : ℝ)^2) / Real.log (w : ℝ)^2

noncomputable def rightTerm (s e : ℕ) : ℝ :=
  -((μ e : ℝ)*Real.log (e : ℝ)) / Real.log (s : ℝ)

theorem left_sum (w : ℕ) :
    (∑ d ∈ w.divisors, leftTerm w d) = (μ w : ℝ)*Chen39QuadraticMobius.divisorWeight w := by
  by_cases hs : Squarefree w
  · have hsq : (μ w : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    simp only [leftTerm, hsq, one_mul, ← Finset.sum_div, Chen39QuadraticMobius.divisorWeight,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    calc
      _ = ∑ d ∈ w.divisors, (μ (w/d) : ℝ)*Real.log ((w/d : ℕ) : ℝ)^2 :=
        (Nat.sum_div_divisors w (fun n : ℕ => (μ n : ℝ)*Real.log (n : ℝ)^2)).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← mul_assoc, complementary_mobius hs (Nat.dvd_of_mem_divisors hd)]
  · simp [leftTerm, moebius_eq_zero_of_not_squarefree hs]

theorem right_sum (s : ℕ) :
    (∑ e ∈ s.divisors, rightTerm s e) = vonMangoldt s / Real.log (s : ℝ) := by
  have h : (∑ e ∈ s.divisors, (μ e : ℝ)*Real.log (e : ℝ)) = -vonMangoldt s := by
    simpa only [ArithmeticFunction.log_apply] using (sum_moebius_mul_log_eq (n := s))
  simp only [rightTerm, ← Finset.sum_div, Finset.sum_neg_distrib, h, neg_neg]

noncomputable def headSum (n cut : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ n.divisors, if d ≤ cut then f d else 0

noncomputable def tailSum (n cut : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ n.divisors, if cut < d then f d else 0

theorem split_sum (n cut : ℕ) (f : ℕ → ℝ) :
    headSum n cut f + tailSum n cut f = ∑ d ∈ n.divisors, f d := by
  rw [headSum, tailSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d ≤ cut <;> simp [h, show cut < d ↔ ¬d ≤ cut by omega]

/-- Both one-sided short sums include the common short rectangle. -/
theorem joint_split (w s leftCut rightCut : ℕ) :
    (μ w : ℝ)*Chen39QuadraticMobius.divisorWeight w*(vonMangoldt s / Real.log (s : ℝ)) -
          tailSum w leftCut (leftTerm w) * tailSum s rightCut (rightTerm s) =
      headSum w leftCut (leftTerm w) * (vonMangoldt s / Real.log (s : ℝ)) +
      ((μ w : ℝ)*Chen39QuadraticMobius.divisorWeight w) * headSum s rightCut (rightTerm s) -
      headSum w leftCut (leftTerm w) * headSum s rightCut (rightTerm s) := by
  rw [← left_sum, ← right_sum, ← split_sum w leftCut, ← split_sum s rightCut]
  ring

theorem complementary_product {r d e h k X lower : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hx : 0 ≤ X) (hw : d*h ≤ X) (hp : r*(e*k) ≤ X)
    (hlarge : lower ≤ r*d*e) : lower*(h*k) ≤ X^2 := by
  calc
    _ ≤ (r*d*e)*(h*k) := mul_le_mul_of_nonneg_right hlarge (mul_nonneg hh hk)
    _ = (r*(e*k))*(d*h) := by ring
    _ ≤ X*(d*h) := mul_le_mul_of_nonneg_right hp (mul_nonneg hd hh)
    _ ≤ X*X := mul_le_mul_of_nonneg_left hw hx
    _ = X^2 := by ring

theorem complementary_pair {w s d e : ℕ} (hd : d ∣ w) (he : e ∣ s) :
    (μ w : ℝ)^2*(μ s : ℝ)^2*(μ d : ℝ)*(μ e : ℝ) =
      (μ w : ℝ)*(μ s : ℝ)*(μ (w/d) : ℝ)*(μ (s/e) : ℝ) := by
  by_cases hw : Squarefree w
  · by_cases hs : Squarefree s
    · rw [← complementary_mobius hw hd, ← complementary_mobius hs he]
      ring
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · simp [moebius_eq_zero_of_not_squarefree hw]

theorem recover_left_divisor {w p h k d : ℕ} (hw : w = h*d) (hc : w.Coprime p)
    (hk : k ∣ p) : (h*k).gcd w = h := by
  have dd : d ∣ w := ⟨h, by rw [hw, Nat.mul_comm h d]⟩
  have hkd := (hc.symm.coprime_dvd_left hk).coprime_dvd_right dd
  rw [hw, Nat.gcd_mul_left, hkd.gcd_eq_one, Nat.mul_one]

theorem product_sign {w p r s h k : ℕ} (hp : p = r*s) (hr : r.Prime) (hrs : r.Coprime s)
    (hc : w.Coprime p) (hh : h ∣ w) (hk : k ∣ p) :
    μ (w*p)*μ (h*k) = -(μ w*μ s*μ h*μ k) := by
  have hhk := (hc.coprime_dvd_left hh).coprime_dvd_right hk
  rw [isMultiplicative_moebius.map_mul_of_coprime hc,
    isMultiplicative_moebius.map_mul_of_coprime hhk, hp,
    isMultiplicative_moebius.map_mul_of_coprime hrs, moebius_apply_prime hr]
  ring

#print axioms complementary_mobius
#print axioms left_sum
#print axioms right_sum
#print axioms split_sum
#print axioms joint_split
#print axioms complementary_product
#print axioms complementary_pair
#print axioms recover_left_divisor
#print axioms product_sign

end Chen39JointLongDivisors
