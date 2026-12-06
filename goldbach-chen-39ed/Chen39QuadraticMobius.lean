import Mathlib

namespace Chen39QuadraticMobius

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Inclusion-exclusion on the distinct prime logarithms of the input. -/
def squareDifferences : List ℝ → ℝ → ℝ
  | [], x => x ^ 2
  | a :: rest, x => squareDifferences rest x - squareDifferences rest (x - a)

theorem two_differences (a b x : ℝ) :
    squareDifferences [a, b] x = 2*a*b := by
  simp only [squareDifferences]
  ring

theorem vanishes_after_three (steps : List ℝ) (hl : 3 ≤ steps.length) (x : ℝ) :
    squareDifferences steps x = 0 := by
  induction steps generalizing x with
  | nil => simp at hl
  | cons a rest ih =>
    by_cases htwo : rest.length = 2
    · obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp htwo
      change squareDifferences [b,c] x - squareDifferences [b,c] (x-a) = 0
      rw [two_differences, two_differences, sub_self]
    · have hlen : 3 ≤ rest.length := by
        simp only [List.length_cons] at hl
        omega
      simp only [squareDifferences, ih hlen, sub_self]

noncomputable def generalizedWeight (w : ℕ) : ℝ :=
  squareDifferences (w.primeFactorsList.dedup.map fun (p : ℕ) => Real.log (p : ℝ))
    (Real.log (w : ℝ)) / (Real.log (w : ℝ)) ^ 2

theorem weight_prime {w : ℕ} (hp : w.Prime) : generalizedWeight w = 1 := by
  have hlog : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  simp [generalizedWeight, Nat.primeFactorsList_prime hp, squareDifferences, hlog.ne']

/-- Across the full integer window the spin times the second logarithmic
difference is exactly the prime indicator times two. -/
theorem prime_selector {w : ℕ} (hw : 1 < w) :
    ((μ w : ℝ)^2 - (μ w : ℝ)) * generalizedWeight w = if w.Prime then 2 else 0 := by
  by_cases hp : w.Prime
  · rw [ite_eq_left hp, weight_prime hp, moebius_apply_prime hp]
    norm_num
  rw [ite_eq_right hp]
  by_cases hs : Squarefree w
  · by_cases htwo : cardFactors w = 2
    · rw [moebius_apply_of_squarefree hs, htwo]
      norm_num
    · have hpos := cardFactors_pos_iff_one_lt.mpr hw
      have hone : cardFactors w ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
      have hlen : 3 ≤ w.primeFactorsList.length := by
        change 3 ≤ cardFactors w
        omega
      have hz : generalizedWeight w = 0 := by
        unfold generalizedWeight
        rw [List.dedup_eq_self.mpr hs.nodup_primeFactorsList, vanishes_after_three]
        · simp
        · simpa using hlen
      rw [hz, mul_zero]
  · rw [moebius_eq_zero_of_not_squarefree hs]
    simp

/-- The quadratic moment with the actual squarefree center; coprimality
is needed only when the left integer itself is a prime. -/
theorem center_selector {w v : ℕ} (hw : 1 < w) (hv : Squarefree v)
    (hc : w.Prime → w.Coprime v) :
    generalizedWeight w * ((μ (w*v) : ℝ) - (μ v : ℝ) * (μ (w*v) : ℝ)^2)
      = if w.Prime then -2*(μ v : ℝ) else 0 := by
  by_cases hc' : w.Coprime v
  · have hm := isMultiplicative_moebius.map_mul_of_coprime hc'
    have hsq : (μ v : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hv
    rw [hm, Int.cast_mul]
    calc
      _ = -(μ v : ℝ) * (((μ w : ℝ)^2 - (μ w : ℝ))*generalizedWeight w) := by
        rw [mul_pow, hsq, mul_one]
        ring
      _ = _ := by rw [prime_selector hw]; split <;> ring
  · have hnp : ¬ w.Prime := fun h => hc' (hc h)
    have hs : ¬ Squarefree (w*v) := fun h => hc' (Nat.coprime_of_squarefree_mul h)
    simp [moebius_eq_zero_of_not_squarefree hs, hnp]

/-- The divisor moment before putting x equal to log n. -/
noncomputable def divisorMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (μ d : ℝ) * (x - Real.log (d : ℝ))^2

theorem divisorMoment_prime_mul {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) (x : ℝ) :
    divisorMoment (p*m) x = divisorMoment m x - divisorMoment m (x - Real.log (p : ℝ)) := by
  let f (d : ℕ) : ℝ := (μ d : ℝ) * (x - Real.log (d : ℝ))^2
  have flat : (∑ d ∈ (p*m).divisors, f d) =
      ∑ a ∈ p.divisors, ∑ d ∈ m.divisors, f (a*d) := by
    calc
      _ = ∑ z ∈ (p.divisors ×ˢ m.divisors).attach, f (z.val.1*z.val.2) := by
        rw [hc.divisors_mul, Finset.sum_map]
        rfl
      _ = ∑ z ∈ p.divisors ×ˢ m.divisors, f (z.1*z.2) :=
        Finset.sum_attach _ (fun z : ℕ × ℕ => f (z.1*z.2))
      _ = _ := Finset.sum_product _ _ _
  have hneg : (∑ d ∈ m.divisors, f (p*d)) = -divisorMoment m (x-Real.log (p : ℝ)) := by
    rw [divisorMoment, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hcd := hc.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
    have hdpos := Nat.pos_of_mem_divisors hd
    dsimp [f]
    rw [isMultiplicative_moebius.map_mul_of_coprime hcd, moebius_apply_prime hp,
      Int.cast_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hp.ne_zero)
        (by exact_mod_cast hdpos.ne')]
    push_cast
    ring
  have hpone : 1 ∉ ({p} : Finset ℕ) := by simpa using hp.ne_one.symm
  rw [hp.divisors, Finset.sum_insert hpone, Finset.sum_singleton] at flat
  simp only [one_mul] at flat
  change (∑ d ∈ (p*m).divisors, f d) = _
  rw [flat, hneg]
  rfl

theorem divisorMoment_factor_list (steps : List ℕ) (hn : steps.Nodup)
    (hp : ∀ q ∈ steps, q.Prime) (x : ℝ) :
    divisorMoment steps.prod x = squareDifferences (steps.map fun (p : ℕ) => Real.log (p : ℝ)) x := by
  induction steps generalizing x with
  | nil => simp [divisorMoment, squareDifferences]
  | cons p rest ih =>
    have hprime : p.Prime := hp _ List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.Prime := fun q h => hp q (List.mem_cons_of_mem _ h)
    have hnd := List.nodup_cons.mp hn
    have hcop : p.Coprime rest.prod := Nat.coprime_list_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes hprime (hrest q h)).mpr (fun heq => hnd.1 (heq ▸ h))
    rw [List.prod_cons, divisorMoment_prime_mul hprime hcop, List.map_cons, squareDifferences,
      ih hnd.2 hrest, ih hnd.2 hrest]

theorem divisorMoment_at_log {w : ℕ} (hw : 0 < w) :
    divisorMoment w (Real.log (w : ℝ)) =
      ∑ d ∈ w.divisors, (μ d : ℝ) * Real.log ((w/d : ℕ) : ℝ)^2 := by
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hqpos := Nat.div_pos (Nat.le_of_dvd hw hdiv) hdpos
  have heq : (w : ℝ) = ((w/d : ℕ) : ℝ)*(d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  have hlog := (congrArg Real.log heq).trans
    (Real.log_mul (by exact_mod_cast hqpos.ne') (by exact_mod_cast hdpos.ne'))
  rw [hlog, add_sub_cancel_right]

/-- The normalized convolution of the actual Möbius function and log squared. -/
noncomputable def divisorWeight (w : ℕ) : ℝ :=
  (∑ d ∈ w.divisors, (μ d : ℝ) * Real.log ((w/d : ℕ) : ℝ)^2) / Real.log (w : ℝ)^2

theorem weight_on_squarefree {w : ℕ} (hs : Squarefree w) :
    divisorWeight w = generalizedWeight w := by
  unfold divisorWeight generalizedWeight
  rw [← divisorMoment_at_log (Nat.pos_of_ne_zero hs.ne_zero),
    List.dedup_eq_self.mpr hs.nodup_primeFactorsList]
  have h := divisorMoment_factor_list w.primeFactorsList hs.nodup_primeFactorsList
    (fun _ h => Nat.prime_of_mem_primeFactorsList h) (Real.log (w : ℝ))
  rw [Nat.prod_primeFactorsList hs.ne_zero] at h
  rw [h]

theorem quadratic_mobius_row {w v : ℕ} (hw : 1 < w) (hv : Squarefree v)
    (hc : w.Prime → w.Coprime v) :
    divisorWeight w * ((μ (w*v) : ℝ) - (μ v : ℝ) * (μ (w*v) : ℝ)^2)
      = if w.Prime then -2*(μ v : ℝ) else 0 := by
  by_cases hs : Squarefree w
  · rw [weight_on_squarefree hs]
    exact center_selector hw hv hc
  · have hbad : ¬ Squarefree (w*v) := fun h => hs (Nat.squarefree_mul_iff.mp h).2.1
    have hnp : ¬ w.Prime := fun h => hs h.squarefree
    simp [moebius_eq_zero_of_not_squarefree hbad, hnp]

theorem coprime_of_center_factors {w : ℕ} (hw : w.Prime) (factors : List ℕ)
    (hb : ∀ q ∈ factors, 0 < q ∧ q < w) : w.Coprime factors.prod := by
  refine Nat.coprime_list_prod_right_iff.mpr fun q hq => hw.coprime_iff_not_dvd.mpr ?_
  intro hd
  exact (not_le.mpr (hb q hq).2) (Nat.le_of_dvd (hb q hq).1 hd)

/-- Summation at the actual target, with completely arbitrary original
weights and hence also with any actual companion fiber. -/
theorem quadratic_at_target (n : ℕ) (points : Finset ℕ) (mass : ℕ → ℝ)
    (hw : ∀ w ∈ points, 1 < w) (hv : ∀ w ∈ points, Squarefree (n+2-5*w))
    (hc : ∀ w ∈ points, w.Prime → w.Coprime (n+2-5*w)) :
    (∑ w ∈ points, mass w * divisorWeight w *
      ((μ (w*(n+2-5*w)) : ℝ) - (μ (n+2-5*w) : ℝ) * (μ (w*(n+2-5*w)) : ℝ)^2)) =
      2 * ∑ w ∈ points, if w.Prime then -(μ (n+2-5*w) : ℝ) * mass w else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w h => ?_
  rw [mul_assoc, quadratic_mobius_row (hw w h) (hv w h) (hc w h)]
  by_cases hp : w.Prime
  · simp only [ite_eq_left hp]
    ring
  · simp [hp]

theorem collision_divisor {w v n l : ℕ} (hw : l ∣ w) (hv : l ∣ v)
    (hn : 5*w+v=n+2) : l ∣ n+2 := by
  rw [← hn]
  exact dvd_add (dvd_mul_of_dvd_right hw 5) hv

/-- After merging the possible marked primes into one divisor, the sum
of their logarithms pays for all choices of the mark. -/
theorem marked_log_bound (e : ℕ) (he : 0 < e) (tags : Finset ℕ)
    (ht : tags ⊆ e.primeFactors) (weight : ℕ → ℝ)
    (hb : ∀ p ∈ tags, |weight p| ≤ 1) :
    |∑ p ∈ tags, Real.log (p : ℝ) * weight p| ≤ Real.log (e : ℝ) := by
  have hprime : ∀ p ∈ e.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hlog : ∀ p ∈ e.primeFactors, 0 ≤ Real.log (p : ℝ) :=
    fun p hp => Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le)
  calc
    _ ≤ ∑ p ∈ tags, |Real.log (p : ℝ)*weight p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ tags, Real.log (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul, abs_of_nonneg (hlog p (ht hp))]
      simpa using mul_le_mul_of_nonneg_left (hb p hp) (hlog p (ht hp))
    _ ≤ ∑ p ∈ e.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun p hp _ => hlog p hp)
    _ = Real.log (∏ p ∈ e.primeFactors, (p : ℝ)) :=
      (Real.log_prod (fun p hp => by exact_mod_cast (hprime p hp).ne_zero)).symm
    _ ≤ Real.log (e : ℝ) := by
      apply Real.log_le_log
      · exact Finset.prod_pos fun p hp => by exact_mod_cast (hprime p hp).pos
      · rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd he (Nat.prod_primeFactors_dvd e)

theorem signed_tolerance {u plus minus : ℝ}
    (hc : (11:ℝ)/10 * minus ≤ plus) (hu : -(plus+minus)/25 ≤ u) :
    (2:ℝ)/525*(plus+minus) ≤ (u+plus-minus)/2 := by
  linarith

#print axioms two_differences
#print axioms vanishes_after_three
#print axioms weight_prime
#print axioms prime_selector
#print axioms center_selector
#print axioms divisorMoment_prime_mul
#print axioms divisorMoment_factor_list
#print axioms divisorMoment_at_log
#print axioms weight_on_squarefree
#print axioms quadratic_mobius_row
#print axioms coprime_of_center_factors
#print axioms quadratic_at_target
#print axioms collision_divisor
#print axioms marked_log_bound
#print axioms signed_tolerance

end Chen39QuadraticMobius
