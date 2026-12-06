import Chen39JointLongDivisors

namespace Chen39ExactDivisorFrontier

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- All three strict cuts in the original variables, at their exact endpoints. -/
theorem frontier {w p r d e h k : ℝ} (hw : w = d*h) (hp : p = r*e*k)
    (hr : 0 < r) (hh : 0 < h) (hk : 0 < k) (D Dw Ds : ℝ) :
    (D < r*e*d ∧ Dw < d ∧ Ds < e) ↔
    (D*(h*k) < w*p ∧ Dw*h < w ∧ Ds*(r*k) < p) := by
  have hprod : w*p = (r*e*d)*(h*k) := by rw [hw, hp]; ring
  have hright : p = e*(r*k) := by rw [hp]; ring
  rw [hprod, hw, hright, mul_lt_mul_iff_left₀ (mul_pos hh hk),
    mul_lt_mul_iff_left₀ hh, mul_lt_mul_iff_left₀ (mul_pos hr hk)]

theorem marker_weight {e k : ℝ} (he : 0 < e) (hk : 0 < k) (hs : 1 < e*k) :
    Real.log e / Real.log (e*k) = 1 - Real.log k / Real.log (e*k) := by
  apply (div_eq_iff (Real.log_pos hs).ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (Real.log_pos hs).ne', Real.log_mul he.ne' hk.ne']
  ring

/-- A level set of the marker weight is a prefix in the marker prime. -/
theorem marker_level {p r k z : ℝ} (hr : 0 < r) (hp : r < p) :
    z < 1 - Real.log k / Real.log (p/r) ↔
      Real.log k < (1-z)*Real.log (p/r) := by
  have hlog := Real.log_pos ((one_lt_div hr).mpr hp)
  constructor
  · intro h
    apply (div_lt_iff₀ hlog).mp
    linarith
  · intro h
    have h' := (div_lt_iff₀ hlog).mpr h
    linarith

theorem marker_weight_antitone {p r₁ r₂ k : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ < p) (hk : 1 ≤ k) :
    1 - Real.log k / Real.log (p/r₂) ≤ 1 - Real.log k / Real.log (p/r₁) := by
  have hr₂pos := lt_of_lt_of_le hr₁ hr
  have hs₂ := (one_lt_div hr₂pos).mpr hr₂
  have hp := lt_trans hr₂pos hr₂
  have hs : p/r₂ ≤ p/r₁ := div_le_div_of_nonneg_left hp.le hr₁ hr
  have ht := Real.log_le_log (lt_trans zero_lt_one hs₂) hs
  have hu := div_le_div_of_nonneg_left (Real.log_nonneg hk) (Real.log_pos hs₂) ht
  linarith

theorem all_markers_in_prefix {r R k Ds p : ℝ} (hr : r ≤ R) (hk : 0 ≤ k)
    (hDs : 0 ≤ Ds) (h : Ds*(R*k) < p) : Ds*(r*k) < p :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hk) hDs) h

theorem no_marker_in_prefix {r R k Ds p : ℝ} (hr : R ≤ r) (hk : 0 ≤ k)
    (hDs : 0 ≤ Ds) (h : p ≤ Ds*(R*k)) : ¬Ds*(r*k) < p :=
  not_lt_of_ge (le_trans h (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hk) hDs))

/-- If the cofactor is a squarefree semiprime and its full divisor survives,
its truncated first Möbius moment counts the logarithms of the omitted primes. -/
theorem semiprime_suffix {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    {T : ℝ} (hT : T < (a:ℝ)*b) :
    (∑ e ∈ (a*b).divisors,
      if T < (e:ℝ) then (μ e:ℝ)*Real.log (e:ℝ) else 0) =
      (if (a:ℝ) ≤ T then Real.log (a:ℝ) else 0) +
      (if (b:ℝ) ≤ T then Real.log (b:ℝ) else 0) := by
  let f (e : ℕ) : ℝ := if T < (e:ℝ) then (μ e:ℝ)*Real.log (e:ℝ) else 0
  have hc := (Nat.coprime_primes ha hb).mpr hab
  have hsplit : (∑ e ∈ (a*b).divisors, f e) =
      ∑ u ∈ a.divisors, ∑ v ∈ b.divisors, f (u*v) := by
    calc
      _ = ∑ z ∈ (a.divisors ×ˢ b.divisors).attach, f (z.val.1*z.val.2) := by
        rw [hc.divisors_mul, Finset.sum_map]
        rfl
      _ = ∑ z ∈ a.divisors ×ˢ b.divisors, f (z.1*z.2) :=
        Finset.sum_attach _ (fun z : ℕ × ℕ => f (z.1*z.2))
      _ = _ := Finset.sum_product _ _ _
  have haa : 1 ∉ ({a} : Finset ℕ) := by simpa using ha.ne_one.symm
  have hbb : 1 ∉ ({b} : Finset ℕ) := by simpa using hb.ne_one.symm
  change (∑ e ∈ (a*b).divisors, f e) = _
  rw [hsplit, ha.divisors, hb.divisors]
  simp only [Finset.sum_insert haa, Finset.sum_insert hbb, Finset.sum_singleton,
    one_mul, mul_one, f, Nat.cast_one, Real.log_one, mul_zero, ite_self,
    Nat.cast_mul, hT, ite_true, isMultiplicative_moebius.map_mul_of_coprime hc,
    moebius_apply_prime ha, moebius_apply_prime hb]
  rw [Real.log_mul (by exact_mod_cast ha.ne_zero) (by exact_mod_cast hb.ne_zero)]
  push_cast
  by_cases haT : T < (a:ℝ) <;> by_cases hbT : T < (b:ℝ) <;>
    simp [haT, hbT, not_le.mpr, le_of_not_gt]

/-- With all prime factors above z, every divisor between 2 and z² is prime. -/
theorem primes_in_short_divisors {s T : ℕ} {z : ℝ} (hz : 0 ≤ z) (hT : (T:ℝ) ≤ z^2)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ s → z < (q:ℝ)) {e : ℕ}
    (hes : e ∣ s) (he : 2 ≤ e) (heT : e ≤ T) : e.Prime := by
  by_contra hn
  have hq := hrough e.minFac (Nat.minFac_prime (by omega))
    ((Nat.minFac_dvd e).trans hes)
  have hsq := mul_self_lt_mul_self hz hq
  have hupper : (e.minFac:ℝ)^2 ≤ (e:ℝ) := by
    exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < e) hn
  have het : (e:ℝ) ≤ T := by exact_mod_cast heT
  nlinarith

/-- Each short prime divisor contributes its logarithm to the whole signed
suffix on a rough squarefree composite row. -/
theorem rough_composite_suffix {s T : ℕ} (hs : Squarefree s) (hn : ¬s.Prime)
    {z : ℝ} (hz : 0 ≤ z) (hT : (T:ℝ) ≤ z^2)
    (hrough : ∀ q : ℕ, q.Prime → q ∣ s → z < (q:ℝ)) :
    Chen39JointLongDivisors.tailSum s T (fun d => (μ d:ℝ)*Real.log (d:ℝ)) =
      ∑ a ∈ s.primeFactors, if a ≤ T then Real.log (a:ℝ) else 0 := by
  have hzero : vonMangoldt s = 0 := vonMangoldt_eq_zero_iff.mpr
    (fun h => hn (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩))
  have htotal : (∑ d ∈ s.divisors, (μ d:ℝ)*Real.log (d:ℝ)) = 0 := by
    simpa only [ArithmeticFunction.log_apply, hzero, neg_zero] using
      (sum_moebius_mul_log_eq (n := s))
  have hhead : Chen39JointLongDivisors.headSum s T (fun d => (μ d:ℝ)*Real.log (d:ℝ)) =
      -(∑ a ∈ s.primeFactors, if a ≤ T then Real.log (a:ℝ) else 0) := by
    rw [Chen39JointLongDivisors.headSum, Nat.primeFactors_eq_to_filter_divisors_prime,
      Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases heT : e ≤ T
    · by_cases heone : e = 1
      · simp [heone]
      · have hpos := Nat.pos_of_mem_divisors he
        have hp := primes_in_short_divisors hz hT hrough (Nat.dvd_of_mem_divisors he)
          (by omega) heT
        simp [heT, hp, moebius_apply_prime hp]
    · simp [heT]
  have hsum := Chen39JointLongDivisors.split_sum s T (fun d => (μ d:ℝ)*Real.log (d:ℝ))
  rw [htotal, hhead] at hsum
  linarith

theorem inclusive_complement_cap {w p r e d h k M : ℝ} (hw : w = d*h) (hp : p = r*e*k)
    (hr : 0 < r) (he : 0 < e) (hd : 0 < d) :
    h*k ≤ M ↔ w*p ≤ M*(r*e*d) := by
  have hprod : w*p = (h*k)*(r*e*d) := by rw [hw, hp]; ring
  rw [hprod, mul_le_mul_iff_left₀ (mul_pos (mul_pos hr he) hd)]

/-- The physical windows and the wheel already exclude a common prime w. -/
theorem prime_coprime_to_center {X p w v : ℕ} (hX : 48 < X) (hwp : 5*w = p+2)
    (hp₁ : X < 2*p) (hp₂ : p ≤ X) (hv₁ : 5*X < 6*v) (hv₂ : 8*v ≤ 7*X)
    (hv : v.Coprime 210) (hw : w.Prime) : w.Coprime v := by
  apply hw.coprime_iff_not_dvd.mpr
  rintro ⟨k, rfl⟩
  have hlow : w*4 < w*k := by omega
  have hhigh : w*k < w*9 := by omega
  have hk₁ : 4 < k := lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left w h)) hlow
  have hk₂ : k < 9 := lt_of_not_ge fun h => (not_lt_of_ge (Nat.mul_le_mul_left w h)) hhigh
  have hc := hv.coprime_dvd_left (Nat.dvd_mul_left k w)
  interval_cases k <;> norm_num [Nat.Coprime, Nat.gcd] at hc

#print axioms frontier
#print axioms marker_weight
#print axioms marker_level
#print axioms marker_weight_antitone
#print axioms all_markers_in_prefix
#print axioms no_marker_in_prefix
#print axioms semiprime_suffix
#print axioms primes_in_short_divisors
#print axioms rough_composite_suffix
#print axioms inclusive_complement_cap
#print axioms prime_coprime_to_center

end Chen39ExactDivisorFrontier
