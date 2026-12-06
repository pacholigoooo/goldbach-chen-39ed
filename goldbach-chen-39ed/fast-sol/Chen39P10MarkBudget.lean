import Mathlib

/-!
# A finite comparison for nonnegative divisor labels on the 39ed eleven-factor layer

The cover theorem applies to a model stock of geometrically permitted factor sets.
It does not give a lower bound on the actual eleven-factor Chen stock.
-/

namespace Chen39P10MarkBudget

open Finset
open scoped BigOperators

/-- Double counting with product measures bounds the mass a nonnegative
geometric cover can certify for a given total label cost. -/
theorem geometric_cover_budget {ι : Type*} [DecidableEq ι]
    (primes : Finset ι) (boxes : Finset (Finset ι)) (v : ι → ℝ)
    (w : Finset ι → ℝ) (K : ℝ)
    (hPrimes : ∀ T ∈ boxes, T ⊆ primes)
    (hv : ∀ p ∈ primes, 0 ≤ v p)
    (hw : ∀ R ∈ primes.powerset, 0 ≤ w R)
    (hCover : ∀ T ∈ boxes, 1 ≤ ∑ R ∈ T.powerset, w R)
    (hCap : ∀ R ∈ primes.powerset,
      (∑ T ∈ boxes with R ⊆ T, ∏ p ∈ T \ R, v p) ≤ K) :
    (∑ T ∈ boxes, ∏ p ∈ T, v p) ≤
      K * ∑ R ∈ primes.powerset, w R * ∏ p ∈ R, v p := by
  let mass (T : Finset ι) : ℝ := ∏ p ∈ T, v p
  let rest (R T : Finset ι) : ℝ := if R ⊆ T then mass (T \ R) else 0
  have hMass (T : Finset ι) (hT : T ⊆ primes) : 0 ≤ mass T :=
    prod_nonneg fun p hp => hv p (hT hp)
  have hEq (T : Finset ι) (hT : T ∈ boxes) :
      mass T * (∑ R ∈ T.powerset, w R) =
        ∑ R ∈ primes.powerset, (w R * mass R) * rest R T := by
    have hFilter : (primes.powerset.filter fun R => R ⊆ T) = T.powerset := by
      ext R
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (hPrimes T hT), h⟩⟩
    simp only [rest, mul_ite, mul_zero]
    rw [← sum_filter, hFilter, mul_sum]
    apply sum_congr rfl
    intro R hR
    have hRT := mem_powerset.mp hR
    have hProd : mass (T \ R) * mass R = mass T := Finset.prod_sdiff hRT
    rw [← hProd]
    ring
  have hRest (R : Finset ι) (hR : R ∈ primes.powerset) :
      (∑ T ∈ boxes, rest R T) ≤ K := by
    simp only [rest, ← sum_filter]
    exact hCap R hR
  change (∑ T ∈ boxes, mass T) ≤ K * ∑ R ∈ primes.powerset, w R * mass R
  calc
    (∑ T ∈ boxes, mass T) ≤ ∑ T ∈ boxes, mass T * (∑ R ∈ T.powerset, w R) := by
      apply sum_le_sum
      intro T hT
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hCover T hT) (hMass T (hPrimes T hT))
    _ = ∑ T ∈ boxes, ∑ R ∈ primes.powerset, (w R * mass R) * rest R T :=
      sum_congr rfl hEq
    _ = ∑ R ∈ primes.powerset, (w R * mass R) * (∑ T ∈ boxes, rest R T) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ K * ∑ R ∈ primes.powerset, w R * mass R := by
      rw [mul_sum]
      apply sum_le_sum
      intro R hR
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hRest R hR)
        (mul_nonneg (hw R hR) (hMass R (mem_powerset.mp hR)))

/-- Extension masses for ten marked coordinates are bounded by 9/2 if
the total mass of one coordinate is at most three. -/
theorem extension_mass_constant (j : ℕ) (hj : j ≤ 10) :
    (3 : ℚ) ^ j / (j.factorial : ℚ) ≤ 9 / 2 := by
  interval_cases j <;> norm_num [Nat.factorial]

theorem test_box_moment_constants :
    let a : ℚ := 501 / 100000
    let b : ℚ := 1 / 10
    let m : ℚ := 33 / 250
    let v : ℚ := 67 / 10000
    3 / 20 + m < 10 * (b - a) / 3 ∧
      10 * (b - a) / (299 / 100) + m < 9 / 20 ∧
      10 * ((b ^ 2 - a ^ 2) / (2 * (299 / 100)) - ((b - a) / 3) ^ 2) < v ∧
      61 / 100 < 1 - v / m ^ 2 := by
  norm_num

theorem direct_model_budget_constants :
    let C : ℚ := (61 / 100) * (299 / 100) ^ 10 / (Nat.factorial 10 : ℚ) / (9 / 2)
    let d : ℚ := (19 / 40 - 1 / 10 ^ 12) * (1 / 40)
    let a : ℚ := 500009 / 100000000
    1 / 250 < (19 / 10) * C ∧
      13 / 5000 < (1249 / 1000) * C ∧
      19 / 10 < d / (16 * a * (1 / 13)) ∧
      1249 / 1000 < d / ((19 / 10) * a) := by
  norm_num [Nat.factorial]

theorem remaining_switched_model_constants :
    let nearMin : ℚ := (11 * 10 / (Nat.factorial 10 : ℚ)) * (18 / 10 ^ 6) * 6 ^ 9
    let b : ℚ := 1 / 22
    let balanced : ℚ := (1 / 2) ^ 10 /
      ((Nat.factorial 11 : ℚ) * (Nat.factorial 10 : ℚ) * b ^ 10 * (b + 1 / 2))
    562 / 1000 < 57 / 100 - (144 / 100000 + 24 / 100000 + nearMin + balanced) ∧
      (528 / 10000 : ℚ) < (94 / 1000) * (562 / 1000) := by
  norm_num [Nat.factorial]

theorem rough_p10_sieve_levels :
    (7 / 22 : ℚ) < 3 / 13 + 5 / 42 ∧
      (1 / 2 : ℚ) < 200 / 629 + 1 / 13 + 2 / 11 := by
  norm_num

theorem shape_band_budget :
    let extra : ℚ := (26 / 10) * (1065 / 1000) ^ 9 / (Nat.factorial 9 : ℚ) +
      3 * (1224 / 1000) ^ 10 / (Nat.factorial 10 : ℚ)
    extra < 19 / 10 ^ 6 ∧
      (1 / 4000 : ℚ) < 8 / 5000 - (8 / 100000 + 1 / 2000 + 2 / 100000 + 73 / 100000) -
        19 / 10 ^ 6 := by
  norm_num [Nat.factorial]

/-- The true right-end factors used by the two extra cuts. -/
noncomputable def smallPrimeFactors (X t : ℕ) (u : ℝ) : Finset ℕ :=
  open scoped Classical in
  t.primeFactors.filter fun r => (r : ℝ) ≤ (X : ℝ) ^ u

noncomputable def extraBandDebit (X q : ℕ) : Prop :=
  (q + 6).primeFactorsList.length = 11 ∧
    (9 ≤ (smallPrimeFactors X (q + 6) (29 / 2000)).card ∨
      10 ≤ (smallPrimeFactors X (q + 6) (17 / 1000)).card)

/-- The shape cut gives an actual distinct-factor divisor label, with the
cardinality and product cap needed by the marked BV row. -/
theorem small_factor_mark {X t j : ℕ} {u : ℝ}
    (hCount : j ≤ (smallPrimeFactors X t u).card) :
    ∃ R : Finset ℕ, R.card = j ∧ (∏ r ∈ R, r) ∣ t ∧
      (∀ r ∈ R, r.Prime ∧ (r : ℝ) ≤ (X : ℝ) ^ u) ∧
      (∏ r ∈ R, (r : ℝ)) ≤ ((X : ℝ) ^ u) ^ j := by
  classical
  obtain ⟨R, hR, hCard⟩ := Finset.exists_subset_card_eq hCount
  have hMem (r : ℕ) (hr : r ∈ R) :
      r ∈ t.primeFactors ∧ (r : ℝ) ≤ (X : ℝ) ^ u :=
    mem_filter.mp (hR hr)
  have hDiv : (∏ r ∈ R, r) ∣ t :=
    (prod_dvd_prod_of_subset _ _ id (fun r hr => (hMem r hr).1)).trans
      (Nat.prod_primeFactors_dvd t)
  refine ⟨R, hCard, hDiv, ?_, ?_⟩
  · exact fun r hr => ⟨(Nat.mem_primeFactors.mp (hMem r hr).1).1, (hMem r hr).2⟩
  · calc
      (∏ r ∈ R, (r : ℝ)) ≤ ∏ _r ∈ R, (X : ℝ) ^ u :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun r hr => (hMem r hr).2)
      _ = ((X : ℝ) ^ u) ^ j := by rw [prod_const, hCard]

theorem prime_shift_avoids_extra_band {X q : ℕ} (hp : (q + 6).Prime) :
    ¬ extraBandDebit X q := by
  have h := Nat.primeFactorsList_prime hp
  intro hd
  have hLength := hd.1
  simp only [h, List.length_cons, List.length_nil] at hLength
  omega

/-- A further debit of 19/10^6 keeps the 1/4000 reserve after the four
previous debits. The starting stock bound uses their unrounded conclusion. -/
theorem retains_after_extra_band {ι : Type*} (S : Finset ι) (P : ι → Prop)
    [DecidablePred P] {M : ℝ}
    (hM : 0 ≤ M) (hStock : (27 / 100000 : ℝ) * M ≤ (S.card : ℝ))
    (hDebit : ((S.filter P).card : ℝ) ≤ (19 / 10 ^ 6 : ℝ) * M) :
    M / 4000 ≤ ((S.filter fun q => ¬ P q).card : ℝ) := by
  have hCards : ((S.filter P).card : ℝ) + ((S.filter fun q => ¬ P q).card : ℝ) = S.card := by
    exact_mod_cast S.card_filter_add_card_filter_not P
  calc
    M / 4000 = (1 / 4000 : ℝ) * M := by ring
    _ ≤ (251 / 1000000 : ℝ) * M := mul_le_mul_of_nonneg_right (by norm_num) hM
    _ ≤ _ := by linarith only [hStock, hDebit, hCards]

#print axioms geometric_cover_budget
#print axioms test_box_moment_constants
#print axioms direct_model_budget_constants
#print axioms remaining_switched_model_constants
#print axioms rough_p10_sieve_levels
#print axioms shape_band_budget
#print axioms small_factor_mark
#print axioms prime_shift_avoids_extra_band
#print axioms retains_after_extra_band

end Chen39P10MarkBudget
