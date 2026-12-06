import Mathlib

/-! Exact local and finite moment tests for the two right branches sharing
the prime pair u, 5*u-2 on the hard targets of 39ed. -/

namespace Chen39HardUnion

open Finset
open scoped Classical

private theorem large_prime_avoids {a t : ℕ} (ha : a.Prime) (ht : t.Prime) (h : a < t) :
    ¬ a ∣ t := by
  intro hd
  exact (ht.eq_one_or_self_of_dvd a hd).elim ha.ne_one (Nat.ne_of_lt h)

private theorem prime_of_at_most_one_factor {t : ℕ} (ht : 1 < t)
    (hLen : t.primeFactorsList.length ≤ 1) : t.Prime := by
  have hProd := Nat.prod_primeFactorsList (Nat.ne_of_gt (zero_lt_one.trans ht))
  cases hF : t.primeFactorsList with
  | nil =>
    have h := hProd
    simp only [hF, List.prod_nil] at h
    omega
  | cons p R =>
    have hR : R = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [hF, List.length_cons] at hLen
      omega
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (show p ∈ t.primeFactorsList by simp [hF])
    have hEq : p = t := by simpa only [hF, hR, List.prod_cons, List.prod_nil, mul_one] using hProd
    exact hEq ▸ hp

theorem prime_cofactor_of_two_factors {r v : ℕ} (hr : r.Prime) (hv : 1 < v)
    (hLen : (r * v).primeFactorsList.length ≤ 2) : v.Prime := by
  have hCount := (Nat.perm_primeFactorsList_mul hr.ne_zero
    (Nat.ne_of_gt (zero_lt_one.trans hv))).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime hr] at hCount
  simp only [List.length_cons, List.length_nil] at hCount
  exact prime_of_at_most_one_factor hv (by omega)

/-- The unnormalized hard target has only the two right-five classes at
`n % 5 = 1`. When `n % 5 = 4`, one additional left-five class is allowed. -/
theorem original_hard_residue_classes {n p q : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4)
    (hEq : p + q = n) (hp : p.Prime) (hq : q.Prime) (ht : (q + 6).Prime)
    (hp5 : 5 < p) (hq5 : 5 < q) :
    q % 5 = 2 ∨ q % 5 = 3 ∨ (n % 5 = 4 ∧ q % 5 = 1) := by
  have h5 : Nat.Prime 5 := by decide
  have hp₀ : p % 5 ≠ 0 := fun h => large_prime_avoids h5 hp hp5 (Nat.dvd_of_mod_eq_zero h)
  have hq₀ : q % 5 ≠ 0 := fun h => large_prime_avoids h5 hq hq5 (Nat.dvd_of_mod_eq_zero h)
  have ht₀ : (q + 6) % 5 ≠ 0 := fun h =>
    large_prime_avoids h5 ht (by omega) (Nat.dvd_of_mod_eq_zero h)
  rcases hn with hn | hn <;> omega

theorem forced_A_anchor {q : ℕ} (hq5 : 5 < q) (ha : q % 5 = 2)
    (hLen : (q + 8).primeFactorsList.length ≤ 2) :
    ∃ u : ℕ, u.Prime ∧ q + 8 = 5 * u := by
  have hDiv : 5 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu⟩ := hDiv
  refine ⟨u, prime_cofactor_of_two_factors (by decide : Nat.Prime 5) (by omega) ?_, hu⟩
  rwa [← hu]

theorem forced_B_anchor {q : ℕ} (hq5 : 5 < q) (hb : q % 5 = 3)
    (hLen : (q + 2).primeFactorsList.length ≤ 2) :
    ∃ u : ℕ, u.Prime ∧ q + 2 = 5 * u := by
  have hDiv : 5 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu⟩ := hDiv
  refine ⟨u, prime_cofactor_of_two_factors (by decide : Nat.Prime 5) (by omega) ?_, hu⟩
  rwa [← hu]

theorem left_forced_five_residue {n p q : ℕ} (hEq : p + q = n)
    (hCase : (n % 5 = 1 ∧ q % 5 = 3) ∨ (n % 5 = 4 ∧ q % 5 = 1)) : 5 ∣ p + 2 := by
  apply Nat.dvd_of_mod_eq_zero
  rcases hCase with h | h <;> omega

/-- In the `n = 1 mod 5` B-branch the actual left partner uses the same
double-prime alphabet. No cleanliness of p+2 at 5 is possible. -/
theorem B_left_partner {n p q u : ℕ} (hn : n % 5 = 1) (hEq : p + q = n)
    (hu : q + 2 = 5 * u) (hp5 : 5 < p) (hp : p.Prime)
    (hP2 : (p + 2).primeFactorsList.length ≤ 2) :
    ∃ v : ℕ, v.Prime ∧ (5 * v - 2).Prime ∧ p + 2 = 5 * v ∧ n + 4 = 5 * (u + v) := by
  have hDiv : 5 ∣ p + 2 := left_forced_five_residue hEq (Or.inl ⟨hn, by omega⟩)
  obtain ⟨v, hv⟩ := hDiv
  have hvp : v.Prime := prime_cofactor_of_two_factors (by decide : Nat.Prime 5) (by omega) (hv ▸ hP2)
  exact ⟨v, hvp, by rwa [show 5 * v - 2 = p by omega], hv, by omega⟩

theorem common_five_prevents_squarefree {p q u v : ℕ} (hu : q + 2 = 5 * u) (hv : p + 2 = 5 * v) :
    ¬ Squarefree ((p + 2) * (q + 2)) := by
  intro hSq
  apply (Nat.squarefree_iff_prime_squarefree.mp hSq) 5 (by decide)
  refine ⟨v * u, ?_⟩
  rw [hu, hv]
  ring

/-- At n = 3 mod 7 an actual A/B overlap outside the small end points
forces 7 into both of the A companions. This does not use a chosen wheel. -/
theorem overlap_forces_seven {n u q pA pB : ℕ}
    (hn : n % 7 = 3) (hA : q + 8 = 5 * u) (hpA : pA + q = n) (hpB : pB + (q + 6) = n)
    (hu : u.Prime) (hq : q.Prime) (ht : (q + 6).Prime) (ht' : (q + 12).Prime)
    (hpa : pA.Prime) (hpb : pB.Prime)
    (hu7 : 7 < u) (hq7 : 7 < q) (hpa7 : 7 < pA) (hpb7 : 7 < pB) :
    7 ∣ q + 2 ∧ 7 ∣ pA + 2 := by
  have h7 : Nat.Prime 7 := by decide
  have h₀ : q % 7 ≠ 0 := fun h => large_prime_avoids h7 hq hq7 (Nat.dvd_of_mod_eq_zero h)
  have h₆ : (q + 6) % 7 ≠ 0 := fun h =>
    large_prime_avoids h7 ht (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h₁₂ : (q + 12) % 7 ≠ 0 := fun h =>
    large_prime_avoids h7 ht' (by omega) (Nat.dvd_of_mod_eq_zero h)
  have h₈ : (q + 8) % 7 ≠ 0 := by
    intro h
    have hDiv : 7 ∣ 5 * u := hA ▸ Nat.dvd_of_mod_eq_zero h
    exact (h7.dvd_mul.mp hDiv).elim (by decide : ¬ 7 ∣ 5) (large_prime_avoids h7 hu hu7)
  have hpa₀ : pA % 7 ≠ 0 := fun h => large_prime_avoids h7 hpa hpa7 (Nat.dvd_of_mod_eq_zero h)
  have hpb₀ : pB % 7 ≠ 0 := fun h => large_prime_avoids h7 hpb hpb7 (Nat.dvd_of_mod_eq_zero h)
  have hQ1 : q % 7 ≠ 1 := fun h => h₆ (by omega)
  have hQ2 : q % 7 ≠ 2 := fun h => h₁₂ (by omega)
  have hQ6 : q % 7 ≠ 6 := fun h => h₈ (by omega)
  have hpaMod : (pA % 7 + q % 7) % 7 = 3 := by rw [← Nat.add_mod, hpA, hn]
  have hpbMod : (pB % 7 + (q + 6) % 7) % 7 = 3 := by rw [← Nat.add_mod, hpB, hn]
  have hQ3 : q % 7 ≠ 3 := by
    intro h
    rw [h] at hpaMod
    omega
  have hQ4 : q % 7 ≠ 4 := by
    intro h
    have hh : (q + 6) % 7 = 3 := by omega
    rw [hh] at hpbMod
    omega
  have hq5 : q % 7 = 5 := by omega
  rw [hq5] at hpaMod
  have hpa5 : pA % 7 = 5 := by omega
  exact ⟨Nat.dvd_of_mod_eq_zero (by omega), Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- Finite pair capacity for the B-branch on n = 1 mod 5. -/
theorem normalized_pair_capacity (D : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (hD : ∀ w ∈ D,
      let v := (w.1 + 4) / 5 - w.2
      w.2 ∈ U ∧ v ∈ V ∧ w.1 + 4 = 5 * (w.2 + v)) :
    D.card ≤ U.card * V.card := by
  let f (w : ℕ × ℕ) := (w.2, (w.1 + 4) / 5 - w.2)
  have hInj : Set.InjOn f (D : Set (ℕ × ℕ)) := by
    rintro ⟨n,u⟩ hnu ⟨m,v⟩ hmv he
    have h₁ := (hD (n,u) hnu).2.2
    have h₂ := (hD (m,v) hmv).2.2
    obtain ⟨hu, hv⟩ := Prod.mk.inj he
    apply Prod.ext <;> dsimp only at * <;> omega
  have hSub : D.image f ⊆ U ×ˢ V := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨(hD v hv).1, (hD v hv).2.1⟩
  simpa only [card_image_of_injOn hInj, card_product] using card_le_card hSub

theorem linear_failure_threshold (a b c d : ℝ) :
    2 * (a + b + c + d) ≤ 3 * max (a + b) (max (a + c + d) (b + c + d)) := by
  let z := max (a + b) (max (a + c + d) (b + c + d))
  have h₁ : a + b ≤ z := le_max_left ..
  have h₂ : a + c + d ≤ z := (le_max_left ..).trans (le_max_right ..)
  have h₃ : b + c + d ≤ z := (le_max_right ..).trans (le_max_right ..)
  change _ ≤ 3 * z
  linarith only [h₁, h₂, h₃]

theorem simplex_first_moment_below_threshold {a b c d θ mean : ℝ} (hθ : θ ≤ 1)
    (hTotal : 0 < a + b + c + d) (hMean : mean ≤ θ / 2 * (a + b + c + d)) :
    mean < max (a + b) (max (a + c + d) (b + c + d)) := by
  have hUpper := mul_le_mul_of_nonneg_right (show θ / 2 ≤ 1 / 2 by linarith only [hθ]) hTotal.le
  linarith only [hUpper, hMean, hTotal, linear_failure_threshold a b c d]

def bitValue (x : ℕ) (i : Fin 4) : ℕ := (x / 2 ^ (i : ℕ)) % 2

def pairMoment (S : List ℕ) (i j : Fin 4) : ℕ :=
  (S.map fun x => bitValue x i * bitValue x j).sum

def toyUnionCount (S : List ℕ) : ℕ :=
  (S.filter fun x => decide (bitValue x 0 = 1 ∧ bitValue x 1 = 1 ∧
    (bitValue x 2 = 1 ∨ bitValue x 3 = 1))).length

/-- The first and second prime-indicator moments allow both zero and
positive optional-triple mass, even with disjoint optional positions. -/
theorem second_moments_do_not_force_union :
    let E := [0, 3, 5, 6, 0, 3, 9, 10]
    let O := [1, 2, 4, 7, 1, 2, 8, 11]
    E.length = O.length ∧ (∀ i j : Fin 4, pairMoment E i j = pairMoment O i j) ∧
      pairMoment E 2 3 = 0 ∧ toyUnionCount E = 0 ∧ toyUnionCount O = 2 := by
  decide

def rawWitness (X n p q : ℕ) : Prop :=
  n ∈ Ioc (X + X / 2) (2 * X) ∧ n % 6 = 4 ∧
    q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧ p ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    p + q = n ∧ p.Prime ∧ q.Prime ∧ (q + 6).Prime ∧
    (p + 2).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ 2 ∧
    (q + 8).primeFactorsList.length ≤ 2

private theorem two_factors_of_prime_product {r s : ℕ} (hr : r.Prime) (hs : s.Prime) :
    (r * s).primeFactorsList.length ≤ 2 := by
  have h := (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq
  simpa [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] using le_of_eq h

theorem actual_raw_overlap_example :
    rawWitness 6231 9586 4289 5297 ∧ rawWitness 6231 9586 4283 5303 ∧
      Nat.Prime 1061 ∧ 5297 + 8 = 5 * 1061 ∧ 5303 + 2 = 5 * 1061 ∧
      9586 % 5 = 1 ∧ 9586 % 7 = 3 := by
  have hpA : (4291 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 7 by norm_num) (show Nat.Prime 613 by norm_num)
  have hqA : (5299 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 7 by norm_num) (show Nat.Prime 757 by norm_num)
  have hAh : (5305 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 5 by norm_num) (show Nat.Prime 1061 by norm_num)
  have hpB : (4285 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 5 by norm_num) (show Nat.Prime 857 by norm_num)
  have hBh : (5311 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 47 by norm_num) (show Nat.Prime 113 by norm_num)
  norm_num [rawWitness, Finset.mem_Ioc, hpA, hqA, hAh, hpB, hBh]

theorem actual_third_hard_branch_example :
    rawWitness 754 1144 503 641 ∧ 1144 % 5 = 4 ∧ 641 % 5 = 1 := by
  have hp : (505 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 5 by norm_num) (show Nat.Prime 101 by norm_num)
  have hq : (643 : ℕ).primeFactorsList.length ≤ 2 := by
    rw [Nat.primeFactorsList_prime (show Nat.Prime 643 by norm_num)]
    decide
  have hh : (649 : ℕ).primeFactorsList.length ≤ 2 :=
    two_factors_of_prime_product (show Nat.Prime 11 by norm_num) (show Nat.Prime 59 by norm_num)
  norm_num [rawWitness, Finset.mem_Ioc, hp, hq, hh]

noncomputable section

def select (P : Prop) : ℝ := if P then 1 else 0

/-- With the physical finite u-support kept, the optional union equals
two actual convolutions with the common-point product removed. -/
theorem union_convolution (S : Finset ℕ) (N : ℕ) (LA RA LB RB : ℕ → Prop) :
    (∑ u ∈ S, select ((LA (N - u) ∧ RA u) ∨ (LB (N - u) ∧ RB u))) =
      (∑ u ∈ S, select (LA (N - u)) * select (RA u)) +
      (∑ u ∈ S, select (LB (N - u)) * select (RB u)) -
      ∑ u ∈ S, select (LA (N - u) ∧ LB (N - u)) * select (RA u ∧ RB u) := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases hLA : LA (N - u) <;> by_cases hLB : LB (N - u) <;>
    by_cases hRA : RA u <;> by_cases hRB : RB u <;> simp [select, hLA, hLB, hRA, hRB]

#print axioms original_hard_residue_classes
#print axioms forced_A_anchor
#print axioms forced_B_anchor
#print axioms B_left_partner
#print axioms common_five_prevents_squarefree
#print axioms overlap_forces_seven
#print axioms normalized_pair_capacity
#print axioms simplex_first_moment_below_threshold
#print axioms second_moments_do_not_force_union
#print axioms actual_raw_overlap_example
#print axioms actual_third_hard_branch_example
#print axioms union_convolution

end
end Chen39HardUnion
