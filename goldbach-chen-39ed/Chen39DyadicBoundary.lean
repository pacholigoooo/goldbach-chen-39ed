import Chen39SparseRightFamilies

namespace Chen39DyadicBoundary

open Finset Chen39SparseRightFamilies Chen39RoughWitnessCount Chen39GapSixStock

local macro "dyadic_prime" : tactic => `(tactic| primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 19, 22605091] },
    .lucas { root := 5, primeFactors := [2, 7, 306783353] },
    .lucas { root := 2, primeFactors := [2, 113, 9502139] },
    .lucas { root := 5, primeFactors := [2, 59, 36398017] },
    .lucas { root := 2, primeFactors := [2, 7, 223, 1375709] },
    .lucas { root := 2, primeFactors := [2, 11, 19522577] },
    .lucas { root := 3, primeFactors := [2, 67, 572357] },
    .lucas { root := 3, primeFactors := [2, 178481] },
    .lucas { root := 11, primeFactors := [2, 47, 397, 1621] },
    .lucas { root := 5, primeFactors := [2, 3, 29, 2179] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 23, 181] },
    .lucas { root := 3, primeFactors := [2, 19, 149, 431] },
    .lucas { root := 2, primeFactors := [2, 181, 26249] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 22541] },
    .lucas { root := 2, primeFactors := [2, 17, 20231] },
    .lucas { root := 2, primeFactors := [2, 17, 19, 443] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 11, 503] },
    .lucas { root := 3, primeFactors := [2, 5, 23, 97] },
    .lucas { root := 3, primeFactors := [2, 17, 193] },
    .lucas { root := 3, primeFactors := [2, 5, 7, 23] },
    .lucas { root := 29, primeFactors := [2, 5, 7, 17] },
    .lucas { root := 13, primeFactors := [2, 3, 5, 7, 11] },
    .lucas { root := 7, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 3, 5] },
    .lucas { root := 3, primeFactors := [2, 5, 17] }
  ]))

private theorem from_factors {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (he : p+2=a*b) : chen p := by
  refine ⟨hp,?_⟩
  rw [he, Chen39AffinePairTest.two_factors_iff ha.two_le hb.two_le]
  exact ⟨ha,hb⟩

private theorem from_prime_companion {p : ℕ} (hp : p.Prime) (h : (p+2).Prime) : chen p := by
  exact ⟨hp, by simp [Nat.primeFactorsList_prime h]⟩

private theorem in_set {n p q : ℕ} (hn : p+q=n) (hp : chen p) (hq : chen q) (ht : chen (q+6)) :
    p ∈ literalSet n := by
  classical
  rw [literalSet_eq]
  have he : n-p=q := by omega
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,he.symm ▸ (show chen q ∧ chen (q+6) from ⟨hq,ht⟩)⟩

private theorem three_of_mem {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ S.card := by
  have hsub : ({a,b,c} : Finset ℕ) ⊆ S :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  simpa [hab,hac,hbc] using card_le_card hsub

attribute [local irreducible] literalSet

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem last_two_targets :
    3 ≤ (literalSet 4294967290).card ∧ 3 ≤ (literalSet 4294967296).card := by
  have hp4294966943 : chen 4294966943 := from_factors (a := 5) (b := 858993389)
    (by dyadic_prime) (by dyadic_prime) (by dyadic_prime) (by decide)
  have hp4294966829 : chen 4294966829 := from_factors (a := 47) (b := 91382273)
    (by dyadic_prime) (by dyadic_prime) (by dyadic_prime) (by decide)
  have hp4294966007 : chen 4294966007 := from_factors (a := 71) (b := 60492479)
    (by dyadic_prime) (by dyadic_prime) (by dyadic_prime) (by decide)
  have hp4294967291 : chen 4294967291 := from_factors (a := 9241) (b := 464773)
    (by dyadic_prime) (by dyadic_prime) (by dyadic_prime) (by decide)
  have hp4294963499 : chen 4294963499 := from_factors (a := 1361) (b := 3155741)
    (by dyadic_prime) (by dyadic_prime) (by dyadic_prime) (by decide)
  have hs5 : chen 5 := from_prime_companion (by norm_num1) (by norm_num1)
  have hs11 : chen 11 := from_prime_companion (by norm_num1) (by norm_num1)
  have hs347 : chen 347 := from_prime_companion (by norm_num1) (by norm_num1)
  have hs353 : chen 353 := from_factors (a := 5) (b := 71)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  have hs359 : chen 359 := from_factors (a := 19) (b := 19)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  have hs461 : chen 461 := from_prime_companion (by norm_num1) (by norm_num1)
  have hs467 : chen 467 := from_factors (a := 7) (b := 67)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  have hs1283 : chen 1283 := from_factors (a := 5) (b := 257)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  have hs1289 : chen 1289 := from_prime_companion (by norm_num1) (by norm_num1)
  have hs3797 : chen 3797 := from_factors (a := 29) (b := 131)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  have hs3803 : chen 3803 := from_factors (a := 5) (b := 761)
    (by norm_num1) (by norm_num1) (by norm_num1) (by decide)
  constructor
  · apply three_of_mem (a := 4294966943) (b := 4294966829) (c := 4294966007)
    · exact in_set (q := 347) (by decide) hp4294966943 hs347 hs353
    · exact in_set (q := 461) (by decide) hp4294966829 hs461 hs467
    · exact in_set (q := 1283) (by decide) hp4294966007 hs1283 hs1289
    all_goals decide
  · apply three_of_mem (a := 4294967291) (b := 4294966943) (c := 4294963499)
    · exact in_set (q := 5) (by decide) hp4294967291 hs5 hs11
    · exact in_set (q := 353) (by decide) hp4294966943 hs353 hs359
    · exact in_set (q := 3797) (by decide) hp4294963499 hs3797 hs3803
    all_goals decide

def prefixSpec (N : ℕ) : Prop := ∀ n ≤ N, n%6=4 →
  min 3 (literalSet n).card = (if n=4 then 0 else if n=10 then 2 else if n=226 then 1 else 3)

theorem extend_to_dyadic (h : prefixSpec 4294967287) : prefixSpec 4294967296 := by
  intro n hn hr
  by_cases hlow : n ≤ 4294967287
  · exact h n hlow hr
  · have he : n=4294967290 ∨ n=4294967296 := by omega
    rcases he with rfl|rfl
    · exact Nat.min_eq_left last_two_targets.1
    · exact Nat.min_eq_left last_two_targets.2

theorem dyadic_window_classification (h : prefixSpec 4294967287) {X : ℕ} (hX : X ≤ 2147483648) :
    (failures X originalHit = if X=2 then {4} else ∅) ∧
    ((∃ n, X+X/2 < n ∧ n ≤ 2*X ∧ n%6=4 ∧ (literalSet n).card < 3) ↔
        X=2 ∨ X=5 ∨ X=6 ∨ (113 ≤ X ∧ X ≤ 150)) := by
  have hp := extend_to_dyadic h
  constructor
  · apply exact_window_failure (N := 4294967296) (by omega)
    intro n hn hr
    have hh := hp n hn hr
    split_ifs at hh <;> omega
  · apply window_below_three_iff (N := 4294967296) (by omega)
    intro n hn hr
    have hh := hp n hn hr
    split_ifs at hh <;> omega

end Chen39DyadicBoundary
