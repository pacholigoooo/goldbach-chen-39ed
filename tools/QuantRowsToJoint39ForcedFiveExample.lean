import QuantRowsToJoint39ForcedFiveSupply

/-! Separate positive marginal prime tests on the actual squarefree
forced-five family need not have a common witness. The same target still
has a genuine representation in the physical window. -/

namespace QuantRowsToJoint39ForcedFiveExample

open Finset ArithmeticFunction
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenAllResidueRows
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Squarefree
open QuantRowsToJoint39ForcedFiveSupply ChenNearRightProductSquarefree Sol39Chen
open scoped Classical
noncomputable section

open private QuantRowsToJoint39ForcedFiveSupply.q_mod_of_cofactor from
  QuantRowsToJoint39ForcedFiveSupply
open private Chen39FiveAdjustedWeight.weight_nonneg from Chen39FiveAdjustedWeight

def exponent : ℝ := Real.log 7 / Real.log 35328

private theorem cutoff : powerFloor 35328 exponent = 7 := by
  have hlog : 0 < Real.log (35328 : ℝ) := Real.log_pos (by norm_num)
  have hpow : (35328 : ℝ) ^ exponent = 7 := by
    rw [Real.rpow_def_of_pos (by norm_num), exponent]
    rw [show Real.log (35328 : ℝ) * (Real.log 7 / Real.log 35328) = Real.log 7 by
      field_simp [hlog.ne']]
    exact Real.exp_log (by norm_num)
  unfold powerFloor
  rw [Nat.cast_ofNat, hpow]
  norm_num

def candidates : Finset ℕ := squarefreeFixedPowerRight 35328 70576 exponent

private theorem sf_product {F : Finset ℕ} {m : ℕ}
    (hP : ∀ p ∈ F, p.Prime) (hProd : (∏ p ∈ F, p) = m) : Squarefree m := by
  rw [← hProd]
  simpa only [Nat.primeFactors_prod hP] using Nat.squarefree_prod_primeFactors (∏ p ∈ F, p)

private theorem length_one {p : ℕ} (hp : p.Prime) : p.primeFactorsList.length ≤ 2 := by
  simp [Nat.primeFactorsList_prime hp]

private theorem length_two_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactorsList.length = 2 := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
  rw [List.length_append, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h
  exact h

private theorem length_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).primeFactorsList.length ≤ 2 := (length_two_eq hp hq).le

private theorem clean_seven (n : ℕ) (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n)
    (h₅ : ¬ 5 ∣ n) (h₇ : ¬ 7 ∣ n) : Clean 7 n := by
  intro p hp
  have hprimes : (7 : ℕ).primesLE = {2, 3, 5, 7} := by decide +kernel
  rw [hprimes] at hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h₂
  · exact h₃
  · exact h₅
  · exact h₇

private theorem mem_example {q : ℕ}
    (hqI : q ∈ Ioc 21196 42392) (hpI : 70576 - q ∈ Ioc 21196 42392)
    (hq : IsChen q) (hp : IsChen (70576 - q))
    (hq₀ : Clean 7 q) (hq₂ : Clean 7 (q + 2))
    (hp₀ : Clean 7 (70576 - q)) (hp₂ : Clean 7 (70576 - q + 2))
    (h₆ : Clean 7 (q + 6)) (h₈ : Clean 7 (stripFive (q + 8)))
    (hQ : q % 6 = 5) (h25 : (q + 8) % 25 ≠ 0) (hR : rightWheel q)
    (hSF : Squarefree (fullProduct 70576 q)) : q ∈ candidates := by
  apply mem_filter.mpr
  refine ⟨?_, hSF⟩
  unfold fixedPowerRight
  rw [cutoff]
  exact mem_filter.mpr ⟨hqI, hpI, hq, hp, hq₀, hq₂, hp₀, hp₂, hQ, h25, h₆, h₈, hR⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem first_member : 30047 ∈ candidates := by
  apply mem_example (mem_Ioc.mpr ⟨by decide, by decide⟩)
    (mem_Ioc.mpr ⟨by decide, by decide⟩)
  · refine ⟨by norm_num, ?_⟩
    change (30049 : ℕ).primeFactorsList.length ≤ 2
    rw [show (30049 : ℕ) = 151 * 199 by decide]
    exact length_two (by norm_num) (by norm_num)
  · exact ⟨by norm_num, length_one (by norm_num)⟩
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · rw [show stripFive (30047 + 8) = 6011 by norm_num [stripFive]]
    exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ⟨Or.inr (by decide), by decide, by decide, by decide, by decide⟩
  · let F : Finset ℕ := {40529, 40531, 30047, 151, 199, 41, 733, 5, 6011}
    have hP : ∀ p ∈ F, p.Prime := by
      intro p hp
      simp only [F, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact sf_product hP (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
private theorem second_member : 41597 ∈ candidates := by
  apply mem_example (mem_Ioc.mpr ⟨by decide, by decide⟩)
    (mem_Ioc.mpr ⟨by decide, by decide⟩)
  · refine ⟨by norm_num, ?_⟩
    change (41599 : ℕ).primeFactorsList.length ≤ 2
    rw [show (41599 : ℕ) = 17 * 2447 by decide]
    exact length_two (by norm_num) (by norm_num)
  · refine ⟨by norm_num, ?_⟩
    change (28981 : ℕ).primeFactorsList.length ≤ 2
    rw [show (28981 : ℕ) = 73 * 397 by decide]
    exact length_two (by norm_num) (by norm_num)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · rw [show stripFive (41597 + 8) = 8321 by norm_num [stripFive]]
    exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · decide
  · decide
  · exact ⟨Or.inr (by decide), by decide, by decide, by decide, by decide⟩
  · let F : Finset ℕ := {28979, 73, 397, 41597, 17, 2447, 41603, 5, 53, 157}
    have hP : ∀ p ∈ F, p.Prime := by
      intro p hp
      simp only [F, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact sf_product hP (by decide +kernel)

private theorem fixed_member_residue {q : ℕ} (hq : q ∈ fixedPowerRight 35328 70576 exponent) :
    q % 1050 = 647 := by
  have hY : 7 ≤ powerFloor 35328 exponent := by rw [cutoff]
  have hb := (disjoint_slots hY hq).1 (by decide : 70576 % 210 = 16)
  have hEq := (forced_cofactor hY (Or.inl (by decide : 70576 % 30 = 16)) hq).2.1
  exact QuantRowsToJoint39ForcedFiveSupply.q_mod_of_cofactor hEq hb (by decide) (by decide)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem thirteen_slots (j : Fin 13) :
    let q := 28997 + 1050 * j.val
    ¬ (q.Prime ∧ (70576 - q).Prime ∧ (cofactor q).Prime ∧ (q+6).Prime) := by
  fin_cases j <;> norm_num [cofactor]

private theorem no_overlap {q : ℕ} (hq : q ∈ candidates) :
    ¬ ((cofactor q).Prime ∧ (q + 6).Prime) := by
  have hf : q ∈ fixedPowerRight 35328 70576 exponent := (mem_filter.mp hq).1
  have hqRes := fixed_member_residue hf
  obtain ⟨hqI, hpI, hqC, hpC, _⟩ := mem_filter.mp (show
    q ∈ jointRight (3 * 35328 / 5) 70576 (powerFloor 35328 exponent)
      (powerFloor 35328 exponent) from hf)
  have hqU : q ≤ 42392 := (mem_Ioc.mp hqI).2
  have hpU : 70576 - q ≤ 42392 := (mem_Ioc.mp hpI).2
  have hLo : 28184 ≤ q := by omega
  let j : Fin 13 := ⟨q / 1050 - 27, by omega⟩
  have hEq : q = 28997 + 1050 * j.val := by dsimp [j]; omega
  intro h
  have hs := thirteen_slots j
  dsimp only at hs
  rw [← hEq] at hs
  exact hs ⟨hqC.1, hpC.1, h⟩

/-- Both prime marginals are positive on the complete prescribed squarefree
family at this scale. Their conjunction is empty. -/
theorem separate_prime_marginals :
    (∃ q ∈ candidates, (cofactor q).Prime) ∧
    (∃ q ∈ candidates, (q + 6).Prime) ∧
    (∀ q ∈ candidates, ¬ ((cofactor q).Prime ∧ (q + 6).Prime)) := by
  exact ⟨⟨30047, first_member, by norm_num [cofactor]⟩,
    ⟨41597, second_member, by norm_num⟩, fun _ => no_overlap⟩

set_option maxHeartbeats 1200000 in
/-- The frozen goal allows this genuine representation in the same numerical
window. Its right endpoint is excluded by the particular mod-150 wheel. -/
theorem original_witness_same_box :
    HasRepresentation 70576 ∧ (37589 : ℕ) + 32987 = 70576 ∧
    ChenPrime 37589 ∧ ChenPrime 32987 ∧ ChenPrime (32987 + 6) ∧
    (37589 : ℕ) ∈ Ioc 21196 42392 ∧ (32987 : ℕ) ∈ Ioc 21196 42392 ∧
    32987 ∉ candidates := by
  have hp : ChenPrime 37589 := ⟨by norm_num, length_one (by norm_num)⟩
  have hq : ChenPrime 32987 := by
    refine ⟨by norm_num, ?_⟩
    change (32989 : ℕ).primeFactorsList.length ≤ 2
    rw [show (32989 : ℕ) = 11 * 2999 by decide]
    exact length_two (by norm_num) (by norm_num)
  have h₆ : ChenPrime (32987 + 6) := by
    refine ⟨by norm_num, ?_⟩
    change (32995 : ℕ).primeFactorsList.length ≤ 2
    rw [show (32995 : ℕ) = 5 * 6599 by decide]
    exact length_two (by norm_num) (by norm_num)
  refine ⟨⟨37589, mem_range.mpr (by decide), hp, hq, h₆⟩, rfl, hp, hq, h₆,
    mem_Ioc.mpr ⟨by decide, by decide⟩, mem_Ioc.mpr ⟨by decide, by decide⟩, ?_⟩
  intro h
  have hbad := fixed_member_residue (show 32987 ∈ fixedPowerRight 35328 70576 exponent
    from (mem_filter.mp h).1)
  norm_num at hbad

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The alternative right endpoint is excluded by its wheel residue even
though the six values have the same cleanliness and squarefree product. -/
theorem alternative_wheel :
    (32987 : ℕ) % 150 = 137 ∧ Squarefree (fullProduct 70576 32987) ∧
    Clean 7 37589 ∧ Clean 7 37591 ∧ Clean 7 32987 ∧ Clean 7 32989 ∧
    Clean 7 32993 ∧ Clean 7 (stripFive 32995) ∧ (6599 : ℕ).Prime := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · let F : Finset ℕ := {37589, 37591, 32987, 11, 2999, 32993, 5, 6599}
    have hP : ∀ p ∈ F, p.Prime := by
      intro p hp
      simp only [F, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact sf_product hP (by decide +kernel)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · exact clean_seven _ (by decide) (by decide) (by decide) (by decide)
  · rw [show stripFive 32995 = 6599 by norm_num [stripFive]]
    exact clean_seven _ (by decide) (by decide) (by decide) (by decide)

theorem marginal_composites_are_semiprime :
    (30053 : ℕ).primeFactorsList.length = 2 ∧ (8321 : ℕ).primeFactorsList.length = 2 := by
  constructor
  · rw [show (30053 : ℕ) = 41 * 733 by decide]
    exact length_two_eq (by norm_num) (by norm_num)
  · rw [show (8321 : ℕ) = 53 * 157 by decide]
    exact length_two_eq (by norm_num) (by norm_num)

/-- The actual adjusted weight has zero mass on the full prescribed family. -/
theorem adjusted_mass_zero : Chen39FiveAdjustedWeight.mass 35328 70576 exponent = 0 := by
  change (∑ q ∈ candidates, Chen39FiveAdjustedWeight.weight q) = 0
  apply sum_eq_zero
  intro q hq
  apply le_antisymm (le_of_not_gt ?_) (Chen39FiveAdjustedWeight.weight_nonneg q)
  intro hpos
  have hs : q ∈ Chen39FiveAdjustedWeight.successes 35328 70576 exponent := by
    apply mem_filter.mpr
    exact ⟨hq, Chen39FiveAdjustedWeight.support (mem_filter.mp hq).2 hpos⟩
  have hY : 7 ≤ powerFloor 35328 exponent := by rw [cutoff]
  have hb := (cofactor_primes_of_success hY (Or.inl (by decide : 70576 % 30 = 16)) hs).2.1
  exact no_overlap hq ⟨hb, (mem_filter.mp hs).2.1⟩

#print axioms separate_prime_marginals
#print axioms adjusted_mass_zero
#print axioms marginal_composites_are_semiprime
#print axioms original_witness_same_box
#print axioms alternative_wheel

end
end QuantRowsToJoint39ForcedFiveExample