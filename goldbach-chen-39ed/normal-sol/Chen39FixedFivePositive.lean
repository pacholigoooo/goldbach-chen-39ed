import ChenFixedRightEndpoint
import Chen39FixedCofactor

/-! Genuine positive contributions from distinct right residues in 39ed.
The one-sided comparisons here hold for the specified fixed right anchors. -/

namespace Chen39FixedFivePositive

open Finset ChenSquareSample ChenFixedRightEndpoint
open scoped Classical

private theorem chen_of_twin {p : ℕ} (hp : p.Prime) (hp₂ : (p + 2).Prime) : IsChen p := by
  refine ⟨hp, ?_⟩
  rw [Nat.primeFactorsList_prime hp₂]
  simp

private theorem chen_of_two_factors {p a b : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (he : p + 2 = a * b) : IsChen p := by
  have h := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] at h
  refine ⟨hp, ?_⟩
  rw [he]
  simpa using h.le

theorem fixed_five_pair : IsChen 47 ∧ IsChen 53 ∧ (11 : ℕ).Prime ∧ 47 + 8 = (5 : ℕ) * 11 := by
  exact ⟨chen_of_two_factors (by decide) (a := 7) (b := 7) (by decide) (by decide) (by decide),
    chen_of_two_factors (by decide) (a := 5) (b := 11) (by decide) (by decide) (by decide),
    by decide, by decide⟩

theorem other_right_pair : IsChen 23 ∧ IsChen 29 :=
  ⟨ChenSeventeenProgressions.seventeen_right_pair.2, chen_of_twin (by decide) (by decide)⟩

theorem fixed_five_mod_sixteen_positive :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ)^2 ≤ ((fixedRightHits X 30 16 47).card : ℝ) :=
  fixed_right_log_sq_of_admissible (a := 29) (by decide) (by decide) (by decide) (by decide)
    (by decide) fixed_five_pair.1 fixed_five_pair.2.1

theorem fixed_five_mod_four_positive :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ)^2 ≤ ((fixedRightHits X 30 4 47).card : ℝ) :=
  fixed_right_log_sq_of_admissible (a := 17) (by decide) (by decide) (by decide) (by decide)
    (by decide) fixed_five_pair.1 fixed_five_pair.2.1

/-- A genuine q=23 contribution in the other right residue, for n≡4 (30). -/
theorem other_mod_four_positive :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ)^2 ≤ ((fixedRightHits X 30 4 23).card : ℝ) :=
  fixed_right_log_sq_of_admissible (a := 11) (by decide) (by decide) (by decide) (by decide)
    (by decide) other_right_pair.1 other_right_pair.2

/-- On this refinement q=23 gives a positive contribution while the fixed
anchor q=47 is blocked by seven in the left summand. -/
theorem other_exclusive_progression :
    (∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ)^2 ≤ ((fixedRightHits X 210 124 23).card : ℝ)) ∧
    ∀ n : ℕ, n % 210 = 124 → 54 < n → ¬(n - 47).Prime := by
  constructor
  · exact fixed_right_log_sq_of_admissible (a := 101) (by decide) (by decide) (by decide)
      (by decide) (by decide) other_right_pair.1 other_right_pair.2
  · intro n hn hn' hp
    have h₇ := Nat.mod_mod_of_dvd n (by decide : 7 ∣ 210)
    rw [hn] at h₇
    have hD : 7 ∣ n - 47 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp hD with h | h <;> omega

/-- The reverse comparison on a second positive progression, for the same
pair of fixed anchors. -/
theorem fixed_five_exclusive_progression :
    (∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ)^2 ≤ ((fixedRightHits X 210 184 47).card : ℝ)) ∧
    ∀ n : ℕ, n % 210 = 184 → 30 < n → ¬(n - 23).Prime := by
  constructor
  · exact fixed_right_log_sq_of_admissible (a := 137) (by decide) (by decide) (by decide)
      (by decide) (by decide) fixed_five_pair.1 fixed_five_pair.2.1
  · intro n hn hn' hp
    have h₇ := Nat.mod_mod_of_dvd n (by decide : 7 ∣ 210)
    rw [hn] at h₇
    have hD : 7 ∣ n - 23 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp hD with h | h <;> omega

/-- The fixed anchor q=23 at n≡16 (30) requires an actual affine prime pair
in the left variable. -/
theorem other_mod_sixteen_forces_prime_pair {X n : ℕ} (h : n ∈ fixedRightHits X 30 16 23) :
    ∃ s : ℕ, s.Prime ∧ (5 * s - 2).Prime ∧ n = 5 * s + 21 := by
  obtain ⟨_, h16, _, p, hSum, hp, hq, hSix⟩ := mem_filter.mp h
  have hpEq : n - 23 = p := by omega
  have hW : Chen39FixedCofactor.Witness23 n 23 := by
    refine ⟨by omega, by decide, ?_, hq, hSix⟩
    rw [hpEq]
    exact hp
  obtain ⟨_, _, _, _, _, hLeft, hQuot⟩ := ((Chen39FixedCofactor.witness23_iff h16).mp hW).1
  let s := (n - 23 + 2) / 5
  have hD : 5 ∣ n - 23 + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have hS : 5 * s = n - 23 + 2 := Nat.mul_div_cancel' hD
  exact ⟨s, hQuot, by rwa [show 5 * s - 2 = n - 23 by omega], by omega⟩

#print axioms fixed_five_mod_sixteen_positive
#print axioms other_mod_four_positive
#print axioms other_exclusive_progression
#print axioms fixed_five_exclusive_progression
#print axioms other_mod_sixteen_forces_prime_pair

end Chen39FixedFivePositive
