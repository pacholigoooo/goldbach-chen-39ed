import ChenFixedRightEndpoint
import ChenSeventeenAllAdmissible
import ChenForcedFiveConvolution

/-!
Build the five project modules in fast-sol before this audit. See docs/REPRODUCE.md.
-/

namespace ChenFixedEndpointAudit

open Finset ChenFixedRightEndpoint ChenForcedFiveConvolution

noncomputable def eligible (X d r : ℕ) : Finset ℕ :=
  (window X).filter fun n => n % 6 = 4 ∧ n % d = r

noncomputable def failuresInClass (X d r : ℕ) : Finset ℕ :=
  (frozenFailures X).filter fun n => n % d = r

/-- Fixed-endpoint membership is exactly a frozen witness with prescribed complement. -/
theorem fixed_hit_iff {X d r q n : ℕ} :
    n ∈ fixedRightHits X d r q ↔
      n ∈ eligible X d r ∧ ∃ p ∈ sharedWitnesses n, n - p = q := by
  classical
  simp only [fixedRightHits, eligible, window, sharedWitnesses, mem_filter, mem_range]
  constructor
  · rintro ⟨hw, hd, h6, p, hSum, hP, hQ, hQ6⟩
    have hnq : n - p = q := by omega
    refine ⟨⟨hw, h6, hd⟩, p, ⟨by omega, hP, ?_⟩, hnq⟩
    rw [hnq]
    exact ⟨hQ, hQ6⟩
  · rintro ⟨⟨hw, h6, hd⟩, p, ⟨hpLe, hP, hQ, hQ6⟩, hpq⟩
    rw [hpq] at hQ hQ6
    exact ⟨hw, hd, h6, p, by omega, hP, hQ, hQ6⟩

theorem fixed_hits_subset_frozen_successes (X d r q : ℕ) :
    fixedRightHits X d r q ⊆ eligible X d r \ failuresInClass X d r := by
  classical
  intro n hn
  obtain ⟨hEligible, p, hp, _⟩ := fixed_hit_iff.mp hn
  refine mem_sdiff.mpr ⟨hEligible, ?_⟩
  intro hFail
  have hFrozen : n ∈ frozenFailures X := (mem_filter.mp hFail).1
  have hZero : (sharedWitnesses n).card = 0 := (mem_filter.mp hFrozen).2.2
  exact (card_ne_zero.mpr ⟨p, hp⟩) hZero

theorem failures_card_add_fixed_hits_le (X d r q : ℕ) :
    (failuresInClass X d r).card + (fixedRightHits X d r q).card ≤ (eligible X d r).card := by
  classical
  have hFailSubset : failuresInClass X d r ⊆ eligible X d r := by
    intro n hn
    obtain ⟨hFrozen, hMod⟩ := mem_filter.mp hn
    obtain ⟨hWindow, hSix, _⟩ := mem_filter.mp hFrozen
    exact mem_filter.mpr ⟨hWindow, hSix, hMod⟩
  have hFixed := card_le_card (fixed_hits_subset_frozen_successes X d r q)
  have hFail := card_le_card hFailSubset
  rw [card_sdiff_of_subset hFailSubset] at hFixed
  omega

/-- The fixed-endpoint lower bound subtracts its successes from the eligible class. -/
theorem failures_in_class_bound_from_seed {d r q : ℕ} (hd : 0 < d) (hr : r < d)
    (hq6 : q % 6 = 5) (hq : Chen q) (hqAddSix : Chen (q + 6))
    (hseed : ∃ p₀ n₀ : ℕ, n₀ ≡ r [MOD d] ∧ p₀ + q = n₀ ∧ Chen p₀ ∧
      p₀ % 6 = 5 ∧ (p₀ * (p₀ + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((failuresInClass X d r).card : ℝ) + c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        ((eligible X d r).card : ℝ) := by
  obtain ⟨c, hc, X₀, hCount⟩ := fixed_right_log_sq_of_witness hd hr hq6 hq hqAddSix hseed
  refine ⟨c, hc, X₀, fun X hX => (add_le_add le_rfl (hCount X hX)).trans ?_⟩
  exact_mod_cast failures_card_add_fixed_hits_le X d r q

theorem seventeen_hits_eq_fixed_hits (X d r : ℕ) :
    ChenSeventeenProgressions.seventeenHits X d r = fixedRightHits X d r 17 := by
  rfl

theorem twenty_five_prime_factors : (25 : ℕ).primeFactorsList = [5, 5] := by
  exact (by decide : Nat.Prime 5).primeFactorsList_pow 2

/-- The first sample is on the upper edge and the second on the lower edge. -/
theorem hard_progression_edge_samples :
    166 ∈ fixedRightHits 83 210 166 17 ∧ 1804 ∈ fixedRightHits 1202 630 544 17 := by
  classical
  have hChen : Chen 1787 := by
    refine ⟨by norm_num, ?_⟩
    change (1789 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1789)]
    decide
  constructor
  · apply fixed_hit_iff.mpr
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩,
      149, sample_witnesses.1, by decide⟩
  · apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide,
      1787, rfl, hChen, ChenSeventeenProgressions.seventeen_right_pair⟩

open Lean Elab Command in
run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  let community := modules.filter fun name => (`Conjectures).isPrefixOf name
  logInfo m!"Community dependency closure ({community.size}): {community.toList}"
  let grh := modules.filter fun name =>
    name == `Main || name == `Statements || (`Lib).isPrefixOf name || (`New).isPrefixOf name
  logInfo m!"GRH-package imports: {grh.toList}"

#print axioms Conjectures.Goldbach.ChenPrescribedProgressions
#print axioms ChenSquareSample.ChenMinor.uniform_log_density_four
#print axioms Chen39NextPositive.genuine_block_mass
#print axioms ChenAdmissibleResidueLift.exists_lift_mod_six
#print axioms ChenSeventeenProgressions.right_chens_log_two
#print axioms ChenSeventeenProgressions.hard_progressions_log_sq
#print axioms ChenSeventeenProgressions.hard_progressions_power
#print axioms ChenSeventeenAllAdmissible.admissible_hits_log_sq
#print axioms ChenFixedRightEndpoint.fixed_right_log_sq_of_witness
#print axioms ChenForcedFiveConvolution.five_mul_p2_iff
#print axioms ChenForcedFiveConvolution.strippedFailures_eq
#print axioms ChenForcedFiveConvolution.exists_coprime_row
#print axioms fixed_hit_iff
#print axioms failures_in_class_bound_from_seed
#print axioms twenty_five_prime_factors
#print axioms hard_progression_edge_samples

end ChenFixedEndpointAudit
