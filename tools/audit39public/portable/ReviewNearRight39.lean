import ChenNearRightStandalone

open Finset
open scoped Classical

private noncomputable def literalNear (z n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun q =>
    (Nat.Prime (n - q) ∧ (n - q + 2).primeFactorsList.length ≤ 2) ∧
    (Nat.Prime q ∧ (q + 2).primeFactorsList.length ≤ 2) ∧ q % 6 = 5 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧
      ¬ ℓ ∣ (if 5 ∣ q + 8 then (q + 8) / 5 else q + 8)

private theorem literal_eq (z n : ℕ) :
    literalNear z n = ChenNearRightMultiplicity.nearEndpoints z n := by
  classical
  ext q
  constructor
  · intro h
    obtain ⟨hr, hp, hq, hSix, hAll⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hr, hp, hq, hSix, ?_⟩
    intro ℓ hℓ hz
    obtain ⟨h₁, h₂⟩ := hAll ℓ hℓ hz
    exact ⟨h₁, by simpa only [ChenAllResidueRows.stripFive] using h₂⟩
  · intro h
    obtain ⟨hr, hp, hq, hSix, hAll⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hr, hp, hq, hSix, ?_⟩
    intro ℓ hℓ hz
    obtain ⟨h₁, h₂⟩ := hAll ℓ hℓ hz
    exact ⟨h₁, by simpa only [ChenAllResidueRows.stripFive] using h₂⟩

set_option maxHeartbeats 800000 in
example : ∃ c η δ : ℝ, 0 < c ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (((Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
      ((literalNear ⌊c * Real.log (X : ℝ)⌋₊ n).card : ℝ) < (X : ℝ) ^ η / 2).card : ℝ) ≤
        4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨c, η, δ, hc, hη, hδ, hδ₁, T, hT⟩ := ChenNearRightMultiplicity.many_near_pairs_exception_power
  refine ⟨c, η, δ, hc, hη, hδ, hδ₁, T, ?_⟩
  intro X hX
  let z := ChenNearRightRows.sieveCut c X
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n =>
      n % 6 = 4 ∧ ((literalNear z n).card : ℝ) < (X : ℝ) ^ η / 2) ⊆
      (Icc (X + X / 2 + 1) (2 * X)).filter (fun n =>
      n % 6 = 4 ∧ ((ChenNearRightMultiplicity.nearEndpoints z n).card : ℝ) < (X : ℝ) ^ η / 2) := by
    intro n hn
    obtain ⟨hi, hn₆, hBad⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, hn₆, (literal_eq z n) ▸ hBad⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hT X hX)

#print axioms ChenPowerRows.eventually_shared_bad_targets_power
#print axioms ChenNearRightWindow.near_pair_exception_power
#print axioms ChenNearRightMultiplicity.many_near_pairs_exception_power

private noncomputable def literalCentral (X z n : ℕ) : Finset ℕ :=
  (literalNear z n).filter fun q => q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5))

private theorem literalCentral_eq (X z n : ℕ) :
    literalCentral X z n = ChenNearRightAbundance.centralNear X z n := by
  rw [literalCentral, ChenNearRightAbundance.centralNear, literal_eq]

theorem near_abundance_expanded : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
        ((literalCentral X ⌊c * Real.log (X : ℝ)⌋₊ n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨δ, hd, hd₁, hMany⟩ := ChenNearRightAbundance.near_pairs_almost_linear
  refine ⟨δ, hd, hd₁, ?_⟩
  intro ε hε
  obtain ⟨c, hc, T, hT⟩ := hMany ε hε
  refine ⟨c, hc, T, ?_⟩
  intro X hX
  let z := ChenNearRightRows.sieveCut c X
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
      ((literalCentral X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) ⊆
    (ChenPowerRows.window X).filter (fun n =>
      ((ChenNearRightAbundance.centralNear X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) := by
    intro n hn
    obtain ⟨hi, hn₆, hFew⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hn₆⟩, (literalCentral_eq X z n) ▸ hFew⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hT X hX)

#print axioms near_abundance_expanded
#print axioms ChenNearRightCompositeMultiplicity.many_composite_near_pairs_exception_power

theorem near_log_count_expanded : ∃ c K δ : ℝ, 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧
    ∃ X₀ : ℕ, ∀ X ≥ X₀, let z := ⌊c * Real.log (X : ℝ)⌋₊
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
        ((literalCentral X z n).card : ℝ) < K * X /
          ((1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨c, K, δ, hc, hK, hd, hd₁, T, hT⟩ := ChenNearRightLogCount.near_pairs_logarithmic
  refine ⟨c, K, δ, hc, hK, hd, hd₁, T, ?_⟩
  intro X hX
  let z := ChenNearRightRows.sieveCut c X
  let V := K * X / ((1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
      ((literalCentral X z n).card : ℝ) < V) ⊆
    (ChenPowerRows.window X).filter (fun n => ((ChenNearRightAbundance.centralNear X z n).card : ℝ) < V) := by
    intro n hn
    obtain ⟨hi, hn₆, hFew⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hn₆⟩, (literalCentral_eq X z n) ▸ hFew⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hT X hX)

#print axioms ChenNearRightUniformCut.fixed_cut_almost_linear
#print axioms near_log_count_expanded
