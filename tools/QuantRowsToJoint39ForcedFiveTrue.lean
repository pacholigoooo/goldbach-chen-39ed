import QuantRowsToJoint39ForcedFiveSupply

/-! Quantitative necessary supply on the forced-five branch, conditional on
the actual adjusted mass in a prescribed target row. -/

namespace QuantRowsToJoint39ForcedFiveTrue

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39Squarefree
open QuantRowsToJoint39ForcedFiveSupply
open Sol39Chen
open scoped Classical Topology
noncomputable section

open private QuantRowsToJoint39ForcedFiveSupply.eventual_exception_bound from
  QuantRowsToJoint39ForcedFiveSupply

theorem projected_true_witness {X r b : ℕ} {γ : ℝ} (hY : 7 ≤ powerFloor X γ)
    (hrow : r % 30 = 16 ∨ r % 30 = 4)
    (hb : b ∈ cofactorProjection X r (fun n => Chen39FiveAdjustedWeight.successes X n γ)) :
    ∃ n ∈ targetRow X r,
      let q := 5 * b - 8
      q ∈ Chen39FiveAdjustedWeight.successes X n γ ∧
      3 * X / 5 < q ∧ q ≤ 2 * (3 * X / 5) ∧
      IsChen q ∧ IsChen (n - q) ∧ b.Prime ∧ q.Prime ∧ (5 * b - 2).Prime := by
  obtain ⟨q, hq, hqb⟩ := mem_image.mp hb
  obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
  have hnres : n % 210 = r := (mem_filter.mp hn).2
  have hrow' : n % 30 = 16 ∨ n % 30 = 4 := by
    have he : n % 30 = r % 30 := by omega
    simpa only [he] using hrow
  obtain ⟨hqeq, hbPrime, hqPrime, h6Prime⟩ := cofactor_primes_of_success hY hrow' hq
  rw [hqb] at hqeq hbPrime hqPrime h6Prime
  have hf : q ∈ fixedPowerRight X n γ := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨hqI, _, hqC, hpC, _⟩ := mem_filter.mp (show q ∈ jointRight
    (3 * X / 5) n (powerFloor X γ) (powerFloor X γ) from hf)
  obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hqI
  exact ⟨n, hn, hqeq ▸ hq, hqeq ▸ hLo, hqeq ▸ hHi,
    hqeq ▸ hqC, hqeq ▸ hpC, hbPrime, hqPrime, h6Prime⟩

theorem projected_true_slots {X : ℕ} {γ : ℝ} (hY : 7 ≤ powerFloor X γ) :
    (∀ b ∈ cofactorProjection X 16 (fun n => Chen39FiveAdjustedWeight.successes X n γ),
      b % 210 = 131) ∧
    (∀ b ∈ cofactorProjection X 106 (fun n => Chen39FiveAdjustedWeight.successes X n γ),
      b % 210 = 71 ∨ b % 210 = 191) := by
  have hSlot {r b : ℕ}
      (hb : b ∈ cofactorProjection X r (fun n => Chen39FiveAdjustedWeight.successes X n γ)) :
      (r = 16 → b % 210 = 131) ∧
        (r = 106 → b % 210 = 71 ∨ b % 210 = 191) := by
    obtain ⟨q, hq, hqb⟩ := mem_image.mp hb
    obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
    have hnres : n % 210 = r := (mem_filter.mp hn).2
    have hf : q ∈ fixedPowerRight X n γ := (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨hA, hB⟩ := disjoint_slots hY hf
    exact ⟨fun hr => hqb ▸ hA (hnres.trans hr), fun hr => hqb ▸ hB (hnres.trans hr)⟩
  exact ⟨fun _ hb => (hSlot hb).1 rfl, fun _ hb => (hSlot hb).2 rfl⟩

private theorem count_of_positive_mass {X n : ℕ} {γ : ℝ} (hX : 120 ≤ X) (hγ : 0 ≤ γ)
    (hMass : 0 < Chen39FiveAdjustedWeight.mass X n γ) :
    1 ≤ ((Chen39FiveAdjustedWeight.successes X n γ).card : ℝ) := by
  have hBound := (Chen39FiveAdjustedWeight.mass_comparison hX n hγ).2
  have hPos := hMass.trans_le hBound
  have hCard : 0 < ((Chen39FiveAdjustedWeight.successes X n γ).card : ℝ) :=
    pos_of_mul_pos_right hPos (by positivity)
  have hNat : 0 < (Chen39FiveAdjustedWeight.successes X n γ).card := by exact_mod_cast hCard
  exact Nat.cast_le.mpr hNat

/-- An exception bound and mere positivity of the adjusted mass on a row
would already produce a logarithm-squared number of distinct cofactors
with the three prescribed prime values in each large physical block. -/
theorem true_supply_of_positive_mass {γ ρ A : ℝ} {r : ℕ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (hr : r < 210) (hrow : r % 30 = 16 ∨ r % 30 = 4)
    (hMass : ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ A * (X : ℝ)^(1-ρ) ∧
      ∀ n ∈ targetRow X r \ E, 0 < Chen39FiveAdjustedWeight.mass X n γ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      k * (1 + Real.log X)^2 ≤
        ((cofactorProjection X r (fun n => Chen39FiveAdjustedWeight.successes X n γ)).card : ℝ) := by
  obtain ⟨C, hC, hProj⟩ := project_row_counts hγ
  refine ⟨1 / C, by positivity, ?_⟩
  filter_upwards [hMass, hProj, QuantRowsToJoint39ForcedFiveSupply.eventual_exception_bound (A := A) hρ,
    eventually_ge_atTop (120 : ℕ)] with X hMass hProj hBudget hX
  obtain ⟨E, hE, hMass⟩ := hMass
  have h := hProj r hr hrow E (hE.trans hBudget)
    (fun n => Chen39FiveAdjustedWeight.successes X n γ)
    (fun n => (filter_subset _ _).trans
      (show squarefreeFixedPowerRight X n γ ⊆ fixedPowerRight X n γ from filter_subset _ _))
    1 (by norm_num) (fun n hn => count_of_positive_mass hX hγ.le (hMass n hn))
  convert h using 1
  ring

private theorem count_of_quantitative_mass {X n : ℕ} {a γ : ℝ} (hX : 120 ≤ X) (hγ : 0 ≤ γ)
    (hMass : a * (X : ℝ) / (1 + Real.log X)^2 ≤ Chen39FiveAdjustedWeight.mass X n γ) :
    (a / 2) * (X : ℝ) / (1 + Real.log X)^6 ≤
      ((Chen39FiveAdjustedWeight.successes X n γ).card : ℝ) := by
  let L := 1 + Real.log (X : ℝ)
  let R : ℝ := (Chen39FiveAdjustedWeight.successes X n γ).card
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_natCast_nonneg X]
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log ((2 * X : ℕ) : ℝ) ≤ L := by
    push_cast
    rw [Real.log_mul (by norm_num) hx.ne']
    dsimp [L]
    have hTwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith only [hTwo]
  have hBound := (Chen39FiveAdjustedWeight.mass_comparison hX n hγ).2
  have hCoef : 2 * Real.log ((2 * X : ℕ) : ℝ)^4 ≤ 2 * L^4 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 4) (by norm_num)
  have h := (hMass.trans hBound).trans
    (mul_le_mul_of_nonneg_right hCoef (show 0 ≤ R by dsimp [R]; positivity))
  have hMul := (div_le_iff₀ (sq_pos_of_pos hL)).mp h
  apply (div_le_iff₀ (pow_pos hL 6)).mpr
  change (a / 2) * X ≤ R * L^6
  calc
    _ = a * (X : ℝ) / 2 := by ring
    _ ≤ ((2 * L^4 * R) * L^2) / 2 := div_le_div_of_nonneg_right hMul (by norm_num)
    _ = _ := by ring

/-- At the logarithm-two scale for the true weighted mass, the necessary
one-dimensional supply on this target row has order at least X/log⁴ X. -/
theorem true_supply_of_quantitative_mass {a γ ρ A : ℝ} {r : ℕ}
    (ha : 0 < a) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hr : r < 210) (hrow : r % 30 = 16 ∨ r % 30 = 4)
    (hMass : ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ A * (X : ℝ)^(1-ρ) ∧
      ∀ n ∈ targetRow X r \ E,
        a * (X : ℝ) / (1 + Real.log X)^2 ≤ Chen39FiveAdjustedWeight.mass X n γ) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      k * (X : ℝ) / (1 + Real.log X)^4 ≤
        ((cofactorProjection X r (fun n => Chen39FiveAdjustedWeight.successes X n γ)).card : ℝ) := by
  obtain ⟨C, hC, hProj⟩ := project_row_counts hγ
  refine ⟨a / (2 * C), by positivity, ?_⟩
  filter_upwards [hMass, hProj, QuantRowsToJoint39ForcedFiveSupply.eventual_exception_bound (A := A) hρ,
    eventually_ge_atTop (120 : ℕ)] with X hMass hProj hBudget hX
  obtain ⟨E, hE, hMass⟩ := hMass
  let L := 1 + Real.log (X : ℝ)
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_natCast_nonneg X]
  let H := (a / 2) * (X : ℝ) / L^6
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have h := hProj r hr hrow E (hE.trans hBudget)
    (fun n => Chen39FiveAdjustedWeight.successes X n γ)
    (fun n => (filter_subset _ _).trans
      (show squarefreeFixedPowerRight X n γ ⊆ fixedPowerRight X n γ from filter_subset _ _))
    H hH (fun n hn => count_of_quantitative_mass hX hγ.le (hMass n hn))
  convert h using 1
  change a / (2 * C) * (X : ℝ) / L^4 = ((a / 2) * (X : ℝ) / L^6) * L^2 / C
  field_simp [hL.ne', hC.ne']

#print axioms projected_true_witness
#print axioms projected_true_slots
#print axioms true_supply_of_positive_mass
#print axioms true_supply_of_quantitative_mass

end
end QuantRowsToJoint39ForcedFiveTrue