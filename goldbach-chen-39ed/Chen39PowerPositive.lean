import QuantRowsToJoint39Final
import Chen39JointFactorCount

/-! Fixed-order almost primes at both extra shifts on distinct genuine
    representations in the exact target window. -/

namespace Chen39PowerPositive

open Filter Finset QuantRowsToJoint39Assembly Chen39JointFactorCount ChenAllResidueRows
open ChenSquareSample ChenSquareSample.BrunCut
open scoped Classical Topology

theorem factor_counts_on_right {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ X : ℕ in atTop,
    ∀ n q, q ∈ fixedPowerRight X n γ →
      (q + 6).primeFactorsList.length ≤ ⌊1 / γ⌋₊ ∧
      (stripFive (q + 8)).primeFactorsList.length ≤ ⌊1 / γ⌋₊ ∧
      (q + 8).primeFactorsList.length ≤ ⌊1 / γ⌋₊ + 1 := by
  filter_upwards [eventually_factor_count_double hγ, eventually_ge_atTop (120 : ℕ)] with X h hX
  intro n q hq
  obtain ⟨hqB, _, _, _, _, _, _, _, _, _, h6, h8, _⟩ := mem_filter.mp hq
  have hq' := (mem_Ioc.mp hqB).2
  have hB : q + 8 ≤ 2 * X := by omega
  have hs : 0 < stripFive (q + 8) := by unfold stripFive; split_ifs <;> omega
  have hd : stripFive (q + 8) ≤ q + 8 :=
    Nat.le_of_dvd (by omega) (ChenSquareTailLarge.stripFive_dvd _)
  have hf := h _ hs (hd.trans hB) h8
  exact ⟨h _ (by omega) (by omega) h6, hf, (omega_eight_le_strip_add_one q).trans (by omega)⟩

/-- No lower-tail assumption occurs in this theorem. The same power cutoff
    and the same q enforce both bounds with factors counted with multiplicity. -/
theorem almost_all_bounded_factors :
    ∃ c γ δ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - δ) ∧
        ∀ n, X + X / 2 < n → n ≤ 2 * X → n % 6 = 4 → n ∉ E →
          let A := fixedPowerRight X n γ
          c * (X : ℝ) / (1 + Real.log X) ^ 6 ≤ (A.card : ℝ) ∧
            ∀ q ∈ A, (n - q) + q = n ∧ Sol39Chen.ChenPrime (n - q) ∧ Sol39Chen.ChenPrime q ∧
              q % 6 = 5 ∧ (q + 8) % 25 ≠ 0 ∧
              (q + 6).primeFactorsList.length ≤ ⌊1 / γ⌋₊ ∧
              (stripFive (q + 8)).primeFactorsList.length ≤ ⌊1 / γ⌋₊ ∧
              (q + 8).primeFactorsList.length ≤ ⌊1 / γ⌋₊ + 1 := by
  obtain ⟨c, γ, ρ, hc, hγ, hρ, h⟩ := QuantRowsToJoint39Final.fixed_power_joint_count
  let δ := min ρ (1 / 2)
  have hd : 0 < δ := lt_min hρ (by norm_num)
  have hd' : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  refine ⟨c, γ, δ, hc, hγ, hd, hd', ?_⟩
  filter_upwards [h, factor_counts_on_right hγ, eventually_ge_atTop (120 : ℕ)] with X hcX hf hX
  obtain ⟨E, hE, hcount⟩ := hcX
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ρ (1 / 2)) 1)
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_left hpow (by positivity)), ?_⟩
  intro n hn hnh hmod hNE A
  refine ⟨hcount n hn hnh hmod hNE, ?_⟩
  intro q hq
  obtain ⟨hqB, _, hcq, hcp, _, _, _, _, hq6, hq25, _, _, _⟩ := mem_filter.mp hq
  have hqb := (mem_Ioc.mp hqB).2
  have hqn : q ≤ n := by omega
  exact ⟨Nat.sub_add_cancel hqn, hcp, hcq, hq6, hq25, hf n q hq⟩

#print axioms factor_counts_on_right
#print axioms almost_all_bounded_factors

end Chen39PowerPositive
