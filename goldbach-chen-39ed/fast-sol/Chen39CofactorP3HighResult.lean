import Chen39ThreeFactorSquarefree
import Chen39CofactorP3HighRough
import Chen39CofactorP3HighSquarefree

namespace Chen39CofactorP3HighResult

open Filter Finset Chen39CofactorP3Radii Chen39CofactorP3Witness
open Chen39CofactorP3HighRough Chen39CofactorP3HighSquarefree
open Chen39CofactorP4Hybrid Chen39CofactorChenCore Chen39CofactorChenSquarefree
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment ChenNearRightProductSquarefree
open scoped Classical Topology
noncomputable section

open private Chen39CofactorP3Witness.low_exponent_le_one from Chen39CofactorP3Witness

def highWitnesses (X n Z w : ℕ) : Finset ℕ :=
  (Chen39CofactorChenCore.chenFiber X n w (rightHigh X Z)).filter
    (fun q => Squarefree (fullProduct n q))

theorem lower_cut_ge_four_over_twenty_seven (X : ℕ) :
    (X : ℝ) ^ (4 / 27 : ℝ) ≤ (lowerCut (richertBase X) : ℝ) := calc
  _ = ((X : ℝ) ^ (1 / 108 : ℝ)) ^ (16 : ℕ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
    norm_num
  _ ≤ _ := by
    unfold lowerCut richertBase
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _

/-- Each retained integer still lies in the original squarefree witness
set and has no prime factor of q+6 below the high cutoff. -/
theorem high_witness_membership {X n Z w q : ℕ} (hq : q ∈ highWitnesses X n Z w) :
    q ∈ fullSquarefreeChen X n Z w ∧
      ∀ r : ℕ, r.Prime → r ∣ q + 6 → (X : ℝ) ^ (4 / 27 : ℝ) ≤ (r : ℝ) := by
  obtain ⟨hChen, hSq⟩ := mem_filter.mp hq
  obtain ⟨hRight, hLeft⟩ := mem_filter.mp hChen
  obtain ⟨hCofactor, hHigh⟩ := mem_rightHigh.mp hRight
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hCofactor, hLeft⟩, hSq⟩, ?_⟩
  intro r hPrime hDiv
  exact (lower_cut_ge_four_over_twenty_seven X).trans
    (Nat.cast_le.mpr (hHigh r (Nat.mem_primeFactors.mpr ⟨hPrime, hDiv, by omega⟩)))

theorem unconditional_high_three_factor :
    ∃ (K Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent K)
        let w := smallCut (3 * Chen39CofactorChenCore.scale X) Q
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ hardTargets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((highWitnesses X n Z w).card : ℝ) := by
  obtain ⟨K, hK⟩ := Chen39ThreeFactorSquarefree.unconditionally_charged
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hTransfer⟩ := squarefree_chen_fibers_of_relative_supply
    (lowExponent_pos K) (Chen39CofactorP3Witness.low_exponent_le_one K) rightHigh_subset
    (relative_rough_supply_of_uniform_charged_mass K hK)
  obtain ⟨v, hv, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1 : ℝ)
  refine ⟨K, Q, c * v, ρ, hα, mul_pos hc hv, hρ, hρ₁, ?_⟩
  filter_upwards [hTransfer, hLog, eventually_ge_atTop (2 : ℕ)] with X hTransfer hLog hX Z w
  obtain ⟨_, hwZ, E, hE, hGood⟩ := hTransfer
  have hRealX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hZX : Z ≤ X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hRealX (Chen39CofactorP3Witness.low_exponent_le_one K)
  refine ⟨E, hE, ?_⟩
  intro n hn hne
  have hD := hDensity X n w hX (hwZ.trans hZX) hLog
  calc
    c * v * (X : ℝ) / Real.log (X : ℝ) ^ 6 =
        (c * (X : ℝ)) * (v / Real.log (X : ℝ) ^ 6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD (by positivity)).trans ((hGood n hn hne).1)

#print axioms lower_cut_ge_four_over_twenty_seven
#print axioms high_witness_membership
#print axioms unconditional_high_three_factor

end
end Chen39CofactorP3HighResult
