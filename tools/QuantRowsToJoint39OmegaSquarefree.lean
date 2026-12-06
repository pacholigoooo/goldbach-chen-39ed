import QuantRowsToJoint39OmegaFinal
import QuantRowsToJoint39OmegaLarge
import QuantRowsToJoint39Squarefree

/-!
# Full squarefreeness on the logarithmic-factor candidates

The uniform product failure bound is absorbed by the actual six-root
density on the same target. The exceptional set is taken unchanged from
the original relative count.
-/

namespace QuantRowsToJoint39OmegaSquarefree

open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenAllResidueRows ChenNearRightProductSquarefree
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39Omega QuantRowsToJoint39OmegaFinal QuantRowsToJoint39OmegaLarge
open scoped Classical Topology

open private QuantRowsToJoint39OmegaFinal.original_scale_tends from QuantRowsToJoint39OmegaFinal
open private QuantRowsToJoint39Squarefree.eventually_failure_half from QuantRowsToJoint39Squarefree

noncomputable def fullSquarefreeBoundedJoint (N T w Y K : ℕ) : Finset ℕ :=
  (boundedJoint N T w Y K).filter fun q => Squarefree (fullProduct T q)

private theorem density_at_original_scale :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ Q ≥ 2, ∀ T : ℕ,
      let B := 3 * (3 * X / 5)
      A / (1 + Real.log (X : ℝ)) ^ 6 ≤ density (rightRoots T) (smallCut B Q) := by
  obtain ⟨A, hA, hDen⟩ := eventually_density_log
  refine ⟨A / 2 ^ 6, by positivity, ?_⟩
  filter_upwards [QuantRowsToJoint39OmegaFinal.original_scale_tends.eventually hDen,
    eventually_ge_atTop (120 : ℕ)] with
    X hDen hX Q hQ T B
  have hB : 1 < B := by dsimp only [B]; omega
  have hBX : B ≤ 3 * X := by dsimp only [B]; omega
  have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hα : 2 * rankAlpha Q ≤ 1 := by
    unfold rankAlpha
    rw [← mul_div_assoc, mul_one]
    have hQpos : (0 : ℝ) < Q := zero_lt_two.trans_le hQ'
    exact (div_le_one (pow_pos hQpos 3)).mpr (hQ'.trans (by
      simpa only [pow_one] using
        (pow_le_pow_right₀ (one_le_two.trans hQ') (show 1 ≤ (3 : ℕ) by decide))))
  have hwB : smallCut B Q ≤ B := by
    unfold smallCut powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hB.le) hα).trans_eq (Real.rpow_one _))
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hXLog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hBLog : 0 < Real.log (B : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hB)
  have hLog : Real.log (B : ℝ) ≤ 2 * (1 + Real.log (X : ℝ)) := by
    have h := Real.log_le_log hBpos (show (B : ℝ) ≤ 3 * (X : ℝ) by exact_mod_cast hBX)
    rw [Real.log_mul (by norm_num) hXpos.ne'] at h
    have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith only [h, h₃, hXLog]
  apply le_trans _ (hDen T (smallCut B Q) hwB)
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left hA.le (pow_pos hBLog 6) (pow_le_pow_left₀ hBLog.le hLog 6)

/-- The logarithmic factor bound, two large prime divisors, and
    squarefreeness of the entire raw product hold on the same subset of
    genuine candidates, with the original exceptional targets. -/
theorem original_rank_log_joint_full_squarefree_count :
    ∃ (c₀ : ℝ) (b' D K₀ : ℕ), 0 < c₀ ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q b'
        let ρ := savingExponent (rankAlpha Q) / 2
        let K := logFactorCap K₀ D Q
        1 ≤ Q ∧ 0 < γ ∧ 0 < ρ ∧ γ < 1 / (2 * (K : ℝ)) ∧
        ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
          (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
          ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
            let N := 3 * X / 5
            let B := 3 * N
            let w := smallCut B Q
            let Y := powerFloor B γ
            let S := fullSquarefreeBoundedJoint N T w Y K
            S ⊆ fixedPowerRight X T γ ∧
              ((boundedJoint N T w Y K).card : ℝ) / 2 ≤ (S.card : ℝ) ∧
              ((c₀ * rankAlpha Q ^ 2)^2 / 1209600) * (X : ℝ) * density (rightRoots T) w ≤
                (S.card : ℝ) ∧
              ∀ q ∈ S, Squarefree (fullProduct T q) ∧ jointFactors q < K ∧
                (q + 6).primeFactorsList.length + (q + 8).primeFactorsList.length ≤ K ∧
                ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r ∣ q + 6 ∧ s ∣ stripFive (q + 8) ∧
                  (B : ℝ) ^ (1 / (2 * (K : ℝ))) ≤ (r : ℝ) ∧
                  (B : ℝ) ^ (1 / (2 * (K : ℝ))) ≤ (s : ℝ) ∧
                  ((B : ℝ) ^ (1 / (K : ℝ)) ≤ (r : ℝ) ∨ (B : ℝ) ^ (1 / (K : ℝ)) ≤ (s : ℝ)) := by
  obtain ⟨c₀, b', D, K₀, hc₀, hOriginal⟩ := original_rank_log_joint_count
  obtain ⟨A, hA, hDensity⟩ := density_at_original_scale
  refine ⟨c₀, b', D, K₀, hc₀, ?_⟩
  filter_upwards [hOriginal, eventually_mask_lt_inverse_factor_cap K₀ D b',
    eventually_ge_atTop (2 : ℕ)] with Q hOriginal hRange hQ₂
  intro γ ρ K
  obtain ⟨hQ, hγ, hρ, hMain⟩ := hOriginal
  let a := (c₀ * rankAlpha Q ^ 2)^2 / 604800
  have ha : 0 < a := by unfold a rankAlpha; positivity
  have hLoss := QuantRowsToJoint39Squarefree.eventually_failure_half hγ (show 0 < a * A by positivity)
  refine ⟨hQ, hγ, hρ, hRange.2, ?_⟩
  filter_upwards [hMain, hDensity, hLoss, eventually_ge_atTop (125 : ℕ)] with
    X hMain hDensity hLoss hX
  obtain ⟨E, hE, hCount⟩ := hMain
  refine ⟨E, hE, ?_⟩
  intro T hTlo hThi hTmod hGood N B w Y S
  let Old := boundedJoint N T w Y K
  let V := density (rightRoots T) w
  have hD : A / (1 + Real.log (X : ℝ)) ^ 6 ≤ V := hDensity Q hQ₂ T
  obtain ⟨hSubset, hLower⟩ := hCount T hTlo hThi hTmod hGood
  change Old ⊆ fixedPowerRight X T γ at hSubset
  change a * (X : ℝ) * V ≤ (Old.card : ℝ) at hLower
  have hBadSub : Old.filter (fun q => ¬ Squarefree (fullProduct T q)) ⊆
      (fixedPowerRight X T γ).filter (fun q => ¬ Squarefree (fullProduct T q)) :=
    monotone_filter_left _ hSubset
  have hBad : ((Old.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
      (a / 2) * (X : ℝ) * V := calc
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hBadSub)
    _ ≤ ((a * A) / 2) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 := hLoss T (by omega) hThi
    _ = (a / 2) * (X : ℝ) * (A / (1 + Real.log (X : ℝ)) ^ 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hPart : (S.card : ℝ) +
      ((Old.filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) = (Old.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := Old) (fun q => Squarefree (fullProduct T q))
  have hS : S ⊆ Old := filter_subset ..
  have hHalf : (a / 2) * (X : ℝ) * V = (a * (X : ℝ) * V) / 2 := by ring
  rw [hHalf] at hBad
  refine ⟨hS.trans hSubset, by linarith only [hPart, hBad, hLower], ?_, ?_⟩
  · have hNorm : (c₀ * rankAlpha Q ^ 2) ^ 2 / 1209600 = a / 2 := by unfold a; ring
    change ((c₀ * rankAlpha Q ^ 2)^2 / 1209600) * (X : ℝ) * V ≤ (S.card : ℝ)
    rw [hNorm, hHalf]
    linarith only [hPart, hBad, hLower]
  intro q hq
  obtain ⟨hqOld, hqSquarefree⟩ := mem_filter.mp hq
  have hN : 75 ≤ N := by unfold N; omega
  have hK : jointFactors q < K := (mem_filter.mp hqOld).2
  have hRaw : (q + 6).primeFactorsList.length + (q + 8).primeFactorsList.length ≤ K := by
    have hExtra := Chen39JointFactorCount.omega_eight_le_strip_add_one q
    unfold jointFactors at hK
    omega
  exact ⟨hqSquarefree, hK, hRaw, bounded_joint_large_distinct_primes hN hqOld⟩

#print axioms original_rank_log_joint_full_squarefree_count

end QuantRowsToJoint39OmegaSquarefree
