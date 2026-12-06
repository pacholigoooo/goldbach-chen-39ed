import QuantRowsToJoint39MarkedFinal
import Chen39FiveAdjustedWeight

/-! The true four-anchor weight on the same-window double-failure set.
The two missing right tests vanish exactly on a set of linear anchor mass. -/

namespace QuantRowsToJoint39MarkedWeights

open Finset Filter ArithmeticFunction
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenNearRightProductSquarefree
open QuantRowsToJoint39WideWheel QuantRowsToJoint39Intersection QuantRowsToJoint39MarkedOverlap
open Chen39SymmetricSquareSieve
open scoped Classical
noncomputable section

open private Chen39FiveAdjustedWeight.log_prime_factor Chen39FiveAdjustedWeight.two_lower
  from Chen39FiveAdjustedWeight
open private Chen39SymmetricSquareSieve.chenWeight_nonneg
  Chen39SymmetricSquareSieve.lambda_prime_of_squarefree
  Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_support
  from Chen39SymmetricSquareSieve

def anchorWeight (T q : ℕ) : ℝ :=
  chenWeight (T - q) * chenWeight q

def rightWeight (q : ℕ) : ℝ :=
  vonMangoldt (q + 6) * lambdaTwo (q + 8)

theorem anchorWeight_nonneg (T q : ℕ) : 0 ≤ anchorWeight T q :=
  mul_nonneg (Chen39SymmetricSquareSieve.chenWeight_nonneg _)
    (Chen39SymmetricSquareSieve.chenWeight_nonneg _)

private theorem point_chen_weight_lower {X t : ℕ} {γ : ℝ} (hX : 0 < X) (hγ : 0 ≤ γ)
    (ht : IsChen t) (hsf : Squarefree (t+2))
    (h₀ : Clean (powerFloor X γ) t) (h₂ : Clean (powerFloor X γ) (t+2)) :
    (γ * Real.log X)^3 ≤ chenWeight t := by
  let l := γ * Real.log X
  have hl : 0 ≤ l := mul_nonneg hγ (Real.log_natCast_nonneg _)
  have hPrime : t.Prime := ht.1
  have hLog : l ≤ Real.log t := Chen39FiveAdjustedWeight.log_prime_factor
    hX hPrime (dvd_refl _) h₀
  have hTwo : l^2 ≤ lambdaTwo (t+2) :=
    Chen39FiveAdjustedWeight.two_lower hX hγ (by omega) hsf h₂ ht.2
  rw [chenWeight,vonMangoldt_apply_prime hPrime]
  calc
    l^3 = l*l^2 := by ring
    _ ≤ _ := mul_le_mul hLog hTwo (sq_nonneg _) (Real.log_natCast_nonneg _)

theorem anchor_weight_lower {X T b q : ℕ} {γ : ℝ} (hX : 0 < X) (hγ : 0 ≤ γ)
    (hq : q ∈ wideSquarefreeFixedPowerRight X T γ b) :
    (γ * Real.log X)^6 ≤ anchorWeight T q := by
  obtain ⟨hqS,hpSF⟩ := mem_filter.mp hq
  obtain ⟨_,_,hqChen,hpChen,hq₀,hq₂,hp₀,hp₂,_⟩ := mem_filter.mp
    (show q ∈ wideJointRight (3*X/5) T (powerFloor X γ) (powerFloor X γ) b from hqS)
  have hLD : T-q+2 ∣ fullProduct T q := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hRD : q+2 ∣ fullProduct T q :=
    (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have hL := point_chen_weight_lower hX hγ hpChen (hpSF.squarefree_of_dvd hLD) hp₀ hp₂
  have hR := point_chen_weight_lower hX hγ hqChen (hpSF.squarefree_of_dvd hRD) hq₀ hq₂
  rw [show (6:ℕ) = 3+3 by decide, pow_add]
  exact mul_le_mul hL hR (pow_nonneg (mul_nonneg hγ (Real.log_natCast_nonneg _)) 3)
    (Chen39SymmetricSquareSieve.chenWeight_nonneg _)

theorem double_failure_weights_zero {X T b q : ℕ} {γ : ℝ}
    (hq : q ∈ doubleFailure (wideSquarefreeFixedPowerRight X T γ b)) :
    vonMangoldt (q+6) = 0 ∧ lambdaTwo (q+8) = 0 := by
  obtain ⟨hqS,h₆,h₈⟩ := mem_filter.mp hq
  have hSF : Squarefree (fullProduct T q) := (mem_filter.mp hqS).2
  have hD : (q+6)*(q+8) ∣ fullProduct T q :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hSF₆ := hSF.squarefree_of_dvd ((dvd_mul_right _ _).trans hD)
  have hSF₈ := hSF.squarefree_of_dvd ((dvd_mul_left _ _).trans hD)
  exact ⟨le_antisymm (le_of_not_gt fun h =>
    h₆ (Chen39SymmetricSquareSieve.lambda_prime_of_squarefree hSF₆ h)) vonMangoldt_nonneg,
    le_antisymm (le_of_not_gt fun h => h₈ (Chen39SymmetricSquareSieve.lambdaTwo_support hSF₈ h))
      (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)⟩

theorem same_window_zero_weight_mass :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050^2*(X:ℝ)^(1-ρ) ∧
          ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T ∉ E →
            ∀ b, compatibleRow T b → b%30=17 →
              c*(X:ℝ) ≤
                ∑ q ∈ doubleFailure (wideSquarefreeFixedPowerRight X T γ b), anchorWeight T q := by
  obtain ⟨d,γ,ρ,hd,hγ,hρ,hρ₁,hCount⟩ := same_window_double_failure_count
  refine ⟨d*γ^6/64,γ,ρ,by positivity,hγ,hρ,hρ₁,?_⟩
  have hLogAtTop : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hCount,hLogAtTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with X hCount hLog hX
  obtain ⟨E,hE,hMass⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hLo hHi hGood b hRow hForced
  let L := Real.log (X:ℝ)
  let D := doubleFailure (wideSquarefreeFixedPowerRight X T γ b)
  have hL : 0 < L := zero_lt_one.trans_le hLog
  have hD : d*(X:ℝ)/(1+L)^6 ≤ (D.card:ℝ) := hMass T hLo hHi hGood b hRow hForced
  calc
    _ = (γ*L)^6 * (d*(X:ℝ)/(2*L)^6) := by
      rw [mul_pow,mul_pow]
      field_simp [hL.ne']
      norm_num
    _ ≤ (γ*L)^6 * (d*(X:ℝ)/(1+L)^6) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hLog]) _
    _ ≤ (γ*L)^6 * (D.card:ℝ) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ∑ q ∈ D, (γ*L)^6 := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun q hq =>
      anchor_weight_lower (by omega : 0 < X) hγ.le (mem_filter.mp hq).1

/-- On the exact same candidate family, a predictor having a positive floor
on the double-failure set pays a linear absolute weighted error. -/
theorem same_window_positive_predictor_cost :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050^2*(X:ℝ)^(1-ρ) ∧
          ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T ∉ E →
            ∀ b, compatibleRow T b → b%30=17 →
              ∀ (F : ℕ → ℝ) (β : ℝ), 0 ≤ β →
                let S := wideSquarefreeFixedPowerRight X T γ b
                (∀ q ∈ doubleFailure S, β ≤ F q) →
                c*β*(X:ℝ) ≤ ∑ q ∈ S, anchorWeight T q * |F q - rightWeight q| := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hρ₁,hMass⟩ := same_window_zero_weight_mass
  refine ⟨c,γ,ρ,hc,hγ,hρ,hρ₁,?_⟩
  filter_upwards [hMass] with X hMass
  obtain ⟨E,hE,hMass⟩ := hMass
  refine ⟨E,hE,?_⟩
  intro T hLo hHi hGood b hRow hForced F β hβ S hF
  let D := doubleFailure S
  have hD : D ⊆ S := filter_subset _ _
  calc
    _ = β*(c*(X:ℝ)) := by ring
    _ ≤ β * (∑ q ∈ D, anchorWeight T q) :=
      mul_le_mul_of_nonneg_left (hMass T hLo hHi hGood b hRow hForced) hβ
    _ = ∑ q ∈ D, anchorWeight T q * β := by
      rw [mul_comm, sum_mul]
    _ ≤ ∑ q ∈ D, anchorWeight T q * |F q - rightWeight q| := by
      apply sum_le_sum
      intro q hq
      have hZ := double_failure_weights_zero hq
      rw [rightWeight,hZ.1,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left ((hF q hq).trans (le_abs_self _)) (anchorWeight_nonneg _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hD fun q _ _ =>
      mul_nonneg (anchorWeight_nonneg _ _) (abs_nonneg _)

#print axioms anchor_weight_lower
#print axioms double_failure_weights_zero
#print axioms same_window_zero_weight_mass
#print axioms same_window_positive_predictor_cost

end
end QuantRowsToJoint39MarkedWeights
