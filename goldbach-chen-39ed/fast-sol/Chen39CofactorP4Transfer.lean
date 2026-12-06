import Chen39CofactorP4Supply

namespace Chen39CofactorP4Transfer

open Finset Filter Chen39CofactorP4Supply Chen39CofactorP4Hybrid
open Chen39CofactorRoughTransfer Chen39CofactorPrimeSieve Chen39CofactorChenCore
open Chen39CofactorRankDebit QuantRowsToJoint39Auxiliary
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology
noncomputable section

open private Chen39CofactorRoughTransfer.fixed_prime_right_clean from Chen39CofactorRoughTransfer

def p4Right (K X : ℕ) : Finset ℕ := (fixedPrimeRight X (lowCut X K)).filter (fun q =>
  (q + 6).primeFactorsList.length ≤ 4 ∧
    ∀ p ∈ (q + 6).primeFactorsList, hybridBase X ^ 5 ≤ p)

theorem mem_p4_right {K X q : ℕ} : q ∈ p4Right K X ↔
    q ∈ fixedPrimeRight X (lowCut X K) ∧ (q + 6).primeFactorsList.length ≤ 4 ∧
      ∀ p ∈ (q + 6).primeFactorsList, hybridBase X ^ 5 ≤ p := by
  simp only [p4Right, mem_filter]

theorem p4_cofactor_card_le_row {X n K w : ℕ} (hX : 480 ≤ X) (hn : n ∈ hardTargets X)
    (hw : w ≤ lowCut X K) :
    (p4Cofactors X n (lowCut X K) (hybridBase X ^ 5)).card ≤ (roughRow (p4Right K X) X n w).card := by
  let A := p4Cofactors X n (lowCut X K) (hybridBase X ^ 5)
  let y := lowCut X K
  have hU (u : ℕ) (hu : u ∈ A) : u ∈ cofactorWindow X :=
    (mem_rough_prime_cofactors.mp (mem_p4_cofactors.mp hu).1).1
  have hWin : n ∈ ChenPowerRows.window X := (mem_filter.mp hn).1
  have hInj : Set.InjOn rightOf (↑A : Set ℕ) := by
    intro u hu v hv he
    have hUeq := (cofactor_physical hX hWin (hU u hu)).2.2.2.1
    have hVeq := (cofactor_physical hX hWin (hU v hv)).2.2.2.1
    change rightOf u = rightOf v at he
    change rightOf u + 8 = 5 * u at hUeq
    change rightOf v + 8 = 5 * v at hVeq
    omega
  rw [← card_image_of_injOn hInj]
  apply card_le_card
  intro q hq
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
  obtain ⟨hqN, hqI, hpI, hEq, _⟩ := cofactor_physical hX hWin (hU u hu)
  obtain ⟨hRough, hP4, hFac⟩ := mem_p4_cofactors.mp hu
  obtain ⟨hFirst, hp, hp₂⟩ := mem_filter.mp hRough
  have hShift : rightOf u + 6 = 5 * u - 2 := by omega
  have hRight : rightOf u ∈ p4Right K X := by
    exact mem_p4_right.mpr ⟨mem_image.mpr ⟨u, hFirst, rfl⟩, by rwa [hShift], by rwa [hShift]⟩
  exact mem_rough_row.mpr ⟨hRight, hqN, hqI, hpI, clean_mono hw hp, clean_mono hw hp₂⟩

theorem almost_all_hard_p4_with_chen_left :
    ∃ (K Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ lowCut X K ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ hardTargets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((chenRow (p4Right K X) X n w).card : ℝ) := by
  obtain ⟨K, a, ha, hSieve⟩ := eventually_p4_cofactor_supply
  let κ := lowExponent K
  have hκ : 0 < κ := lowExponent_pos K
  have hκ₁ : κ ≤ 1 := by
    dsimp [κ, lowExponent]
    exact (div_le_one (by positivity)).mpr (by nlinarith only [Nat.cast_nonneg (α := ℝ) K])
  obtain ⟨c, hc, hCompare⟩ := Chen39CofactorDensityScale.eventually_original_commonDensity_lower hκ₁
  have hModel : CommonDensitySupply (p4Right K) := by
    refine ⟨a * c, by positivity, ?_⟩
    filter_upwards [eventually_small_cut_exponent hκ, eventually_ge_atTop (1 : ℕ)] with Q hQCut hQ
    have hQpos : 0 < Q := by omega
    have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
    have hCut : 2 * rankAlpha Q < κ := by linarith only [hQCut, hα]
    filter_upwards [hCompare Q hQpos hCut, hSieve, eventually_ge_atTop (480 : ℕ)] with X hComp hSieve hX n hn w
    obtain ⟨hw, hV⟩ := hComp n
    calc
      _ = (a * (X : ℝ)) * (c * rankAlpha Q ^ 6 * density (rightRoots n) w) := by ring
      _ ≤ (a * (X : ℝ)) * density (rightRoots n) (lowCut X K) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ _ := (hSieve n hn).trans (Nat.cast_le.mpr (p4_cofactor_card_le_row hX hn hw))
  have hRight : ∀ᶠ X : ℕ in atTop, p4Right K X ⊆ Ioc (scale X) (2 * scale X) ∧
      ∀ q ∈ p4Right K X, RightClean (powerFloor X κ) q := by
    filter_upwards [eventually_ge_atTop (480 : ℕ)] with X hX
    exact ⟨fun _ hq => (fixed_prime_right_support hX (mem_p4_right.mp hq).1).1,
      fun _ hq => Chen39CofactorRoughTransfer.fixed_prime_right_clean hX (mem_p4_right.mp hq).1⟩
  obtain ⟨Q, c₁, ρ, hQ, hc₁, hρ, hρ₁, hGood⟩ := chens_of_common_density_supply hκ hRight hModel
  obtain ⟨c₂, hc₂, hD⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  refine ⟨K, Q, c₁ * c₂, ρ, hQ, by positivity, hρ, hρ₁, ?_⟩
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hGood, hLog, eventually_ge_atTop (2 : ℕ), Chen39CofactorP4Scale.eventually_hybrid_window K] with
    X hGood hLog hX hWindow w
  obtain ⟨hLeft, hw, E, hE, hCard⟩ := hGood
  obtain ⟨_, hy, hz⟩ := hWindow
  have hCut : w ≤ X := ((hw.trans hy).trans (Nat.sub_le ..)).trans (hz.trans (Nat.div_le_self ..))
  refine ⟨hLeft, hw, E, hE, ?_⟩
  intro n hn hN
  have hLow := hD X n w hX hCut hLog
  calc
    _ = (c₁ * (X : ℝ)) * (c₂ / Real.log (X : ℝ) ^ 6) := by ring
    _ ≤ (c₁ * (X : ℝ)) * density (rightRoots n) w := mul_le_mul_of_nonneg_left hLow (by positivity)
    _ ≤ _ := hCard n hn hN

#print axioms almost_all_hard_p4_with_chen_left

end
end Chen39CofactorP4Transfer
