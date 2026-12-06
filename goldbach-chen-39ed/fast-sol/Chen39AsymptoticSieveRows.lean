import Chen39P10ShapeTrims
import Batteries.Tactic.OpenPrivate

/-! The divisor rows use the actual Chen support and the shared six-root
density. The bound is the crude divisibility hypothesis of the asymptotic
sieve, with the analytic supply kept as the existing relative hypothesis. -/

namespace Chen39AsymptoticSieveRows

open Finset Filter Chen39CofactorChenCore Chen39P10ShapeTrims Chen39P11QuotientOmega
open Chen39TrueChenShiftTransfer Chen39CofactorCommonDensity
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

open private shiftedRoots shiftedRoots_card shiftedRoots_mass shiftedRoots_density shifted_sifted
  from QuantRowsToJoint39FourMoment
open private eventually_density_floor from QuantRowsToJoint39Moment

def shiftStock (a b X n Z : ℕ) : Finset ℕ :=
  (roughFiber X n Z (narrowRights a b X Z)).image (fun q => q + 6)

theorem shift_stock_card (a b X n Z : ℕ) :
    (shiftStock a b X n Z).card = (roughFiber X n Z (narrowRights a b X Z)).card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

private theorem shift_stock_sifted (a b X n Z : ℕ) :
    shiftStock a b X n Z ⊆ sifted (shiftedRoots (rightRoots n)) Z 0 (X + 6) := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  obtain ⟨hRight, hqn, _, hp, hp₂⟩ := mem_filter.mp hq
  have hShift := narrower_subset_shift a b X Z hRight
  have hqX : q ≤ X := by
    have hU := (mem_Ioc.mp (mem_filter.mp hShift).2.1).2
    omega
  have hClean := right_clean_of_shift_right (le_refl Z) hShift
  exact shifted_sifted ((mem_sifted_rightRoots_iff hqn).mpr
    ⟨hqX, fun p hpZ h7 => by
      obtain ⟨h₀, h₂, h₆, h₈⟩ := hClean p hpZ h7
      exact ⟨h₀, h₂, h₆, h₈, hp p hpZ, hp₂ p hpZ⟩⟩)

theorem shift_stock_clean {a b X n Z t : ℕ} (ht : t ∈ shiftStock a b X n Z) : Clean Z t := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  have hShift := narrower_subset_shift a b X Z (mem_filter.mp hq).1
  obtain ⟨_, _, _, _, _, _, _, h₆, _⟩ := mem_filter.mp hShift
  exact h₆

/-- No local factor is deleted in a nonempty divisor row of this stock. -/
theorem actual_divisor_row_bound (a b X n Z d : ℕ) :
    (((shiftStock a b X n Z).filter (fun t => d ∣ t)).card : ℝ) ≤
      4 * (((X + 6 : ℕ) : ℝ) / d + 1) * density (rightRoots n) Z +
        ((Z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  let S := (shiftStock a b X n Z).filter (fun t => d ∣ t)
  let R := shiftedRoots (rightRoots n)
  by_cases hS : S.Nonempty
  · obtain ⟨t, ht⟩ := hS
    have ht' := mem_filter.mp ht
    have hClean := shift_stock_clean ht'.1
    have hAway : Z.primesLE.filter (fun p => ¬p ∣ d) = Z.primesLE :=
      filter_true_of_mem fun p hp hpd => hClean p hp (hpd.trans ht'.2)
    have hLocal (p : ℕ) (hp : p.Prime) : (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5 := by
      simpa only [R, shiftedRoots_card, shiftedRoots_mass] using rightRoots_local n p hp
    have hSub : S ⊆ (sifted R Z 0 (X + 6)).filter (fun t => t ≡ 0 [MOD d]) := by
      intro v hv
      obtain ⟨hvStock, hvDiv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨shift_stock_sifted a b X n Z hvStock,
        Nat.modEq_zero_iff_dvd.mpr hvDiv⟩
    have hBound := ChenSixUpper39.sifted_progression_six R Z (X + 6) 0 d hLocal
    rw [hAway, ← show density R Z = ∏ p ∈ Z.primesLE, (1 - localMass R p) from rfl,
      show density R Z = density (rightRoots n) Z from shiftedRoots_density _ _] at hBound
    have hLen : (((X + 6) / d : ℕ) : ℝ) + 1 ≤ ((X + 6 : ℕ) : ℝ) / d + 1 :=
      add_le_add Nat.cast_div_le le_rfl
    have hV : 0 ≤ density (rightRoots n) Z := (commonDensity_bounds n Z).1
    have hMain := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLen (show (0 : ℝ) ≤ 4 from by norm_num)) hV
    exact ((Nat.cast_le.mpr (card_le_card hSub)).trans hBound).trans (add_le_add hMain le_rfl)
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (by positivity) (commonDensity_bounds n Z).1) (sq_nonneg _)

private theorem eventually_rounding_through_three_quarters :
    ∀ᶠ X : ℕ in atTop, ∀ n d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) →
      let Z := powerFloor X certifiedEta
      ((Z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / d * density (rightRoots n) Z := by
  filter_upwards [eventually_density_floor, eventually_ge_atTop (6 : ℕ)] with X hFloor hX
  intro n d hd hD Z
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hOne : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hZ : (Z : ℝ) ≤ (X : ℝ) ^ certifiedEta := Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hZpow : (X : ℝ) ^ certifiedEta ≤ (X : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (by norm_num [certifiedEta])
  rw [Real.rpow_one] at hZpow
  have hZ' : Z ≤ X := by
    exact_mod_cast hZ.trans hZpow
  have hError : ((Z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ _).trans
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hOne (by norm_num [certifiedEta])
  have hLocal := hFloor (rightRoots n) Z hZ' (rightRoots_local n)
  calc
    _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) := hError
    _ = ((X : ℝ) / (X : ℝ) ^ (3 / 4 : ℝ)) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [show (X : ℝ) / (X : ℝ) ^ (3 / 4 : ℝ) = (X : ℝ) ^ (1 - 3 / 4 : ℝ) by
        rw [Real.rpow_sub hx, Real.rpow_one], ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hd) hD)
      hLocal (by positivity) (by positivity)

theorem actual_divisor_domination_of_supply {a b : ℕ} {targets : ℕ → Finset ℕ}
    (hSupply : RelativeRoughSupply certifiedEta targets (narrowRights a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X, ∀ d : ℕ,
      0 < d → (d : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) →
      let Z := powerFloor X certifiedEta
      (((shiftStock a b X n Z).filter (fun t => d ∣ t)).card : ℝ) ≤
        C * (shiftStock a b X n Z).card / d := by
  obtain ⟨c, hc, hCount⟩ := hSupply
  refine ⟨13 / c, by positivity, ?_⟩
  filter_upwards [hCount, eventually_rounding_through_three_quarters, eventually_ge_atTop (6 : ℕ)]
    with X hCount hRound hX
  intro n hn d hd hD Z
  have hDR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hOne : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hPow : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  have hDX : (d : ℝ) ≤ X := hD.trans (by simpa only [Real.rpow_one] using hPow)
  have hLength : (((X + 6 : ℕ) : ℝ) / d + 1) ≤ 3 * (X : ℝ) / d := by
    rw [show ((X + 6 : ℕ) : ℝ) / d + 1 = (((X + 6 : ℕ) : ℝ) + d) / d from by field_simp]
    apply (div_le_div_iff_of_pos_right hDR).mpr
    have hSix : (6 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast
    linarith only [hDX, hSix]
  have hMass : c * (X : ℝ) * density (rightRoots n) Z ≤ (shiftStock a b X n Z).card := by
    rw [shift_stock_card]
    exact hCount n hn
  have hV : 0 ≤ density (rightRoots n) Z := (commonDensity_bounds n Z).1
  have hErr : ((Z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / d * density (rightRoots n) Z :=
    hRound n d hd hD
  calc
    _ ≤ 4 * (((X + 6 : ℕ) : ℝ) / d + 1) * density (rightRoots n) Z +
        ((Z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := actual_divisor_row_bound a b X n Z d
    _ ≤ 4 * (3 * (X : ℝ) / d) * density (rightRoots n) Z +
        (X : ℝ) / d * density (rightRoots n) Z :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLength (show (0 : ℝ) ≤ 4 from by norm_num)) hV) hErr
    _ = (13 / c) * (c * (X : ℝ) * density (rightRoots n) Z) / d := by
      field_simp [hc.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by positivity)) hDR.le

#print axioms shift_stock_clean
#print axioms actual_divisor_row_bound
#print axioms actual_divisor_domination_of_supply

end
end Chen39AsymptoticSieveRows
