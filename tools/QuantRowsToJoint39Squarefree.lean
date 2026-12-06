import QuantRowsToJoint39Final
import ChenNearRightProductSquarefree
import Chen39JointFactorCount

/-!
# Squarefree products on the fixed-power Chen candidates

A uniform square tail and a uniform common-prime tail are removed from
the actual witnesses for each original-window target. The target
exceptional set comes from the fixed-power count.
-/

namespace QuantRowsToJoint39Squarefree

open Finset Filter
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open ChenAllResidueRows ChenNearRightMultiplicity ChenNearRightRoughLogCount
open ChenNearRightSquarefreeLogCount ChenNearRightProductSquarefree
open ChenSquareTailLarge Chen39JointFactorCount
open QuantRowsToJoint39Assembly QuantRowsToJoint39Final
open scoped Classical Topology

open private ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions

/-- Genuine right endpoints with all original cutoff conditions and a
squarefree product of the six unstripped forms. -/
noncomputable def squarefreeFixedPowerRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  (fixedPowerRight X T γ).filter (fun q => Squarefree (fullProduct T q))

private theorem weaken_clean {R Y t : ℕ} (hRY : R ≤ Y) (h : Clean Y t) : Clean R t :=
  fun r hr => h r (Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hr).1.trans hRY, Nat.prime_of_mem_primesLE hr⟩)

/-- Both the original fixed-power box and the previously checked squarefree
certificate refer to the same reflected pair. -/
private theorem fixed_mem_anchored {X T q : ℕ} {β γ : ℝ} (hX : 1 ≤ X)
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hq : q ∈ fixedPowerRight X T γ) :
    q ∈ centralNearAnchored X (powerFloor X β) T β := by
  let N := 3 * X / 5
  let R := powerFloor X β
  let Y := powerFloor X γ
  have hXY : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hN : N ≤ X := by dsimp only [N]; omega
  have hRY : R ≤ Y := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hXY hβγ)
  have hNY : ChenRoughQuantitativeBox39.roughCutoff N β ≤ Y :=
    Nat.floor_le_floor ((Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hN) hβ).trans
      (Real.rpow_le_rpow_of_exponent_le hXY hβγ))
  obtain ⟨hqI, hpI, hqChen, hpChen, hq₀, hq₂, hp₀, hp₂, h6, _, hClean₆, hClean₈, _⟩ :=
    mem_filter.mp (show q ∈ jointRight N T Y Y from hq)
  have hqT : q ≤ T := by have := (mem_Ioc.mp hpI).1; omega
  have hNear : q ∈ nearEndpoints R T := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hqT), hpChen, hqChen, h6, ?_⟩
    intro r hr hRange
    have hMem := Nat.mem_primesLE.mpr ⟨hRange, hr⟩
    exact ⟨weaken_clean hRY hClean₆ r hMem, weaken_clean hRY hClean₈ r hMem⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hNear, hqI, hpI⟩,
    weaken_clean hNY hq₀, weaken_clean hNY hq₂, weaken_clean hNY hp₀, weaken_clean hNY hp₂⟩

private theorem squarefree_outside_two_tails {X T q : ℕ} {γ : ℝ}
    (hX : 120 ≤ X) (hT : 0 < T) (hTX : T ≤ 2 * X) (hγ : 0 < γ)
    (hCut : (8 : ℝ) ≤ (X : ℝ) ^ (min γ 1 / 2)) (hq : q ∈ fixedPowerRight X T γ)
    (hRight : q ∉ rightSquareTail X (powerFloor X (min γ 1)))
    (hProduct : q ∉ productBad X T (min γ 1 / 2)) : Squarefree (fullProduct T q) := by
  let β := min γ 1
  let R := powerFloor X β
  have hβ : 0 < β := lt_min hγ zero_lt_one
  have hA := fixed_mem_anchored (by omega : 1 ≤ X) hβ.le (min_le_left γ 1) hq
  have hCentral : q ∈ ChenNearRightAbundance.centralNear X R T := (mem_filter.mp hA).1
  have hNear : q ∈ nearEndpoints R T := (mem_filter.mp hCentral).1
  have hqT := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hNear).1)
  have hqX := hqT.trans hTX
  have hXr : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hR : 5 ≤ R := Nat.le_floor
    ((by norm_num : (5 : ℝ) ≤ 8).trans (hCut.trans
      (Real.rpow_le_rpow_of_exponent_le hXr (half_le_self hβ.le))))
  have hSF := squarefree_shifts_of_no_large_square hR hNear (fun r _ hr =>
    ⟨fun hd => hRight (mem_rightSquareTail.mpr ⟨hqX, r, hr, Or.inl hd⟩),
     fun hd => hRight (mem_rightSquareTail.mpr ⟨hqX, r, hr, Or.inr hd⟩)⟩)
  have hSFA : q ∈ squarefreeAnchored X R T β := mem_filter.mpr ⟨hA, hSF⟩
  exact product_squarefree_of_not_bad hX hT hβ hCut hSFA hProduct

/-- The total discarded count is uniform per target. The cutoff used in the
right square tail can be larger than the cutoff used for common primes. -/
theorem product_failure_card_le {X T : ℕ} {γ : ℝ}
    (hX : 120 ≤ X) (hT : 0 < T) (hTX : T ≤ 2 * X) (hγ : 0 < γ)
    (hCut : (8 : ℝ) ≤ (X : ℝ) ^ (min γ 1 / 2)) :
    let η := min γ 1 / 2
    (((fixedPowerRight X T γ).filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
      (64 / η + 22) * (X : ℝ) ^ (1 - η) := by
  intro η
  let β := min γ 1
  let R := powerFloor X β
  let A := rightSquareTail X R
  let B := productBad X T η
  let S := (fixedPowerRight X T γ).filter (fun q => ¬ Squarefree (fullProduct T q))
  have hXr : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hXr
  have hβ : 0 < β := lt_min hγ zero_lt_one
  have hη : 0 < η := half_pos hβ
  have hη₁ : η ≤ 1 := (half_le_self hβ.le).trans (min_le_right γ 1)
  have hYPow : (X : ℝ) ^ η ≤ (X : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hXr (half_le_self hβ.le)
  have hR : (X : ℝ) ^ η / 2 ≤ (R : ℝ) := by
    have hFloor := Nat.lt_floor_add_one ((X : ℝ) ^ β)
    change (X : ℝ) ^ β < (R : ℝ) + 1 at hFloor
    linarith only [hCut, hFloor, hYPow]
  have hRpos : 0 < R := Nat.cast_pos.mp
    ((half_pos (Real.rpow_pos_of_pos hXpos η)).trans_le hR)
  have hS : S ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hq, hSF⟩ := mem_filter.mp hq
    by_contra hNot
    exact hSF (squarefree_outside_two_tails hX hT hTX hγ hCut hq
      (fun h => hNot (mem_union_left _ h)) (fun h => hNot (mem_union_right _ h)))
  have hA : (A.card : ℝ) ≤ 10 * (X : ℝ) ^ (1 - η) := calc
    _ ≤ ((4 * X + 14 : ℕ) : ℝ) / (R : ℝ) := right_square_tail_card_le hRpos
    _ ≤ ((4 * X + 14 : ℕ) : ℝ) / ((X : ℝ) ^ η / 2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos (Real.rpow_pos_of_pos hXpos _)) hR
    _ ≤ (5 * (X : ℝ)) / ((X : ℝ) ^ η / 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (by omega : 4 * X + 14 ≤ 5 * X)
    _ = _ := by
      rw [div_div_eq_mul_div, show 5 * (X : ℝ) * 2 = 10 * (X : ℝ) by ring,
        mul_div_assoc, Real.rpow_sub hXpos, Real.rpow_one]
  have hB : (B.card : ℝ) ≤ (64 / η + 12) * (X : ℝ) ^ (1 - η) :=
    product_bad_card_le hX hT hTX hη hη₁ ((by norm_num : (2 : ℝ) ≤ 8).trans hCut)
  have hCount : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hS).trans (card_union_le A B)
  linarith only [hA, hB, hCount,
    show (64 / η + 22) * (X : ℝ) ^ (1 - η) =
      (64 / η + 12) * (X : ℝ) ^ (1 - η) + 10 * (X : ℝ) ^ (1 - η) by ring]

private theorem eventually_failure_half {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℕ, 0 < T → T ≤ 2 * X →
      (((fixedPowerRight X T γ).filter (fun q => ¬ Squarefree (fullProduct T q))).card : ℝ) ≤
        (c / 2) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 := by
  let η := min γ 1 / 2
  have hη : 0 < η := half_pos (lt_min hγ zero_lt_one)
  let C := 64 / η + 22
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLog := ChenPrescribedProgressions.log_power_le 6 hη
    (show 0 < c / (128 * C) by positivity)
  have hGrow := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  have hLog₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hLog, hGrow, hLog₁, eventually_ge_atTop (120 : ℕ)] with X hLog hGrow hLog₁ hX
  intro T hT hTX
  let L := Real.log (X : ℝ)
  have hL : 1 ≤ L := hLog₁
  have hL' : 0 < 1 + L := by linarith only [hL]
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hDen : (1 + L) ^ 6 ≤ ((c / 2) / C) * (X : ℝ) ^ η := calc
    _ ≤ (2 * L) ^ 6 := pow_le_pow_left₀ hL'.le (by linarith only [hL]) 6
    _ ≤ 2 ^ 6 * (c / (128 * C) * (X : ℝ) ^ η) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hLog (by norm_num)
    _ = _ := by
      field_simp [hC.ne']
      norm_num
  apply (product_failure_card_le hX hT hTX hγ hGrow).trans
  apply (le_div_iff₀ (pow_pos hL' 6)).mpr
  calc
    C * (X : ℝ) ^ (1 - η) * (1 + L) ^ 6 ≤
        C * (X : ℝ) ^ (1 - η) * (((c / 2) / C) * (X : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = (c / 2) * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ η) := by
      field_simp [hC.ne']
    _ = _ := by rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]

/-- There is a fixed number of prime factors on both extra right forms
and the entire raw product can simultaneously be squarefree, with at
least half of the original count on the same good targets. -/
theorem fixed_power_joint_squarefree_count :
    ∃ c γ ρ : ℝ, ∃ K : ℕ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ K = ⌊1 / γ⌋₊ ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
        ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
          let S := squarefreeFixedPowerRight X T γ
          (((fixedPowerRight X T γ).card : ℝ) / 2 ≤ (S.card : ℝ)) ∧
          ((c / 2) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤ (S.card : ℝ)) ∧
          ∀ q ∈ S, (q + 6).primeFactorsList.length ≤ K ∧
            (stripFive (q + 8)).primeFactorsList.length ≤ K ∧
            (q + 8).primeFactorsList.length ≤ K + 1 := by
  obtain ⟨c, γ, ρ, hc, hγ, hρ, hMain⟩ := fixed_power_joint_count
  let K := ⌊1 / γ⌋₊
  refine ⟨c, γ, ρ, K, hc, hγ, hρ, rfl, ?_⟩
  filter_upwards [hMain, eventually_failure_half hγ hc,
    eventually_factor_count_double hγ, eventually_ge_atTop (120 : ℕ)] with X hMain hLoss hFactor hX
  obtain ⟨E, hE, hCount⟩ := hMain
  refine ⟨E, hE, ?_⟩
  intro T hTlo hThi hTmod hGood S
  let H := c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6
  let A := fixedPowerRight X T γ
  have hSize : H ≤ (A.card : ℝ) := hCount T hTlo hThi hTmod hGood
  have hBad := hLoss T (by omega) hThi
  have hHalf : (c / 2) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 = H / 2 := by
    dsimp only [H]
    ring
  rw [hHalf] at hBad
  have hPartition : (S.card : ℝ) +
      (((A.filter (fun q => ¬ Squarefree (fullProduct T q))).card) : ℝ) = (A.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun q => Squarefree (fullProduct T q))
  refine ⟨by linarith only [hSize, hBad, hPartition], ?_, ?_⟩
  · rw [hHalf]
    linarith only [hSize, hBad, hPartition]
  intro q hq
  let N := 3 * X / 5
  let Y := powerFloor X γ
  obtain ⟨hqI, _, _, _, _, _, _, _, _, _, hSix, hEight, _⟩ :=
    mem_filter.mp (show q ∈ jointRight N T Y Y from (mem_filter.mp hq).1)
  have hqX : q + 8 ≤ 2 * X := by
    have ht := (mem_Ioc.mp hqI).2
    dsimp only [N] at ht
    omega
  have hStripDvd := ChenSquareTailLarge.stripFive_dvd (q + 8)
  have hStripPos := Nat.pos_of_dvd_of_pos hStripDvd (by omega : 0 < q + 8)
  have hStripX := (Nat.le_of_dvd (by omega : 0 < q + 8) hStripDvd).trans hqX
  have hSixK : (q + 6).primeFactorsList.length ≤ K :=
    hFactor _ (by omega) (by omega) hSix
  have hEightK : (stripFive (q + 8)).primeFactorsList.length ≤ K :=
    hFactor _ hStripPos hStripX hEight
  exact ⟨hSixK, hEightK, (omega_eight_le_strip_add_one q).trans (Nat.add_le_add_right hEightK 1)⟩

#print axioms product_failure_card_le
#print axioms fixed_power_joint_squarefree_count

end QuantRowsToJoint39Squarefree

