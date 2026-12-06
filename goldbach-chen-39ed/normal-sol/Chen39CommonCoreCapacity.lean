import Chen39CommonCoreCount
import Chen39FourRootUpper

namespace Chen39CommonCoreCapacity

open Finset Filter Sol39ChenObstruction Chen39Third Chen39CommonCoreCount
open Chen39HardPairGeometry (Witness farRight nearRight)
open Chen39SharedCoreNecessity (Core mem_coreUpTo)
open scoped Classical Topology

noncomputable section

/-- The actual right lifts in the common core range, with their branches encoded by q. -/
def rightStock (X : ℕ) : Finset ℕ :=
  (farStock X).image farRight ∪ (nearStock X).image nearRight

theorem rightStock_card (X : ℕ) :
    (rightStock X).card = (farStock X).card + (nearStock X).card := by
  unfold rightStock
  have hDisjoint : Disjoint ((farStock X).image farRight) ((nearStock X).image nearRight) := by
    apply disjoint_left.mpr
    intro q hA hB
    obtain ⟨u, hu, hQ⟩ := mem_image.mp hA
    obtain ⟨v, hv, hR⟩ := mem_image.mp hB
    have hU := (mem_coreUpTo.mp (mem_filter.mp hu).1).2.1
    have hV := (mem_coreUpTo.mp (mem_filter.mp hv).1).2.1
    have hUA := (Chen39HardPairGeometry.right_affine_residues (by omega) hU).1
    have hVB := (Chen39HardPairGeometry.right_affine_residues (by omega) hV).2
    omega
  rw [card_union_of_disjoint hDisjoint, card_image_of_injOn, card_image_of_injOn]
  · intro u hu v hv hEq
    have hU := (mem_coreUpTo.mp (mem_filter.mp hu).1).2.1
    have hV := (mem_coreUpTo.mp (mem_filter.mp hv).1).2.1
    unfold nearRight at hEq
    omega
  · intro u hu v hv hEq
    have hU := (mem_coreUpTo.mp (mem_filter.mp hu).1).2.1
    have hV := (mem_coreUpTo.mp (mem_filter.mp hv).1).2.1
    unfold farRight at hEq
    omega

theorem rightStock_card_add_shared (X : ℕ) :
    (rightStock X).card = (activeStock X).card + (farStock X ∩ nearStock X).card := by
  rw [rightStock_card, active_card_add_inter]

theorem rightStock_card_le_twice_active (X : ℕ) :
    (rightStock X).card ≤ 2 * (activeStock X).card := by
  have hSub : farStock X ∩ nearStock X ⊆ activeStock X :=
    inter_subset_left.trans subset_union_left
  have hC := card_le_card hSub
  rw [rightStock_card_add_shared]
  omega

theorem good_card_le_left_capacity (X : ℕ) :
    (Good X).card ≤ (ChenPrimesLE (2 * X)).card * ((rightStock X).card + 1) := by
  let P := ChenPrimesLE (2 * X)
  let R := rightStock X
  let S := (P ×ˢ insert 5 R).image (fun uv => uv.1 + uv.2)
  have hShift {n q : ℕ} (hn : n ∈ Candidates X) (h : Witness n q)
      (hq : q ∈ insert 5 R) : n ∈ S := by
    have hnX := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hp : n - q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, h.2.1⟩
    have hQ := h.1
    exact mem_image.mpr ⟨(n - q, q), mem_product.mpr ⟨hp, hq⟩, by omega⟩
  have hSub : Good X ⊆ S := by
    rw [good_eq_union]
    intro n hn
    rcases mem_union.mp hn with h | h
    · obtain ⟨hT, hw⟩ := mem_filter.mp h
      exact hShift hT hw (mem_insert_self 5 R)
    · obtain ⟨u, hU, hf⟩ := mem_biUnion.mp h
      have hCoreMem := active_subset_core X hU
      have hCore := (mem_coreUpTo.mp hCoreMem).2
      rcases mem_union.mp hf with hA | hB
      · obtain ⟨hT, hw⟩ := mem_filter.mp hA
        have hStock : u ∈ farStock X := mem_filter.mpr ⟨hCoreMem,
          ((far_witness_iff hCore).mp hw).2.2⟩
        exact hShift hT hw (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hStock)))
      · obtain ⟨hT, hw⟩ := mem_filter.mp hB
        have hStock : u ∈ nearStock X := mem_filter.mpr ⟨hCoreMem,
          ((near_witness_iff hCore).mp hw).2.2⟩
        exact hShift hT hw (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hStock)))
  calc
    (Good X).card ≤ S.card := card_le_card hSub
    _ ≤ P.card * (insert 5 R).card := card_image_le.trans_eq (card_product _ _)
    _ ≤ P.card * (R.card + 1) := Nat.mul_le_mul_left _ (card_insert_le ..)

private theorem rightStock_subset_forcedFive {X : ℕ} (hX : 8 ≤ X) :
    rightStock X ⊆ Chen39FourRootUpper.forcedFiveUpTo (2 * X) := by
  have hN : Chen39CoreSumsetCapacity.targetTop X ≤ 2 * X := by
    unfold Chen39CoreSumsetCapacity.targetTop
    omega
  have hFive : LeftEndpoint 5 := by
    refine ⟨by decide, ?_⟩
    change (7 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]
    decide
  have hU {u : ℕ} (hu : u ∈ cores X) : Core u ∧ 5 * u ≤ 2 * X := by
    obtain ⟨hLe, hC⟩ := mem_coreUpTo.mp hu
    have h5 : 5 ≤ u := by have := hC.1; omega
    change u ≤ (Chen39CoreSumsetCapacity.targetTop X - 21) / 5 at hLe
    exact ⟨hC, by omega⟩
  intro q hq
  rcases mem_union.mp hq with hA | hB
  · obtain ⟨u, huA, rfl⟩ := mem_image.mp hA
    obtain ⟨hu, hFlag⟩ := mem_filter.mp huA
    obtain ⟨hCore, hBound⟩ := hU hu
    have hResidue := (Chen39HardPairGeometry.right_affine_residues (by have := hCore.1; omega) hCore.1).1
    have hw : Witness (farRight u + 5) (farRight u) :=
      (far_witness_iff hCore).mpr ⟨by omega, by rwa [show farRight u + 5 - farRight u = 5 by omega], hFlag⟩
    have hSize : farRight u ∈ range (2 * X + 1) := by
      unfold farRight
      exact mem_range.mpr (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSize, hw.2.2⟩, Or.inl hResidue⟩
  · obtain ⟨u, huB, rfl⟩ := mem_image.mp hB
    obtain ⟨hu, hFlag⟩ := mem_filter.mp huB
    obtain ⟨hCore, hBound⟩ := hU hu
    have hResidue := (Chen39HardPairGeometry.right_affine_residues (by have := hCore.1; omega) hCore.1).2
    have hw : Witness (nearRight u + 5) (nearRight u) :=
      (near_witness_iff hCore).mpr ⟨by omega, by rwa [show nearRight u + 5 - nearRight u = 5 by omega], hFlag⟩
    have hSize : nearRight u ∈ range (2 * X + 1) := by
      unfold nearRight
      exact mem_range.mpr (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSize, hw.2.2⟩, Or.inr hResidue⟩

theorem rightStock_upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ((rightStock X).card : ℝ) * Real.log (↑(2 * X : ℕ) : ℝ) ^ 4 ≤
      K * (↑(2 * X : ℕ) : ℝ) * (1 + Real.log (Real.log (↑(2 * X : ℕ) : ℝ))) := by
  obtain ⟨K, hK, hUpper⟩ := Chen39FourRootUpper.endpoint_capacities
  refine ⟨K, hK, ?_⟩
  have hScale : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_atTop.mpr fun Y => ⟨Y, fun _ h => by omega⟩
  filter_upwards [hScale.eventually hUpper, eventually_ge_atTop (8 : ℕ)] with X h hX
  have hC := card_le_card (rightStock_subset_forcedFive hX)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)).trans h.2.1

private theorem candidates_lower (X : ℕ) :
    (X : ℝ) / 60 - 1 ≤ ((Candidates X).card : ℝ) := by
  have h := candidates_card X
  have hN : X ≤ 60 * ((Candidates X).card + 1) := by omega
  have hR : (X : ℝ) ≤ (60 : ℝ) * (((Candidates X).card : ℝ) + 1) := by exact_mod_cast hN
  linarith only [hR]

private theorem bad_card_le_window (X : ℕ) : (Bad X).card ≤
    ((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hT, hBad⟩ := mem_filter.mp hn
  obtain ⟨hW, h30⟩ := mem_filter.mp hT
  exact mem_filter.mpr ⟨hW, by omega, hBad⟩

/-- The exact row density enters the bound, with one exceptional shift paid once. -/
theorem frozen_rightStock_lower (hf : FrozenClaim) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (1 / 60 - ε) * Real.log (X : ℝ) ^ 2 ≤
        K * (1 + Real.log (Real.log (X : ℝ))) * ((rightStock X).card : ℝ) := by
  obtain ⟨K, hK, hChen⟩ := chen_capacity_estimate
  obtain ⟨δ, D, hδ, _, _, X₀, hFrozen⟩ := hf
  refine ⟨K, hK, ?_⟩
  intro ε hε
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hPower := (tendsto_rpow_atTop hδ).comp hNat
  filter_upwards [hChen, eventually_ge_atTop (max X₀ 1),
    hLog.eventually_ge_atTop (max 1 (3 * K / ε)), hPower.eventually_ge_atTop (3 * D / ε),
    hNat.eventually_ge_atTop (3 / ε)] with X hCount hX hLogX hPowX hLarge
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let P : ℝ := (ChenPrimesLE (2 * X)).card
  let R : ℝ := (rightStock X).card
  have hXp : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLogX
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hV : 0 ≤ V := add_nonneg zero_le_one (Real.log_nonneg hL₁)
  have hVL : V ≤ L := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hL]
  have hSize : (1 : ℝ) ≤ ε / 3 * X := by
    have hh := (div_le_iff₀ hε).mp hLarge
    linarith only [hh]
  have hKε : K ≤ ε / 3 * L := by
    have hh := (div_le_iff₀ hε).mp ((le_max_right (1 : ℝ) _).trans hLogX)
    change 3 * K ≤ L * ε at hh
    linarith only [hh]
  have hSmall : P ≤ ε / 3 * X := by
    apply le_of_mul_le_mul_right _ (show 0 < L ^ 2 by positivity)
    calc
      _ ≤ K * X * V := hCount
      _ ≤ K * X * L := mul_le_mul_of_nonneg_left hVL (by positivity)
      _ = K * ((X : ℝ) * L) := by ring
      _ ≤ (ε / 3 * L) * ((X : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hKε (by positivity)
      _ = _ := by ring
  have hBad : ((Bad X).card : ℝ) ≤ ε / 3 * X := by
    have hh := (div_le_iff₀ hε).mp hPowX
    have hS := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hXp.le (1 - δ))
    have hEq : (X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ) = X := by
      rw [← Real.rpow_add hXp, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    have hErr : D * (X : ℝ) ^ (1 - δ) ≤ ε / 3 * X := by
      calc
        _ = (3 * D * (X : ℝ) ^ (1 - δ)) / 3 := by ring
        _ ≤ (((X : ℝ) ^ δ * ε) * (X : ℝ) ^ (1 - δ)) / 3 :=
          div_le_div_of_nonneg_right hS (by norm_num)
        _ = (ε / 3) * ((X : ℝ) ^ δ * (X : ℝ) ^ (1 - δ)) := by ring
        _ = _ := by rw [hEq]
    have hSub : ((Bad X).card : ℝ) ≤ _ :=
      Nat.cast_le.mpr (bad_card_le_window X)
    exact hSub.trans ((hFrozen X ((le_max_left _ _).trans hX)).trans hErr)
  have hParts : ((Good X).card : ℝ) + ((Bad X).card : ℝ) = ((Candidates X).card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := Candidates X) HasRepresentation)
  have hGood : (1 / 60 - ε) * (X : ℝ) ≤ ((Good X).card : ℝ) - P := by
    linarith only [candidates_lower X, hParts, hSize, hSmall, hBad]
  have hUp : ((Good X).card : ℝ) ≤ P * (R + 1) := by
    dsimp [P, R]
    exact_mod_cast good_card_le_left_capacity X
  have hPR : (1 / 60 - ε) * (X : ℝ) ≤ P * R := by nlinarith only [hGood, hUp]
  apply le_of_mul_le_mul_left _ hXp
  calc
    _ = ((1 / 60 - ε) * (X : ℝ)) * L ^ 2 := by ring
    _ ≤ (P * R) * L ^ 2 := mul_le_mul_of_nonneg_right hPR (sq_nonneg _)
    _ = (P * L ^ 2) * R := by ring
    _ ≤ (K * (X : ℝ) * V) * R := mul_le_mul_of_nonneg_right hCount (Nat.cast_nonneg _)
    _ = _ := by ring

theorem frozen_activeStock_lower (hf : FrozenClaim) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ^ 2 ≤
        240 * K * (1 + Real.log (Real.log (X : ℝ))) * ((activeStock X).card : ℝ) := by
  obtain ⟨K, hK, hRight⟩ := frozen_rightStock_lower hf
  refine ⟨K, hK, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hRight (1 / 120) (by norm_num), hLog.eventually_ge_atTop 1] with X hR hL
  have hV : 0 ≤ 1 + Real.log (Real.log (X : ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg hL)
  have hCard : ((rightStock X).card : ℝ) ≤ 2 * ((activeStock X).card : ℝ) := by
    exact_mod_cast rightStock_card_le_twice_active X
  have hM := mul_le_mul_of_nonneg_left hCard (mul_nonneg hK.le hV)
  linarith only [hR, hM]

end

end Chen39CommonCoreCapacity
