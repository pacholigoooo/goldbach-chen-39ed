import Chen39CommonCoreCapacity
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

/-! Capacities for large common cores in the original target window. -/

set_option autoImplicit false

namespace Chen39CommonCoreShell

open Finset Filter Sol39ChenObstruction Chen39Third
open Chen39CommonCoreCount Chen39CoreSumsetCapacity Chen39CommonCoreCapacity
open Chen39HardPairGeometry (Witness farRight nearRight)
open Chen39SharedCoreNecessity (Core coreUpTo mem_coreUpTo)
open scoped Classical Sym2 Topology

noncomputable section

def largeAt (X u : ℕ) : Prop := X + X / 2 + 5 ≤ 10 * u

def largePart (X : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (largeAt X)

def smallPart (X : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter fun u => ¬ largeAt X u

def largePairs (X : ℕ) (B C : Finset ℕ) : Finset (Sym2 ℕ) :=
  unorderedMeet B C \ unorderedMeet (smallPart X B) (smallPart X C)

def pairTargets (X : ℕ) (B C : Finset ℕ) : Finset ℕ :=
  Candidates X ∩ (unorderedMeet B C).image nearTarget

theorem unorderedMeet_iff {B C : Finset ℕ} (hBC : B ⊆ C) {z : Sym2 ℕ} :
    z ∈ unorderedMeet B C ↔ ∃ u ∈ B, ∃ v ∈ C, z = s(u, v) := by
  constructor
  · intro hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      exact ⟨uv.1, hu, uv.2, (mem_sdiff.mp hv).1, rfl⟩
    · induction z using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hz
        exact ⟨u, hu, v, hBC hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact mem_unorderedMeet_of_mem hu hv

private theorem smallPart_mono {X : ℕ} {B C : Finset ℕ} (hBC : B ⊆ C) :
    smallPart X B ⊆ smallPart X C := by
  intro u hu
  obtain ⟨hB, hSmall⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hBC hB, hSmall⟩

private theorem smallPairs_subset {X : ℕ} {B C : Finset ℕ} (hBC : B ⊆ C) :
    unorderedMeet (smallPart X B) (smallPart X C) ⊆ unorderedMeet B C := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := (unorderedMeet_iff (smallPart_mono hBC)).mp hz
  exact mem_unorderedMeet_of_mem ((mem_filter.mp hu).1) ((mem_filter.mp hv).1)

theorem largePairs_card_exact (X : ℕ) {B C : Finset ℕ} (hBC : B ⊆ C) :
    (largePairs X B C).card =
      (B.card * (C.card - B.card) + (B.card + 1).choose 2) -
      ((smallPart X B).card * ((smallPart X C).card - (smallPart X B).card) +
        ((smallPart X B).card + 1).choose 2) := by
  rw [largePairs, card_sdiff_of_subset (smallPairs_subset hBC),
    unorderedMeet_card hBC, unorderedMeet_card (smallPart_mono hBC)]

private theorem target_requires_large {X u v : ℕ} (h : nearTarget s(u, v) ∈ Candidates X) :
    largeAt X u ∨ largeAt X v := by
  have hLo := (mem_Icc.mp (mem_filter.mp h).1).1
  change X + X / 2 + 1 ≤ 5 * (u + v) - 4 at hLo
  unfold largeAt
  omega

theorem pairTargets_eq_image_large (X : ℕ) {B C : Finset ℕ} :
    pairTargets X B C = Candidates X ∩ (largePairs X B C).image nearTarget := by
  ext n
  constructor
  · intro hn
    obtain ⟨hN, hPair⟩ := mem_inter.mp hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hPair
    refine mem_inter.mpr ⟨hN, mem_image.mpr ⟨z, mem_sdiff.mpr ⟨hz, ?_⟩, rfl⟩⟩
    intro hzSmall
    rcases mem_union.mp hzSmall with hzCross | hzBoth
    · obtain ⟨uv, huv, rfl⟩ := mem_image.mp hzCross
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      exact (target_requires_large hN).elim (mem_filter.mp hu).2
        (mem_filter.mp (mem_sdiff.mp hv).1).2
    · induction z using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv⟩ := mk_mem_sym2_iff.mp hzBoth
        exact (target_requires_large hN).elim (mem_filter.mp hu).2 (mem_filter.mp hv).2
  · intro hn
    obtain ⟨hN, hPair⟩ := mem_inter.mp hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hPair
    exact mem_inter.mpr ⟨hN, mem_image_of_mem nearTarget (mem_sdiff.mp hz).1⟩

theorem pairTargets_card_large (X : ℕ) {B C : Finset ℕ} :
    (pairTargets X B C).card ≤ (largePairs X B C).card := by
  rw [pairTargets_eq_image_large]
  exact (card_le_card inter_subset_right).trans card_image_le

theorem largePairs_card_le (X : ℕ) {B C : Finset ℕ} (hBC : B ⊆ C) :
    (largePairs X B C).card ≤
      (largePart X B).card * C.card + B.card * (largePart X C).card := by
  let T := (largePart X B ×ˢ C) ∪ (B ×ˢ largePart X C)
  have hSub : largePairs X B C ⊆ T.image (fun uv => s(uv.1, uv.2)) := by
    intro z hz
    obtain ⟨hz, hzSmall⟩ := mem_sdiff.mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := (unorderedMeet_iff hBC).mp hz
    have hAt : largeAt X u ∨ largeAt X v := by
      by_contra! hSmall
      exact hzSmall (mem_unorderedMeet_of_mem (mem_filter.mpr ⟨hu, hSmall.1⟩)
        (mem_filter.mpr ⟨hv, hSmall.2⟩))
    refine mem_image.mpr ⟨(u, v), ?_, rfl⟩
    rcases hAt with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hu, h⟩, hv⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hu, mem_filter.mpr ⟨hv, h⟩⟩)
  calc
    _ ≤ (T.image (fun uv => s(uv.1, uv.2))).card := card_le_card hSub
    _ ≤ T.card := card_image_le
    _ ≤ _ := by simpa only [T, card_product] using
      card_union_le (largePart X B ×ˢ C) (B ×ˢ largePart X C)

theorem nearStock_eq_branchBCores (X : ℕ) : nearStock X = branchBCores (coreTop X) := by
  ext u
  simp only [nearStock, branchBCores, cores, cutoff, mem_filter]
  by_cases h : u ∈ coreUpTo (coreTop X)
  · have hu := (mem_coreUpTo.mp h).2.1
    have hU : nearRight u + 6 = 5 * u + 4 := by unfold nearRight; omega
    change (_ ∧ ((nearRight u + 6).Prime ∧ P2 (nearRight u + 6 + 2))) ↔ _
    rw [hU, show 5 * u + 4 + 2 = 5 * u + 6 by omega]
  · simp only [h, false_and]

theorem branchBTargets_eq_pairTargets (X : ℕ) :
    branchBTargets X = pairTargets X (nearStock X) (cores X) := by
  rw [nearStock_eq_branchBCores, branchBTargets_eq_image]
  rfl

theorem branchBTargets_card_large (X : ℕ) :
    (branchBTargets X).card ≤ (largePairs X (nearStock X) (cores X)).card := by
  rw [branchBTargets_eq_pairTargets]
  exact pairTargets_card_large X

theorem branchBTargets_card_shell (X : ℕ) :
    (branchBTargets X).card ≤
      (largePart X (nearStock X)).card * (cores X).card +
      (nearStock X).card * (largePart X (cores X)).card :=
  (branchBTargets_card_large X).trans (largePairs_card_le X (filter_subset _ _))

theorem branchBTargets_card_mul (X : ℕ) :
    (branchBTargets X).card ≤ (nearStock X).card * (cores X).card := by
  let S := nearStock X ×ˢ cores X
  have hSub : unorderedMeet (nearStock X) (cores X) ⊆ S.image (fun uv => s(uv.1, uv.2)) := by
    intro z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := (unorderedMeet_iff (filter_subset _ _)).mp hz
    exact mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
  calc
    _ ≤ (unorderedMeet (nearStock X) (cores X)).card := by
      rw [branchBTargets_eq_pairTargets]
      exact (card_le_card inter_subset_right).trans card_image_le
    _ ≤ (S.image (fun uv => s(uv.1, uv.2))).card := card_le_card hSub
    _ ≤ S.card := card_image_le
    _ = _ := card_product _ _

def sharedStock (X : ℕ) : Finset ℕ := farStock X ∩ nearStock X

def sameCoreTargets (X : ℕ) : Finset ℕ :=
  (cores X).biUnion fun u => farFiber X u ∩ nearFiber X u

theorem sameCoreTargets_eq_pairTargets (X : ℕ) :
    sameCoreTargets X = pairTargets X (sharedStock X) (nearStock X) := by
  ext n
  constructor
  · intro hn
    obtain ⟨u, hu, hBoth⟩ := mem_biUnion.mp hn
    rw [fiber_inter_eq hu] at hBoth
    obtain ⟨hN, hA, hB, v, hv, hEq⟩ := mem_filter.mp hBoth
    have hShared : u ∈ sharedStock X := mem_inter.mpr
      ⟨mem_filter.mpr ⟨hu, hA⟩, mem_filter.mpr ⟨hu, hB⟩⟩
    exact mem_inter.mpr ⟨hN, mem_image.mpr ⟨s(u, v), mem_unorderedMeet_of_mem hShared hv, hEq.symm⟩⟩
  · intro hn
    obtain ⟨hN, hPair⟩ := mem_inter.mp hn
    obtain ⟨z, hz, he⟩ := mem_image.mp hPair
    obtain ⟨u, hu, v, hv, rfl⟩ := (unorderedMeet_iff inter_subset_right).mp hz
    obtain ⟨hA, hB⟩ := mem_inter.mp hu
    obtain ⟨hC, hFlagA⟩ := mem_filter.mp hA
    refine mem_biUnion.mpr ⟨u, hC, ?_⟩
    rw [fiber_inter_eq hC]
    exact mem_filter.mpr ⟨hN, hFlagA, (mem_filter.mp hB).2, v, hv, he.symm⟩

theorem sameCoreTargets_card_shell (X : ℕ) :
    (sameCoreTargets X).card ≤
      (largePart X (sharedStock X)).card * (nearStock X).card +
      (sharedStock X).card * (largePart X (nearStock X)).card := by
  rw [sameCoreTargets_eq_pairTargets]
  exact (pairTargets_card_large X).trans (largePairs_card_le X inter_subset_right)

theorem good_eq_branches (X : ℕ) :
    Good X = (fiveTargets X ∪ branchATargets X) ∪ branchBTargets X := by
  ext n
  have ofWitness {q : ℕ} (hn : n ∈ Candidates X) (hw : Witness n q) : n ∈ Good X :=
    mem_filter.mpr ⟨hn, (Chen39HardPairGeometry.exists_iff_frozen n).mp ⟨q, hw⟩⟩
  constructor
  · intro hn
    obtain ⟨hn, hRep⟩ := mem_filter.mp hn
    have hRow := (mem_filter.mp hn).2
    obtain ⟨q, hw⟩ := (Chen39HardPairGeometry.exists_iff_frozen n).mpr hRep
    by_cases hSmall : q ≤ 5 ∨ n - q ≤ 5
    · have hwFive := (Chen39SixteenSmallEndpoints.exists_small_iff_right_five hRow).mp ⟨q, hw, hSmall⟩
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, hwFive⟩))
    obtain ⟨_, _, hRows⟩ : 5 < n - q ∧ 5 < q ∧
        ((q % 30 = 17 ∧ (n - q) % 30 = 29) ∨ (q % 30 = 23 ∧ (n - q) % 30 = 23)) := by
      rcases Chen39SixteenSmallEndpoints.all_right_residues hRow hw with
        rfl | ⟨hN, hQ⟩ | ⟨hFive, _⟩ | hReg
      · exact (hSmall (Or.inl le_rfl)).elim
      · exact (hSmall (Or.inr (by omega))).elim
      · exact (hSmall (Or.inr hFive.le)).elim
      · exact hReg
    have hP : 5 < n - q := lt_of_not_ge fun h => hSmall (Or.inr h)
    rcases hRows with hA | hB
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn, q, hA.1, hP, hw⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, q, hB.1, hP, hw⟩)
  · intro hn
    rcases mem_union.mp hn with h | hB
    · rcases mem_union.mp h with hFive | hA
      · obtain ⟨hn, hw⟩ := mem_filter.mp hFive
        exact ofWitness hn hw
      · obtain ⟨hn, q, _, _, hw⟩ := mem_filter.mp hA
        exact ofWitness hn hw
    · obtain ⟨hn, q, _, _, hw⟩ := mem_filter.mp hB
      exact ofWitness hn hw

theorem bad_eq_remainder_of_branchB (X : ℕ) :
    Bad X = (Candidates X \ (fiveTargets X ∪ branchATargets X)) \ branchBTargets X := by
  have hBad : Bad X = Candidates X \ Good X := by
    ext n
    simp only [Bad, Good, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hN, hNone⟩
      exact ⟨hN, fun h => hNone h.2⟩
    · rintro ⟨hN, hNone⟩
      exact ⟨hN, fun h => hNone ⟨hN, h⟩⟩
  rw [hBad, good_eq_branches]
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem sameCoreTargets_subset_branches (X : ℕ) :
    sameCoreTargets X ⊆ branchATargets X ∩ branchBTargets X := by
  intro n hn
  obtain ⟨u, hu, hInter⟩ := mem_biUnion.mp hn
  obtain ⟨hA, hB⟩ := mem_inter.mp hInter
  obtain ⟨hn, hwA⟩ := mem_filter.mp hA
  have hwB := (mem_filter.mp hB).2
  have h6 := (mem_coreUpTo.mp hu).2.1
  have hN := (mem_filter.mp hn).2
  obtain ⟨hResA, hResB⟩ := Chen39HardPairGeometry.right_affine_residues (by omega : 5 ≤ u) h6
  have hLeA := hwA.1
  have hLeB := hwB.1
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hn, farRight u, hResA, by omega, hwA⟩,
    mem_filter.mpr ⟨hn, nearRight u, hResB, by omega, hwB⟩⟩

theorem good_card_with_sameCore_overlap (X : ℕ) :
    (Good X).card + (sameCoreTargets X).card ≤
      (fiveTargets X).card + (branchATargets X).card + (branchBTargets X).card := by
  rw [good_eq_branches, union_assoc]
  have hUnion := card_union_le (fiveTargets X) (branchATargets X ∪ branchBTargets X)
  have hOverlap := card_union_add_card_inter (branchATargets X) (branchBTargets X)
  have hCard := card_le_card (sameCoreTargets_subset_branches X)
  omega

/-- Sum the proved two-linear-form dyadic bound by splitting at `ceil (N/2)`. -/
theorem core_cumulative_upper : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
    ((coreUpTo N).card : ℝ) * Real.log (N : ℝ) ^ 2 ≤ K * N := by
  obtain ⟨C, hC, hDyadic⟩ := Conjectures.TwinPrimes.CofactorTwoLinearSieve
  let K : ℝ := 80 * C + 2 * Real.log 16 ^ 2
  refine ⟨K, by positivity, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N ≤ 16
    · rcases eq_or_ne N 0 with rfl | hN₀
      · simp
      have hN₁ : 1 ≤ N := by omega
      have hN₁R : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
      have hCard : ((coreUpTo N).card : ℝ) ≤ 2 * N := by
        have h := card_le_card (filter_subset Core (range (N + 1)))
        rw [card_range] at h
        exact_mod_cast (show (coreUpTo N).card ≤ 2 * N by exact h.trans (by omega))
      have hLg : Real.log (N : ℝ) ≤ Real.log 16 :=
        Real.log_le_log (by positivity) (by exact_mod_cast hN)
      have hPow : Real.log (N : ℝ) ^ 2 ≤ Real.log 16 ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg hN₁R) hLg 2
      calc
        _ ≤ (2 * (N : ℝ)) * Real.log (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
        _ ≤ (2 * (N : ℝ)) * Real.log 16 ^ 2 := by gcongr
        _ ≤ K * N := by
          have h : 0 ≤ 80 * C * (N : ℝ) := by positivity
          dsimp [K]
          linarith only [h]
    · let Y := (N + 1) / 2
      have hY8 : 8 ≤ Y := by dsimp [Y]; omega
      have hYlt : Y < N := by dsimp [Y]; omega
      have hNY : N ≤ 2 * Y := by dsimp [Y]; omega
      have hYcapN : 9 * Y ≤ 5 * N := by dsimp [Y]; omega
      have hYcap : (Y : ℝ) ≤ (5 / 9 : ℝ) * N := by
        have h : (9 : ℝ) * Y ≤ 5 * N := by exact_mod_cast hYcapN
        linarith only [h]
      let D := (Ioc Y (2 * Y)).filter fun s => s.Prime ∧ (5 * s - 2).Prime
      have hSub : coreUpTo N ⊆ coreUpTo Y ∪ D := by
        intro s hs
        obtain ⟨hSize, h6, hsP, hsQ⟩ := mem_coreUpTo.mp hs
        by_cases hSmall : s ≤ Y
        · exact mem_union_left _ (mem_coreUpTo.mpr ⟨hSmall, h6, hsP, hsQ⟩)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨mem_Ioc.mpr ⟨lt_of_not_ge hSmall, hSize.trans hNY⟩, hsP, hsQ⟩)
      have hSum : ((coreUpTo N).card : ℝ) ≤ ((coreUpTo Y).card : ℝ) + D.card := by
        exact_mod_cast (card_le_card hSub).trans (card_union_le _ _)
      have hY1R : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
      have hYpos : 0 < (Y : ℝ) := by positivity
      have hLY : 0 < Real.log (Y : ℝ) := Real.log_pos hY1R
      have hD : (D.card : ℝ) * Real.log (Y : ℝ) ^ 2 ≤ C * Y :=
        (le_div_iff₀ (by positivity : 0 < Real.log (Y : ℝ) ^ 2)).mp
          (hDyadic Y 5 (by omega) (by decide) (by decide))
      have hBoth : ((coreUpTo N).card : ℝ) * Real.log (Y : ℝ) ^ 2 ≤ (K + C) * Y := by
        calc
          _ ≤ (((coreUpTo Y).card : ℝ) + D.card) * Real.log (Y : ℝ) ^ 2 := by gcongr
          _ = ((coreUpTo Y).card : ℝ) * Real.log (Y : ℝ) ^ 2 +
                (D.card : ℝ) * Real.log (Y : ℝ) ^ 2 := by ring
          _ ≤ K * Y + C * Y := add_le_add (ih Y hYlt) hD
          _ = _ := by ring
      have hLogMul : Real.log (N : ℝ) ≤ Real.log 2 + Real.log (Y : ℝ) := by
        rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hYpos.ne']
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNY)
      have hLogThree : 3 * Real.log 2 ≤ Real.log (Y : ℝ) := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast hY8 : (8 : ℝ) ≤ Y)
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h
        simpa using h
      have hLog : Real.log (N : ℝ) ≤ (4 / 3 : ℝ) * Real.log (Y : ℝ) := by
        linarith only [hLogMul, hLogThree]
      have hLogPow : Real.log (N : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * Real.log (Y : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hLog 2
        calc
          _ ≤ ((4 / 3 : ℝ) * Real.log (Y : ℝ)) ^ 2 := h
          _ = _ := by ring
      have hK : (16 / 9 : ℝ) * (K + C) * (5 / 9) ≤ K := by
        dsimp [K]
        linarith only [sq_nonneg (Real.log 16)]
      calc
        _ ≤ ((coreUpTo N).card : ℝ) * ((16 / 9 : ℝ) * Real.log (Y : ℝ) ^ 2) := by gcongr
        _ = (16 / 9 : ℝ) * (((coreUpTo N).card : ℝ) * Real.log (Y : ℝ) ^ 2) := by ring
        _ ≤ (16 / 9 : ℝ) * ((K + C) * Y) := mul_le_mul_of_nonneg_left hBoth (by norm_num)
        _ ≤ (16 / 9 : ℝ) * ((K + C) * ((5 / 9 : ℝ) * N)) := by gcongr
        _ = ((16 / 9 : ℝ) * (K + C) * (5 / 9)) * N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg N)

theorem cores_subset_coreUpTo (X : ℕ) : cores X ⊆ coreUpTo X := by
  intro u hu
  change u ∈ coreUpTo (coreTop X) at hu
  rw [coreAtTop_eq_size_cap] at hu
  obtain ⟨h, hCore⟩ := mem_coreUpTo.mp hu
  exact mem_coreUpTo.mpr ⟨by omega, hCore⟩

theorem cores_card_upper : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
    ((cores X).card : ℝ) * Real.log (X : ℝ) ^ 2 ≤ K * X := by
  obtain ⟨K, hK, hCap⟩ := core_cumulative_upper
  refine ⟨K, hK, fun X => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (cores_subset_coreUpTo X))
    (sq_nonneg (Real.log (X : ℝ)))).trans (hCap X)

theorem branchBTargets_right_scaled : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
    ((branchBTargets X).card : ℝ) * Real.log (X : ℝ) ^ 2 ≤
      K * (X : ℝ) * ((nearStock X).card : ℝ) := by
  obtain ⟨K, hK, hC⟩ := cores_card_upper
  refine ⟨K, hK, fun X => ?_⟩
  let b : ℝ := (nearStock X).card
  let c : ℝ := (cores X).card
  let L := Real.log (X : ℝ)
  have hB : ((branchBTargets X).card : ℝ) ≤ b * c := by
    dsimp only [b, c]
    exact_mod_cast branchBTargets_card_mul X
  calc
    _ ≤ (b * c) * L ^ 2 := mul_le_mul_of_nonneg_right hB (sq_nonneg _)
    _ = (c * L ^ 2) * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC X) (Nat.cast_nonneg _)

theorem nearStock_card_upper : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ((nearStock X).card : ℝ) * Real.log (X : ℝ) ^ 4 ≤
      K * (X : ℝ) * (1 + Real.log (Real.log (X : ℝ))) := by
  obtain ⟨K, hK, hCap⟩ := rightStock_upper
  refine ⟨4 * K, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCap, hLog.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℕ)]
    with X hUp hLog₁ hX
  let L := Real.log (X : ℝ)
  let L₂ := Real.log (↑(2 * X : ℕ) : ℝ)
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  change 1 ≤ L at hLog₁
  have hLp : 0 < L := zero_lt_one.trans_le hLog₁
  have hLogLow : L ≤ L₂ := by
    apply Real.log_le_log hXpos
    exact_mod_cast (show X ≤ 2 * X by omega)
  have hLogHigh : L₂ ≤ 2 * L := by
    simp only [L₂, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne']
    dsimp [L] at hLog₁ ⊢
    linarith only [hLog₁, Real.log_two_lt_d9]
  have hV : 1 + Real.log L₂ ≤ 2 * (1 + Real.log L) := by
    have h := Real.log_le_log (hLp.trans_le hLogLow) hLogHigh
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hLp.ne'] at h
    have hLn : 0 ≤ Real.log L := Real.log_nonneg hLog₁
    linarith only [h, hLn, Real.log_two_lt_d9]
  have hNear : ((nearStock X).card : ℝ) ≤ (rightStock X).card := by
    rw [rightStock_card]
    exact_mod_cast Nat.le_add_left (nearStock X).card (farStock X).card
  calc
    _ ≤ ((rightStock X).card : ℝ) * L ^ 4 := by gcongr
    _ ≤ ((rightStock X).card : ℝ) * L₂ ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLp.le hLogLow 4) (Nat.cast_nonneg _)
    _ ≤ K * (↑(2 * X : ℕ) : ℝ) * (1 + Real.log L₂) := hUp
    _ ≤ K * (↑(2 * X : ℕ) : ℝ) * (2 * (1 + Real.log L)) := by gcongr
    _ = _ := by push_cast; ring

theorem large_cores_disjoint {X Y : ℕ} (hXY : 3 * X ≤ Y) :
    Disjoint (largePart X (cores X)) (largePart Y (cores Y)) := by
  apply disjoint_left.mpr
  intro u hX hY
  obtain ⟨hC, _⟩ := mem_filter.mp hX
  have hLarge := (mem_filter.mp hY).2
  change u ∈ coreUpTo (coreTop X) at hC
  rw [coreAtTop_eq_size_cap] at hC
  obtain ⟨hTop, hu6, _, _⟩ := mem_coreUpTo.mp hC
  unfold largeAt at hLarge
  omega

theorem sum_large_cores_le {T : Finset ℕ} {X : ℕ}
    (hTop : ∀ Y ∈ T, Y ≤ X)
    (hSpace : ∀ A ∈ T, ∀ B ∈ T, A < B → 3 * A ≤ B) :
    (∑ Y ∈ T, (largePart Y (cores Y)).card) ≤ (coreUpTo X).card := by
  have hDisj : (↑T : Set ℕ).PairwiseDisjoint (fun Y => largePart Y (cores Y)) := by
    intro A hA B hB hNE
    rcases lt_or_gt_of_ne hNE with h | h
    · exact large_cores_disjoint (hSpace A hA B hB h)
    · exact (large_cores_disjoint (hSpace B hB A hA h)).symm
  rw [← Finset.card_biUnion hDisj]
  apply card_le_card
  intro u hu
  obtain ⟨Y, hY, hU⟩ := mem_biUnion.mp hu
  obtain ⟨hBound, hCore⟩ := mem_coreUpTo.mp (cores_subset_coreUpTo Y (mem_filter.mp hU).1)
  exact mem_coreUpTo.mpr ⟨hBound.trans (hTop Y hY), hCore⟩

theorem branchBTargets_shell_scaled : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    let L := Real.log (X : ℝ)
    let V := 1 + Real.log L
    let cLarge : ℝ := (largePart X (cores X)).card
    let bLarge : ℝ := (largePart X (nearStock X)).card
    ((branchBTargets X).card : ℝ) * L ^ 2 ≤ 2 * K * X * cLarge ∧
      ((branchBTargets X).card : ℝ) * L ^ 4 ≤ K * X * (bLarge * L ^ 2 + V * cLarge) := by
  obtain ⟨C, hC, hCore⟩ := cores_card_upper
  obtain ⟨B, hB, hNear⟩ := nearStock_card_upper
  let K := max C B
  refine ⟨K, hC.trans_le (le_max_left C B), ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hNear, hLog.eventually_ge_atTop 1] with X hBcap hL₁
  dsimp only
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let c : ℝ := (cores X).card
  let b : ℝ := (nearStock X).card
  let cLarge : ℝ := (largePart X (cores X)).card
  let bLarge : ℝ := (largePart X (nearStock X)).card
  have hcL : 0 ≤ cLarge := by positivity
  have hbL : 0 ≤ bLarge := by positivity
  have hV : 0 ≤ V := add_nonneg zero_le_one (Real.log_nonneg hL₁)
  have hSub : nearStock X ⊆ cores X := filter_subset _ _
  have hbc : b ≤ c := by
    dsimp only [b, c]
    exact_mod_cast card_le_card hSub
  have hbcL : bLarge ≤ cLarge := by
    dsimp only [bLarge, cLarge, largePart]
    exact_mod_cast card_le_card (filter_subset_filter (largeAt X) hSub)
  have hCcap : c * L ^ 2 ≤ K * X := by
    exact (hCore X).trans (mul_le_mul_of_nonneg_right (le_max_left C B) (Nat.cast_nonneg X))
  have hBcap' : b * L ^ 4 ≤ K * X * V := by
    exact hBcap.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C B) (Nat.cast_nonneg X)) hV)
  have hCover : ((branchBTargets X).card : ℝ) ≤ bLarge * c + b * cLarge := by
    dsimp only [bLarge, c, b, cLarge]
    exact_mod_cast branchBTargets_card_shell X
  constructor
  · calc
      _ ≤ (bLarge * c + b * cLarge) * L ^ 2 := mul_le_mul_of_nonneg_right hCover (sq_nonneg _)
      _ ≤ (cLarge * c + c * cLarge) * L ^ 2 := by gcongr
      _ = (2 * cLarge) * (c * L ^ 2) := by ring
      _ ≤ (2 * cLarge) * (K * X) := by gcongr
      _ = _ := by dsimp only [cLarge]; ring
  · calc
      _ ≤ (bLarge * c + b * cLarge) * L ^ 4 := mul_le_mul_of_nonneg_right hCover (by positivity)
      _ = (bLarge * L ^ 2) * (c * L ^ 2) + cLarge * (b * L ^ 4) := by ring
      _ ≤ (bLarge * L ^ 2) * (K * X) + cLarge * (K * X * V) := by gcongr
      _ = _ := by dsimp only [L, V, bLarge, cLarge]; ring

theorem positive_branchB_forces_shell (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      let L := Real.log (X : ℝ)
      let V := 1 + Real.log L
      let cLarge : ℝ := (largePart X (cores X)).card
      let bLarge : ℝ := (largePart X (nearStock X)).card
      ρ * (X : ℝ) ≤ (branchBTargets X).card →
        c * L ^ 2 ≤ cLarge ∧ (c * L ^ 2 ≤ bLarge ∨ c * L ^ 4 ≤ V * cLarge) := by
  obtain ⟨K, hK, hCap⟩ := branchBTargets_shell_scaled
  let c := ρ / (2 * K)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hCap, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with X hBound hLog₁ hX
  dsimp only at hBound ⊢
  intro hDensity
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let cLarge : ℝ := (largePart X (cores X)).card
  let bLarge : ℝ := (largePart X (nearStock X)).card
  change 1 ≤ L at hLog₁
  have hLp : 0 < L := zero_lt_one.trans_le hLog₁
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h2 : ρ * L ^ 2 ≤ 2 * K * cLarge := by
    apply (mul_le_mul_iff_right₀ hXpos).mp
    calc
      _ = (ρ * (X : ℝ)) * L ^ 2 := by ring
      _ ≤ ((branchBTargets X).card : ℝ) * L ^ 2 := by gcongr
      _ ≤ 2 * K * (X : ℝ) * cLarge := hBound.1
      _ = _ := by ring
  have h4 : ρ * L ^ 4 ≤ K * (bLarge * L ^ 2 + V * cLarge) := by
    apply (mul_le_mul_iff_right₀ hXpos).mp
    calc
      _ = (ρ * (X : ℝ)) * L ^ 4 := by ring
      _ ≤ ((branchBTargets X).card : ℝ) * L ^ 4 := by gcongr
      _ ≤ K * (X : ℝ) * (bLarge * L ^ 2 + V * cLarge) := hBound.2
      _ = _ := by ring
  change c * L ^ 2 ≤ cLarge ∧ (c * L ^ 2 ≤ bLarge ∨ c * L ^ 4 ≤ V * cLarge)
  have hCoeff : 2 * K * c = ρ := by dsimp [c]; field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * K)).mp
    calc
      _ = (2 * K * c) * L ^ 2 := by ring
      _ = ρ * L ^ 2 := by rw [hCoeff]
      _ ≤ 2 * K * cLarge := h2
      _ = _ := by ring
  · by_cases hB : c * L ^ 2 ≤ bLarge
    · exact Or.inl hB
    · right
      by_contra! hC
      have hB' := mul_lt_mul_of_pos_right (lt_of_not_ge hB) (by positivity : 0 < L ^ 2)
      have hSum : bLarge * L ^ 2 + V * cLarge < (2 * c) * L ^ 4 := by
        linarith only [hC, hB']
      have hLt : K * (bLarge * L ^ 2 + V * cLarge) < ρ * L ^ 4 := by
        calc
          _ < K * ((2 * c) * L ^ 4) := mul_lt_mul_of_pos_left hSum hK
          _ = (2 * K * c) * L ^ 4 := by ring
          _ = _ := by rw [hCoeff]
      exact (not_lt_of_ge h4) hLt

open private Chen39Third.good_count_of_frozen from Chen39ThirdCapacity

theorem frozen_far_or_large_shell (hFrozen : FrozenClaim) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      let L := Real.log (X : ℝ)
      let V := 1 + Real.log L
      let cLarge : ℝ := (largePart X (cores X)).card
      let bLarge : ℝ := (largePart X (nearStock X)).card
      (X : ℝ) / 960 ≤ (branchATargets X).card ∨
        (c * L ^ 2 ≤ cLarge ∧ (c * L ^ 2 ≤ bLarge ∨ c * L ^ 4 ≤ V * cLarge)) := by
  obtain ⟨c, hc, hShell⟩ := positive_branchB_forces_shell (1 / 960) (by norm_num)
  obtain ⟨K, hK, hChen⟩ := chen_capacity_estimate
  refine ⟨c, hc, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hShell, Chen39Third.good_count_of_frozen hFrozen, hChen,
    hLog.eventually_ge_atTop (max 1 (960 * K))] with X hSh hGood hUp hLg
  let L := Real.log (X : ℝ)
  let P : ℝ := (ChenPrimesLE (2 * X)).card
  change max 1 (960 * K) ≤ L at hLg
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hLg)
  have hVL : 1 + Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  have hPL : P * L ≤ K * X := by
    apply (mul_le_mul_iff_left₀ hLpos).mp
    change P * L ^ 2 ≤ K * X * (1 + Real.log L) at hUp
    calc
      _ = P * L ^ 2 := by ring
      _ ≤ K * X * (1 + Real.log L) := hUp
      _ ≤ K * X * L := mul_le_mul_of_nonneg_left hVL (by positivity)
  have hSmall : 2 * P ≤ (X : ℝ) / 480 := by
    have hP := mul_le_mul_of_nonneg_left ((le_max_right 1 (960 * K)).trans hLg)
      (show 0 ≤ P by positivity)
    have h : K * (960 * P) ≤ K * X := by linarith only [hP, hPL]
    have h' := (mul_le_mul_iff_right₀ hK).mp h
    linarith only [h']
  have hCover : ((Good X).card : ℝ) ≤ 2 * P +
      ((branchATargets X).card : ℝ) + ((branchBTargets X).card : ℝ) := by
    dsimp only [P]
    exact_mod_cast good_le_branches X
  by_cases hA : (X : ℝ) / 960 ≤ (branchATargets X).card
  · exact Or.inl hA
  · exact Or.inr (hSh (by linarith only [hGood, hCover, hSmall, lt_of_not_ge hA]))

#print axioms largePairs_card_exact
#print axioms branchBTargets_card_shell
#print axioms branchBTargets_right_scaled
#print axioms sameCoreTargets_eq_pairTargets
#print axioms sameCoreTargets_card_shell
#print axioms good_card_with_sameCore_overlap
#print axioms bad_eq_remainder_of_branchB
#print axioms core_cumulative_upper
#print axioms cores_card_upper
#print axioms nearStock_card_upper
#print axioms large_cores_disjoint
#print axioms sum_large_cores_le
#print axioms branchBTargets_shell_scaled
#print axioms positive_branchB_forces_shell
#print axioms frozen_far_or_large_shell

end

end Chen39CommonCoreShell
