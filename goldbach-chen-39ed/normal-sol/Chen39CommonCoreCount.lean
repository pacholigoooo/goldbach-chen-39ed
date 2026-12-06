import Chen39ThirdNecessary
import Chen39CoreSumsetCapacity
import Chen39SixteenSmallEndpoints

namespace Chen39CommonCoreCount

open Finset Filter Sol39ChenObstruction Chen39Third
open Chen39HardPairGeometry (Witness farRight nearRight)
open Chen39SharedCoreNecessity (Core coreUpTo mem_coreUpTo)
open scoped Classical Topology

noncomputable section

abbrev cutoff := Chen39CoreSumsetCapacity.coreTop

def cores (X : ℕ) : Finset ℕ := coreUpTo (cutoff X)

def farFlag (u : ℕ) : Prop := LeftEndpoint (farRight u)

def nearFlag (u : ℕ) : Prop := LeftEndpoint (nearRight u + 6)

def farStock (X : ℕ) : Finset ℕ := (cores X).filter farFlag

def nearStock (X : ℕ) : Finset ℕ := (cores X).filter nearFlag

def activeStock (X : ℕ) : Finset ℕ := farStock X ∪ nearStock X

def fiveTargets (X : ℕ) : Finset ℕ := (Candidates X).filter (fun n => Witness n 5)

def farFiber (X u : ℕ) : Finset ℕ := (Candidates X).filter (fun n => Witness n (farRight u))

def nearFiber (X u : ℕ) : Finset ℕ := (Candidates X).filter (fun n => Witness n (nearRight u))

def fiber (X u : ℕ) : Finset ℕ := farFiber X u ∪ nearFiber X u

theorem candidates_card (X : ℕ) :
    (Candidates X).card = (2 * X + 14) / 30 - (X + X / 2 + 14) / 30 := by
  let f : ℕ ↪ ℕ := ⟨fun j => 30 * j + 16, by intro i j h; dsimp at h; omega⟩
  have hMap : Candidates X =
      (Ico ((X + X / 2 + 14) / 30) ((2 * X + 14) / 30)).map f := by
    ext n
    simp only [Candidates, mem_filter, mem_Icc, Finset.mem_map, mem_Ico]
    constructor
    · rintro ⟨⟨hL, hU⟩, h30⟩
      refine ⟨n / 30, ⟨by omega, by omega⟩, ?_⟩
      change 30 * (n / 30) + 16 = n
      omega
    · rintro ⟨j, ⟨hL, hU⟩, rfl⟩
      change (X + X / 2 + 1 ≤ 30 * j + 16 ∧ 30 * j + 16 ≤ 2 * X) ∧
        (30 * j + 16) % 30 = 16
      omega
  rw [hMap, card_map, Nat.card_Ico]

private theorem candidate_le_lastTarget {X n : ℕ} (hn : n ∈ Candidates X) :
    n ≤ Chen39CoreSumsetCapacity.targetTop X := by
  obtain ⟨hI, h30⟩ := mem_filter.mp hn
  exact Chen39CoreSumsetCapacity.target_le_targetTop h30 (mem_Icc.mp hI).2

theorem far_witness_iff {n u : ℕ} (hu : Core u) :
    Witness n (farRight u) ↔ farRight u ≤ n ∧ LeftEndpoint (n - farRight u) ∧ farFlag u := by
  have h5 : 5 ≤ u := by have := hu.1; omega
  have h₂ : farRight u + 2 = 5 * u - 6 := by unfold farRight; omega
  rw [Chen39HardPairGeometry.far_right_witness_iff h5]
  have hFlag : farFlag u ↔ (farRight u).Prime ∧ P2 (5 * u - 6) := by
    change ((farRight u).Prime ∧ P2 (farRight u + 2)) ↔ _
    rw [h₂]
  rw [hFlag]
  have hU := hu.2.1
  have hR : (nearRight u).Prime := hu.2.2
  tauto

theorem near_witness_iff {n u : ℕ} (hu : Core u) :
    Witness n (nearRight u) ↔ nearRight u ≤ n ∧ LeftEndpoint (n - nearRight u) ∧ nearFlag u := by
  have h5 : 5 ≤ u := by have := hu.1; omega
  have h₆ : nearRight u + 6 = 5 * u + 4 := by unfold nearRight; omega
  rw [Chen39HardPairGeometry.near_right_witness_iff h5]
  unfold nearFlag
  rw [h₆]
  have hU := hu.2.1
  have hR : (nearRight u).Prime := hu.2.2
  have h₈ : (5 * u + 4 + 2) = 5 * u + 6 := by omega
  rw [h₈]
  tauto

private theorem core_chen_near {u : ℕ} (hu : Core u) :
    LeftEndpoint (nearRight u) := by
  have hU := hu.2.1
  have h5 : 5 ≤ u := by have := hu.1; omega
  have hEq : nearRight u + 2 = 5 * u := by unfold nearRight; omega
  refine ⟨hu.2.2, ?_⟩
  rw [hEq]
  have hLength := (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) hU.ne_zero).length_eq
  simpa [Nat.primeFactorsList_prime (by decide : Nat.Prime 5), Nat.primeFactorsList_prime hU] using
    hLength.le

private theorem core_of_near {u : ℕ} (h6 : u % 6 = 5) (hu : u.Prime)
    (h : LeftEndpoint (nearRight u)) : Core u :=
  ⟨h6, hu, h.1⟩

private theorem cutoff_of_witness {X n u : ℕ} (hn : n ∈ Candidates X) (hu : Core u)
    (h : Witness n (farRight u) ∨ Witness n (nearRight u)) : u ≤ cutoff X := by
  have hn30 := (mem_filter.mp hn).2
  have hN := candidate_le_lastTarget hn
  have h5 : 5 ≤ u := by have := hu.1; omega
  obtain ⟨hA, hB⟩ := Chen39HardPairGeometry.right_affine_residues h5 hu.1
  unfold cutoff Chen39CoreSumsetCapacity.coreTop
  rcases h with h | h
  · have hLe := h.1
    have hP : (n - farRight u) % 30 = 29 := by omega
    unfold farRight at *
    omega
  · have hLe := h.1
    have hP : (n - nearRight u) % 30 = 23 := by omega
    unfold nearRight at *
    omega

/-- Exact union of the two affine branches and the exceptional shift on the original window. -/
theorem good_eq_union (X : ℕ) :
    Good X = fiveTargets X ∪ (activeStock X).biUnion (fiber X) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hT, hRep⟩ := mem_filter.mp hn
    have h30 := (mem_filter.mp hT).2
    obtain ⟨q, h⟩ := (Chen39HardPairGeometry.exists_iff_frozen n).mpr hRep
    by_cases hsmall : q ≤ 5 ∨ n - q ≤ 5
    · have h5 := (Chen39SixteenSmallEndpoints.exists_small_iff_right_five h30).mp ⟨q, h, hsmall⟩
      exact mem_union_left _ (mem_filter.mpr ⟨hT, h5⟩)
    have hp5 : 5 < n - q := by omega
    have hq5 : 5 < q := by omega
    obtain ⟨_, u, huC, rfl⟩ | ⟨_, u, huC, _, _, rfl, _, _⟩ :=
      Chen39CoreSumsetCapacity.regular_core_geometry h30 (candidate_le_lastTarget hT) h hp5 hq5
    · have hCore := (mem_coreUpTo.mp huC).2
      have hFlag := ((far_witness_iff hCore).mp h).2.2
      have hu : u ∈ farStock X := mem_filter.mpr ⟨huC, hFlag⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_union_left _ hu,
        mem_union_left _ (mem_filter.mpr ⟨hT, h⟩)⟩)
    · have hCore := (mem_coreUpTo.mp huC).2
      have hFlag := ((near_witness_iff hCore).mp h).2.2
      have hu : u ∈ nearStock X := mem_filter.mpr ⟨huC, hFlag⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_union_right _ hu,
        mem_union_right _ (mem_filter.mpr ⟨hT, h⟩)⟩)
  · intro hn
    apply mem_filter.mpr
    apply Or.elim (mem_union.mp hn)
    · intro hFive
      obtain ⟨hT, hw⟩ := mem_filter.mp hFive
      exact ⟨hT, (Chen39HardPairGeometry.exists_iff_frozen n).mp ⟨5, hw⟩⟩
    · intro hUnion
      obtain ⟨u, _, hFiber⟩ := mem_biUnion.mp hUnion
      rcases mem_union.mp hFiber with h | h
      · obtain ⟨hT, hw⟩ := mem_filter.mp h
        exact ⟨hT, (Chen39HardPairGeometry.exists_iff_frozen n).mp ⟨farRight u, hw⟩⟩
      · obtain ⟨hT, hw⟩ := mem_filter.mp h
        exact ⟨hT, (Chen39HardPairGeometry.exists_iff_frozen n).mp ⟨nearRight u, hw⟩⟩

theorem active_card_add_inter (X : ℕ) :
    (activeStock X).card + (farStock X ∩ nearStock X).card =
      (farStock X).card + (nearStock X).card :=
  card_union_add_card_inter _ _

theorem active_subset_core (X : ℕ) : activeStock X ⊆ cores X :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem near_witness_iff_core_pair {n u : ℕ} (hn : n % 30 = 16) (hu : Core u) :
    Witness n (nearRight u) ↔ nearFlag u ∧ ∃ v, Core v ∧ n = 5 * (u + v) - 4 := by
  have hu5 : 5 ≤ u := by have := hu.1; omega
  have hResidue := (Chen39HardPairGeometry.right_affine_residues hu5 hu.1).2
  constructor
  · intro hw
    have hLe := hw.1
    have hLeft : (n - nearRight u) % 30 = 23 := by omega
    have hw' := (near_witness_iff hu).mp hw
    refine ⟨hw'.2.2, ?_⟩
    obtain ⟨hm, _⟩ | ⟨_, w, _, _, hEq, hCond⟩ | ⟨hm, _⟩ :=
      Chen39HardPairGeometry.regular_affine_cover (by omega) (Or.inl (by omega))
        hw (by omega) (by omega)
    · omega
    · obtain ⟨_, v, hV, hV6, hVeq, _⟩ | ⟨hm, _⟩ := hCond
      · have hvCore : Core v := core_of_near hV6 hV (hVeq ▸ hw.2.1)
        refine ⟨v, hvCore, ?_⟩
        unfold nearRight at *
        omega
      · omega
    · omega
  · rintro ⟨hFlag, v, hv, hnEq⟩
    have hv5 : 5 ≤ v := by have := hv.1; omega
    have hLe : nearRight u ≤ n := by unfold nearRight; omega
    have hLeft : n - nearRight u = nearRight v := by unfold nearRight; omega
    exact (near_witness_iff hu).mpr ⟨hLe, hLeft.symm ▸ core_chen_near hv, hFlag⟩

/-- The distinct-target overlap at a fixed core is another core pair. The
left core must itself satisfy the extra Chen predicate of the second branch. -/
theorem fiber_inter_eq {X u : ℕ} (huMem : u ∈ cores X) :
    farFiber X u ∩ nearFiber X u =
      (Candidates X).filter (fun n => farFlag u ∧ nearFlag u ∧
        ∃ v ∈ nearStock X, n = 5 * (u + v) - 4) := by
  have hu := (mem_coreUpTo.mp huMem).2
  have hu5 : 5 ≤ u := by have := hu.1; omega
  ext n
  constructor
  · intro hn
    obtain ⟨ha, hb⟩ := mem_inter.mp hn
    obtain ⟨hT, hwA⟩ := mem_filter.mp ha
    have hwB := (mem_filter.mp hb).2
    have hn30 := (mem_filter.mp hT).2
    obtain ⟨hFlagB, v, hv, hN⟩ := (near_witness_iff_core_pair hn30 hu).mp hwB
    have hv5 : 5 ≤ v := by have := hv.1; omega
    have hLeftEq : n - farRight u = nearRight v + 6 := by unfold nearRight farRight; omega
    have hvFlag : nearFlag v := by
      unfold nearFlag
      rw [← hLeftEq]
      exact hwA.2.1
    have hwSwap : Witness n (nearRight v) := (near_witness_iff_core_pair hn30 hv).mpr
      ⟨hvFlag, u, hu, by simpa only [Nat.add_comm v u] using hN⟩
    have hvBound := cutoff_of_witness hT hv (Or.inr hwSwap)
    have hvMem : v ∈ nearStock X := mem_filter.mpr ⟨mem_coreUpTo.mpr ⟨hvBound, hv⟩, hvFlag⟩
    exact mem_filter.mpr ⟨hT, ((far_witness_iff hu).mp hwA).2.2, hFlagB, v, hvMem, hN⟩
  · intro hn
    obtain ⟨hT, hFlagA, hFlagB, v, hvMem, hN⟩ := mem_filter.mp hn
    obtain ⟨hvC, hvFlag⟩ := mem_filter.mp hvMem
    have hv := (mem_coreUpTo.mp hvC).2
    have hv5 : 5 ≤ v := by have := hv.1; omega
    have hLe : farRight u ≤ n := by unfold farRight; omega
    have hLeftEq : n - farRight u = nearRight v + 6 := by unfold nearRight farRight; omega
    have hwA := (far_witness_iff hu).mpr ⟨hLe, hLeftEq.symm ▸ hvFlag, hFlagA⟩
    have hwB := (near_witness_iff_core_pair (mem_filter.mp hT).2 hu).mpr ⟨hFlagB, v, hv, hN⟩
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hT, hwA⟩, mem_filter.mpr ⟨hT, hwB⟩⟩

theorem fiber_card_add_inter (X u : ℕ) :
    (fiber X u).card + (farFiber X u ∩ nearFiber X u).card =
      (farFiber X u).card + (nearFiber X u).card :=
  card_union_add_card_inter _ _

end

end Chen39CommonCoreCount
