import Chen39SharedCoreNecessity
import Chen39HardPairGeometry
import Mathlib.Data.Finset.Sym

/-! Exact core scale and unordered capacity for the second mod-five branch. -/

set_option autoImplicit false

namespace Chen39CoreSumsetCapacity

open Finset Filter Chen39SharedCoreNecessity Chen39HardPairGeometry Chen39Third
open Sol39ChenObstruction (FrozenClaim Good Candidates)
open scoped Classical Sym2 Topology

noncomputable section

open private Chen39Third.good_count_of_frozen from Chen39ThirdCapacity

/-- The last possible target in the row, whenever that row is nonempty. -/
def targetTop (X : ℕ) : ℕ := 30 * ((2 * X - 16) / 30) + 16

def coreTop (X : ℕ) : ℕ := (targetTop X - 21) / 5

theorem target_le_targetTop {X n : ℕ} (hn : n % 30 = 16) (hX : n ≤ 2 * X) :
    n ≤ targetTop X := by
  unfold targetTop
  omega

theorem coreTop_formula (X : ℕ) : coreTop X = 6 * ((2 * X - 16) / 30) - 1 := by
  unfold coreTop targetTop
  omega

private theorem core_lower {u : ℕ} (hu : u % 6 = 5) : 5 ≤ u := by omega

theorem coreAtTop_eq_size_cap (X : ℕ) :
    coreUpTo (coreTop X) = coreUpTo ((2 * X - 21) / 5) := by
  ext u
  rw [mem_coreUpTo, mem_coreUpTo]
  constructor
  · rintro ⟨hBound, hu⟩
    have hu5 := core_lower hu.1
    refine ⟨?_, hu⟩
    unfold coreTop targetTop at hBound
    omega
  · rintro ⟨hBound, hu⟩
    have hu5 := core_lower hu.1
    have hRow : (5 * u + 21) % 30 = 16 := by have := hu.1; omega
    have hTop := target_le_targetTop hRow (show 5 * u + 21 ≤ 2 * X by omega)
    exact ⟨by unfold coreTop; omega, hu⟩

/-- Both branches have the same sharp upper scale. In the 23-branch the
left summand belongs to the common affine pair stock as well. -/
theorem regular_core_geometry {n q N : ℕ} (hRow : n % 30 = 16) (hnN : n ≤ N)
    (hW : Witness n q) (hp : 5 < n - q) (hq : 5 < q) :
    (q % 30 = 17 ∧ ∃ u ∈ coreUpTo ((N - 21) / 5), q = farRight u) ∨
    (q % 30 = 23 ∧ ∃ u ∈ coreUpTo ((N - 21) / 5),
      ∃ v ∈ coreUpTo ((N - 21) / 5),
        q = nearRight u ∧ n - q = nearRight v ∧ 5 * (u + v) = n + 4) := by
  have hSum := Nat.sub_add_cancel hW.1
  have hCases := regular_affine_cover (by omega : n % 6 = 4)
    (Or.inl (by omega : n % 5 = 1)) hW hp hq
  dsimp only at hCases
  rcases hCases with ⟨_, u, huP, hu6, hU, _⟩ | ⟨_, u, huP, hu6, hU, hLeft⟩ | ⟨h4, _⟩
  · have hQ30 := hU ▸ (right_affine_residues (core_lower hu6) hu6).1
    have hP30 : (n - q) % 30 = 29 := by omega
    have hP29 : 29 ≤ n - q := by omega
    have hT : 5 * u - 2 = q + 6 := by dsimp [farRight] at hU; omega
    have hBound : u ≤ (N - 21) / 5 := by dsimp [farRight] at hU; omega
    exact Or.inl ⟨hQ30, u, mem_coreUpTo.mpr ⟨hBound, hu6, huP, hT.symm ▸ hW.2.2.2.1⟩, hU⟩
  · rcases hLeft with ⟨_, v, hvP, hv6, hV, hE⟩ | ⟨h4, _⟩
    · have hQ30 : q % 30 = 23 := hU ▸ (right_affine_residues (core_lower hu6) hu6).2
      have hP30 : (n - q) % 30 = 23 := hV ▸ (right_affine_residues (core_lower hv6) hv6).2
      have hBoundU : u ≤ (N - 21) / 5 := by dsimp [nearRight] at hU; omega
      have hBoundV : v ≤ (N - 21) / 5 := by dsimp [nearRight] at hV; omega
      have hPrimeU : (nearRight u).Prime := hU ▸ hW.2.2.1.1
      have hPrimeV : (nearRight v).Prime := hV ▸ hW.2.1.1
      exact Or.inr ⟨hQ30, u, mem_coreUpTo.mpr ⟨hBoundU, hu6, huP, hPrimeU⟩,
        v, mem_coreUpTo.mpr ⟨hBoundV, hv6, hvP, hPrimeV⟩, hU, hV, hE⟩
    · omega
  · omega

/-- The eligible right core in the 23-branch, after the common two primes. -/
def branchBCores (Y : ℕ) : Finset ℕ :=
  (coreUpTo Y).filter fun u => (5 * u + 4).Prime ∧ P2 (5 * u + 6)

def branchBTargets (X : ℕ) : Finset ℕ :=
  (Sol39ChenObstruction.Candidates X).filter fun n =>
    ∃ q, q % 30 = 23 ∧ 5 < n - q ∧ Witness n q

theorem branchB_witness_core_data {X n q : ℕ} (hn : n ∈ Candidates X)
    (hQr : q % 30 = 23) (hp : 5 < n - q) (hW : Witness n q) :
    ∃ u ∈ branchBCores (coreTop X), ∃ v ∈ coreUpTo (coreTop X),
      q = nearRight u ∧ n - q = nearRight v ∧ 5 * (u + v) = n + 4 := by
  obtain ⟨hWin, hRow⟩ := mem_filter.mp hn
  have hTop := target_le_targetTop hRow (mem_Icc.mp hWin).2
  rcases regular_core_geometry hRow hTop hW hp (by omega) with
    hA | ⟨_, u, hu, v, hv, hU, hV, hSum⟩
  · omega
  have hu5 := core_lower (mem_coreUpTo.mp hu).2.1
  have hValid : Witness n (nearRight u) := hU ▸ hW
  obtain ⟨_, _, _, _, hSix, hEight⟩ := (near_right_witness_iff hu5).mp hValid
  exact ⟨u, mem_filter.mpr ⟨hu, hSix, hEight⟩, v, hv, hU, hV, hSum⟩

/-- Unordered pairs drawn from C with at least one member in B, represented
by the cross pairs and the unordered pairs inside B. -/
def unorderedMeet (B C : Finset ℕ) : Finset (Sym2 ℕ) :=
  ((B ×ˢ (C \ B)).image (fun uv => s(uv.1, uv.2))) ∪ B.sym2

theorem unorderedMeet_card {B C : Finset ℕ} (hBC : B ⊆ C) :
    (unorderedMeet B C).card = B.card * (C.card - B.card) + (B.card + 1).choose 2 := by
  unfold unorderedMeet
  have hDisjoint : Disjoint ((B ×ˢ (C \ B)).image (fun uv => s(uv.1, uv.2))) B.sym2 := by
    apply disjoint_left.mpr
    intro z hz hB
    obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
    exact (mem_sdiff.mp (mem_product.mp huv).2).2 ((mk_mem_sym2_iff.mp hB).2)
  rw [card_union_of_disjoint hDisjoint, card_image_of_injOn, card_product,
    card_sdiff_of_subset hBC, card_sym2]
  intro uv huv vw hvw he
  rcases Sym2.mk_eq_mk_iff.mp he with h | h
  · exact h
  · have hb : uv.1 ∈ B := (mem_product.mp huv).1
    have hn : vw.2 ∉ B := (mem_sdiff.mp (mem_product.mp hvw).2).2
    exact (hn (by simpa only [h, Prod.fst_swap] using hb)).elim

theorem mem_unorderedMeet_of_mem {B C : Finset ℕ} {u v : ℕ}
    (hu : u ∈ B) (hv : v ∈ C) : s(u, v) ∈ unorderedMeet B C := by
  by_cases hvB : v ∈ B
  · exact mem_union_right _ (mk_mem_sym2_iff.mpr ⟨hu, hvB⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨(u, v), mem_product.mpr
      ⟨hu, mem_sdiff.mpr ⟨hv, hvB⟩⟩, rfl⟩)

def nearTarget : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun u v => 5 * (u + v) - 4, fun u v => by
    change 5 * (u + v) - 4 = 5 * (v + u) - 4
    rw [Nat.add_comm u v]⟩

private theorem nearTarget_mk (u v : ℕ) : nearTarget s(u, v) = 5 * (u + v) - 4 := rfl

theorem branchBTargets_eq_image (X : ℕ) :
    branchBTargets X = (Sol39ChenObstruction.Candidates X) ∩
      ((unorderedMeet (branchBCores (coreTop X)) (coreUpTo (coreTop X))).image nearTarget) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hn, q, hRowQ, hp, hW⟩ := mem_filter.mp hn
    obtain ⟨u, hu, v, hv, _, _, hE⟩ := branchB_witness_core_data hn hRowQ hp hW
    have hPair := mem_unorderedMeet_of_mem hu hv
    exact mem_inter.mpr ⟨hn, mem_image.mpr ⟨s(u, v), hPair, by rw [nearTarget_mk]; omega⟩⟩
  · intro hn
    obtain ⟨hn, hz⟩ := mem_inter.mp hn
    obtain ⟨z, hz, he⟩ := mem_image.mp hz
    have hLift : ∃ u ∈ branchBCores (coreTop X), ∃ v ∈ coreUpTo (coreTop X), z = s(u, v) := by
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
        exact ⟨uv.1, (mem_product.mp huv).1, uv.2, (mem_sdiff.mp (mem_product.mp huv).2).1, rfl⟩
      · induction z using Sym2.ind with
        | _ u v =>
          have h := mk_mem_sym2_iff.mp hz
          exact ⟨u, h.1, v, (mem_filter.mp h.2).1, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := hLift
    obtain ⟨huC, hU6, hU8⟩ := mem_filter.mp hu
    obtain ⟨_, hu6, huP, huQ⟩ := mem_coreUpTo.mp huC
    obtain ⟨_, hv6, hvP, hvQ⟩ := mem_coreUpTo.mp hv
    have hu5 := core_lower hu6
    have hv5 := core_lower hv6
    have hNR := (right_affine_residues hu5 hu6).2
    rw [nearTarget_mk] at he
    have hQn : nearRight u ≤ n := by unfold nearRight; omega
    have hP : n - nearRight u = nearRight v := by unfold nearRight; omega
    have hPl : 5 < n - nearRight u := by unfold nearRight at hP; omega
    have hChen : Chen (n - nearRight u) := by
      rw [hP]
      have hEq : nearRight v + 2 = 5 * v := by unfold nearRight; omega
      have hFact := (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) hvP.ne_zero).length_eq
      rw [List.length_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
        Nat.primeFactorsList_prime hvP] at hFact
      refine ⟨hvQ, ?_⟩
      change (nearRight v + 2).primeFactorsList.length ≤ 2
      rw [hEq, hFact]
      simp
    have hW := (near_right_witness_iff hu5).mpr ⟨hQn, hChen, huP, huQ, hU6, hU8⟩
    exact mem_filter.mpr ⟨hn, nearRight u, hNR, hPl, hW⟩

theorem branchBTargets_card (X : ℕ) :
    (branchBTargets X).card ≤
      let B := branchBCores (coreTop X)
      let C := coreUpTo (coreTop X)
      B.card * (C.card - B.card) + (B.card + 1).choose 2 := by
  dsimp only
  rw [branchBTargets_eq_image]
  apply (card_le_card inter_subset_right).trans
  exact card_image_le.trans_eq (unorderedMeet_card (filter_subset _ _))

theorem unorderedMeet_subset_sym2 {B C : Finset ℕ} (hBC : B ⊆ C) :
    unorderedMeet B C ⊆ C.sym2 := by
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · obtain ⟨uv, huv, rfl⟩ := mem_image.mp hz
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    exact mk_mem_sym2_iff.mpr ⟨hBC hu, (mem_sdiff.mp hv).1⟩
  · exact sym2_mono hBC hz

/-- A positive proportion of targets covered by this branch requires
square-root many distinct common cores. -/
theorem branchBTargets_card_choose (X : ℕ) :
    (branchBTargets X).card ≤ ((coreUpTo (coreTop X)).card + 1).choose 2 := by
  rw [branchBTargets_eq_image, ← card_sym2]
  apply (card_le_card inter_subset_right).trans
  exact card_image_le.trans (card_le_card (unorderedMeet_subset_sym2 (filter_subset _ _)))

/-- In the second branch at least one of the two cores is comparable
to the target, even when the other one is small. -/
theorem branchB_has_large_core {X n : ℕ} (hn : n ∈ branchBTargets X) :
    ∃ u ∈ coreUpTo (coreTop X), n + 4 ≤ 10 * u := by
  obtain ⟨hn, q, hQr, hp, hW⟩ := mem_filter.mp hn
  obtain ⟨u, hu, v, hv, _, _, hSum⟩ := branchB_witness_core_data hn hQr hp hW
  rcases le_total u v with h | h
  · exact ⟨v, hv, by omega⟩
  · exact ⟨u, (mem_filter.mp hu).1, by omega⟩

/-- A link records the actual right summand, retaining distinct
representations at the same target. -/
def branchBLinks (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Candidates X) ×ˢ range (2 * X + 1)).filter fun nq =>
    nq.2 % 30 = 23 ∧ 5 < nq.1 - nq.2 ∧ Witness nq.1 nq.2

theorem branchBLinks_card (X : ℕ) :
    (branchBLinks X).card ≤
      (branchBCores (coreTop X)).card * (coreUpTo (coreTop X)).card := by
  let F : ℕ × ℕ → ℕ × ℕ := fun uv => (5 * (uv.1 + uv.2) - 4, nearRight uv.1)
  let D := (branchBCores (coreTop X)) ×ˢ (coreUpTo (coreTop X))
  have hSub : branchBLinks X ⊆ D.image F := by
    rintro ⟨n, q⟩ hN
    obtain ⟨hRow, hQr, hp, hW⟩ := mem_filter.mp hN
    obtain ⟨u, hu, v, hv, hQ, _, hSum⟩ :=
      branchB_witness_core_data (mem_product.mp hRow).1 hQr hp hW
    refine mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, ?_⟩
    exact Prod.ext (by dsimp [F]; omega) hQ.symm
  exact (card_le_card hSub).trans (card_image_le.trans_eq (card_product _ _))

theorem branchBLinks_card_left_cap (X : ℕ) :
    (branchBLinks X).card ≤ (branchBCores (coreTop X)).card *
      (Chen39WeightedLift.fiveCofactorPrimes (2 * X)).card := by
  let F : ℕ × ℕ → ℕ × ℕ := fun up => (nearRight up.1 + up.2, nearRight up.1)
  let D := (branchBCores (coreTop X)) ×ˢ (Chen39WeightedLift.fiveCofactorPrimes (2 * X))
  have hSub : branchBLinks X ⊆ D.image F := by
    rintro ⟨n, q⟩ hN
    obtain ⟨hRow, hQr, hp, hW⟩ := mem_filter.mp hN
    have hCandidate := (mem_product.mp hRow).1
    obtain ⟨u, hu, v, hv, hQ, hV, _⟩ :=
      branchB_witness_core_data hCandidate hQr hp hW
    have hv6 := (mem_coreUpTo.mp hv).2.1
    have hvP := (mem_coreUpTo.mp hv).2.2.1
    have hv5 := core_lower hv6
    have hVeq : n - q + 2 = 5 * v := by unfold nearRight at hV; omega
    have hLeft : n - q ∈ Chen39WeightedLift.fiveCofactorPrimes (2 * X) := by
      have hBound := (mem_Icc.mp (mem_filter.mp hCandidate).1).2
      refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hW.2.1.1⟩,
        ⟨v, hVeq⟩, ?_⟩
      exact (show (n - q + 2) / 5 = v by omega).symm ▸ hvP
    have hQle := hW.1
    refine mem_image.mpr ⟨(u, n - q), mem_product.mpr ⟨hu, hLeft⟩, ?_⟩
    exact Prod.ext (by dsimp [F]; omega) hQ.symm
  exact (card_le_card hSub).trans (card_image_le.trans_eq (card_product _ _))

def branchATargets (X : ℕ) : Finset ℕ :=
  (Candidates X).filter fun n =>
    ∃ q, q % 30 = 17 ∧ 5 < n - q ∧ Witness n q

/-- The only exceptional affine shifts needed for this upper bound are 3 and 5. -/
theorem good_le_branches (X : ℕ) :
    (Good X).card ≤ 2 * (ChenPrimesLE (2 * X)).card +
      (branchATargets X).card + (branchBTargets X).card := by
  let L := ChenPrimesLE (2 * X)
  let S₃ := L.image (· + 3)
  let S₅ := L.image (· + 5)
  have hCover : Good X ⊆ (S₃ ∪ S₅) ∪ branchATargets X ∪ branchBTargets X := by
    intro n hn
    obtain ⟨hC, hRep⟩ := mem_filter.mp hn
    obtain ⟨hWin, hRow⟩ := mem_filter.mp hC
    have hN := (mem_Icc.mp hWin).2
    obtain ⟨q, hW⟩ := (exists_iff_frozen n).mpr hRep
    have hSum := Nat.sub_add_cancel hW.1
    have hLeft : n - q ∈ L := mem_chenPrimesLE.mpr ⟨by omega, hW.2.1⟩
    have hRight : q ∈ L := mem_chenPrimesLE.mpr ⟨hW.1.trans hN, hW.2.2.1⟩
    rcases small_or_regular (by omega : n % 6 = 4) hW with h5 | h3 | hp5 | ⟨hp, hq⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨n - q, hLeft, by omega⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨q, hRight, by omega⟩)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨q, hRight, by omega⟩)))
    · rcases regular_core_geometry hRow hN hW hp hq with hA | hB
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hC, q, hA.1, hp, hW⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hC, q, hB.1, hp, hW⟩)
  have h₃ : S₃.card ≤ L.card := card_image_le
  have h₅ : S₅.card ≤ L.card := card_image_le
  have hSmall := card_union_le S₃ S₅
  have hA := card_union_le (S₃ ∪ S₅) (branchATargets X)
  have hB := card_union_le ((S₃ ∪ S₅) ∪ branchATargets X) (branchBTargets X)
  have hN := card_le_card hCover
  change _ ≤ 2 * L.card + _ + _
  omega

/-- A power-exception covering either has a positive-density first branch or
already requires square-root many distinct common cores at the sharp cutoff. -/
theorem frozen_far_or_core_sqrt (hFrozen : FrozenClaim) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / 960 ≤ ((branchATargets X).card : ℝ) ∨
      Real.sqrt ((X : ℝ) / 480) ≤ ((coreUpTo (coreTop X)).card : ℝ) + 1 := by
  obtain ⟨K, hK, hUpper⟩ := chen_capacity_estimate
  have hLogT := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Chen39Third.good_count_of_frozen hFrozen, hUpper,
    hLogT.eventually_ge_atTop (max 1 (960 * K))]
    with X hGood hUp hL
  let P := ((ChenPrimesLE (2 * X)).card : ℝ)
  let C := (coreUpTo (coreTop X)).card
  let L := Real.log (X : ℝ)
  have hL₀ : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hV : 1 + Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hL₀]
  change P * L ^ (2 : ℕ) ≤ K * (X : ℝ) * (1 + Real.log L) at hUp
  have hPL : P * L ≤ K * (X : ℝ) := by
    apply (mul_le_mul_iff_left₀ hL₀).mp
    rw [mul_assoc, ← pow_two]
    exact hUp.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  have hSmall : 2 * P ≤ (X : ℝ) / 480 := by
    have hPK := (mul_le_mul_of_nonneg_left ((le_max_right 1 (960 * K)).trans hL)
      (show 0 ≤ P by dsimp [P]; positivity)).trans hPL
    have hP' : K * (960 * P) ≤ K * (X : ℝ) := by
      calc
        _ = P * (960 * K) := by ring
        _ ≤ _ := hPK
    have hN := (mul_le_mul_iff_right₀ hK).mp hP'
    linarith only [hN]
  have hCover : ((Good X).card : ℝ) ≤ 2 * P +
      ((branchATargets X).card : ℝ) + ((branchBTargets X).card : ℝ) := by
    dsimp only [P]
    exact_mod_cast good_le_branches X
  by_cases hA : (X : ℝ) / 960 ≤ ((branchATargets X).card : ℝ)
  · exact Or.inl hA
  · have hB : (X : ℝ) / 960 ≤ ((branchBTargets X).card : ℝ) := by
      linarith only [hGood, hCover, hSmall, lt_of_not_ge hA]
    have hCap : 2 * (branchBTargets X).card ≤ (C + 1) * C := calc
      _ ≤ 2 * (C + 1).choose 2 := Nat.mul_le_mul_left 2 (branchBTargets_card_choose X)
      _ = ((C + 1) * C) / 2 * 2 := by
        rw [Nat.choose_two_right, show C + 1 - 1 = C by omega, Nat.mul_comm 2]
      _ ≤ _ := Nat.div_mul_le_self _ _
    have hCapR : (2 : ℝ) * ((branchBTargets X).card : ℝ) ≤ ((C : ℝ) + 1) * (C : ℝ) := by
      exact_mod_cast hCap
    have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
    exact Or.inr ((Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith only [hB, hCapR, hC]⟩)

/-- A lower bound on total incidences is sufficient, with no per-target
multiplicity bound required. `S` can count only the active right cores. -/
theorem near_linear_stock_of_total {M S : ℕ → ℕ} {a : ℝ}
    (hCapacity : ∀ᶠ X : ℕ in atTop,
      (M X : ℝ) ≤ 2 * (S X : ℝ) * ((ChenPrimesLE (2 * X)).card : ℝ))
    (hTotal : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ (2 : ℕ) ≤ (M X : ℝ) * Real.log (X : ℝ) ^ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ≤ (S X : ℝ) *
        Real.log (X : ℝ) ^ (a - 2) * (1 + Real.log (Real.log (X : ℝ))) := by
  obtain ⟨K, hK, hUpper⟩ := chen_capacity_estimate
  obtain ⟨c, hc, hLower⟩ := hTotal
  refine ⟨c / (2 * K), by positivity, ?_⟩
  filter_upwards [hUpper, hLower, hCapacity, eventually_ge_atTop (2 : ℕ)] with X hUp hLo hCap hX
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX₁ : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let C := (S X : ℝ)
  let P := ((ChenPrimesLE (2 * X)).card : ℝ)
  have hL₀ : 0 < L := Real.log_pos hX₁
  have hSplit : L ^ a = L ^ (2 : ℕ) * L ^ (a - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hL₀, show 2 + (a - 2) = a by ring]
  change P * L ^ (2 : ℕ) ≤ K * (X : ℝ) * V at hUp
  change c * (X : ℝ) ^ (2 : ℕ) ≤ (M X : ℝ) * L ^ a at hLo
  change (M X : ℝ) ≤ 2 * C * P at hCap
  have hBound : c * (X : ℝ) ^ (2 : ℕ) ≤ (X : ℝ) * ((C * L ^ (a - 2) * V) * (2 * K)) := by
    calc
      _ ≤ (M X : ℝ) * L ^ a := hLo
      _ ≤ (2 * C * P) * L ^ a := mul_le_mul_of_nonneg_right hCap (Real.rpow_nonneg hL₀.le _)
      _ = (2 * C * L ^ (a - 2)) * (P * L ^ (2 : ℕ)) := by rw [hSplit]; ring
      _ ≤ (2 * C * L ^ (a - 2)) * (K * (X : ℝ) * V) := by
        exact mul_le_mul_of_nonneg_left hUp (by dsimp only [C]; positivity)
      _ = _ := by ring
  have hCancel : c * (X : ℝ) ≤ (C * L ^ (a - 2) * V) * (2 * K) := by
    apply (mul_le_mul_iff_right₀ hX₀).mp
    convert hBound using 1
    ring
  change (c / (2 * K)) * (X : ℝ) ≤ C * L ^ (a - 2) * V
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 2 * K)).mpr hCancel

theorem near_linear_core_of_total {M : ℕ → ℕ} {a : ℝ}
    (hCapacity : ∀ᶠ X : ℕ in atTop,
      (M X : ℝ) ≤ 2 * ((coreUpTo (coreTop X)).card : ℝ) * ((ChenPrimesLE (2 * X)).card : ℝ))
    (hTotal : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ (2 : ℕ) ≤ (M X : ℝ) * Real.log (X : ℝ) ^ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ≤ ((coreUpTo (coreTop X)).card : ℝ) *
        Real.log (X : ℝ) ^ (a - 2) * (1 + Real.log (Real.log (X : ℝ))) :=
  near_linear_stock_of_total hCapacity hTotal

/-- A true double occurrence at the terminal common cofactor. -/
theorem sharp_scale_and_double_occurrence :
    46 ∈ Sol39ChenObstruction.Candidates 23 ∧ coreTop 23 = 5 ∧
      Witness 46 (farRight 5) ∧ Witness 46 (nearRight 5) := by
  refine ⟨?_, by decide, legal_twenty_five_examples.1, legal_twenty_five_examples.2.1⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by decide⟩, by decide⟩

#print axioms coreAtTop_eq_size_cap
#print axioms regular_core_geometry
#print axioms unorderedMeet_card
#print axioms branchBTargets_eq_image
#print axioms branchBTargets_card
#print axioms branchBTargets_card_choose
#print axioms branchB_has_large_core
#print axioms branchBLinks_card
#print axioms branchBLinks_card_left_cap
#print axioms frozen_far_or_core_sqrt
#print axioms near_linear_stock_of_total
#print axioms near_linear_core_of_total
#print axioms sharp_scale_and_double_occurrence

end
end Chen39CoreSumsetCapacity
