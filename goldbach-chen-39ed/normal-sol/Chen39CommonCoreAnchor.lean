import Chen39CommonCoreSupply
import ChenGrowingShift

namespace Chen39CommonCoreAnchor

open Finset Filter Sol39ChenObstruction Chen39CommonCoreCount Chen39CommonCoreSupply
open Chen39HardPairGeometry (Witness farRight)
open Chen39SharedCoreNecessity (Core mem_coreUpTo)
open ChenRightWindowLogTwo (scaleLog)
open ChenRightWindowLogTwo.Fixed (fixedRightHits)
open scoped Classical Topology

noncomputable section

/-- The first common core gives unconditional true first-branch targets in the
original window. Its forced companion is the allowed square 25. -/
theorem far_fiber_five_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * (X : ℝ) / scaleLog X ^ 2 ≤ ((farFiber X 5).card : ℝ) := by
  obtain ⟨θ, K, hθ, _, hK, X₀, hSupply⟩ :=
    ChenGrowingShift.growing_right_hits
  refine ⟨K / 900, by positivity, ?_⟩
  have hPower := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₀, hPower.eventually_ge_atTop (30 : ℝ)]
    with X hX hPow
  have hw := Chen39HardPairGeometry.legal_twenty_five_examples.1
  have hHits := hSupply X hX 30 29 17 (by decide) (by decide) hPow
    (by decide) (by decide) (by decide) (by decide) (by decide) hw.2.2.1 hw.2.2.2
  have hSub : fixedRightHits X 30 ((29 + 17) % 30) 17 ⊆ farFiber X 5 := by
    intro n hn
    obtain ⟨hI, h30, _, p, hpN, hp, hq, hT⟩ := mem_filter.mp hn
    have hnCan : n ∈ Candidates X := mem_filter.mpr ⟨hI, h30⟩
    have hW : Witness n (farRight 5) := by
      change Witness n 17
      exact ⟨by omega, by rwa [show n - 17 = p by omega], hq, hT⟩
    exact mem_filter.mpr ⟨hnCan, hW⟩
  calc
    _ = K * (X : ℝ) / ((30 : ℝ) ^ 2 * scaleLog X ^ 2) := by ring
    _ ≤ ((fixedRightHits X 30 ((29 + 17) % 30) 17).card : ℝ) := hHits
    _ ≤ _ := by exact_mod_cast card_le_card hSub

theorem regularMass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * (X : ℝ) / scaleLog X ^ 2 ≤ (regularMass X : ℝ) := by
  obtain ⟨c, hc, hCount⟩ := far_fiber_five_lower
  refine ⟨c, hc, ?_⟩
  filter_upwards [hCount, eventually_ge_atTop (23 : ℕ)] with X hCountX hX
  have hU : 5 ∈ cores X := by
    apply mem_coreUpTo.mpr
    refine ⟨?_, ?_⟩
    · change 5 ≤ Chen39CoreSumsetCapacity.coreTop X
      rw [Chen39CoreSumsetCapacity.coreTop_formula]
      omega
    · change 5 % 6 = 5 ∧ Nat.Prime 5 ∧ Nat.Prime 23
      decide
  have hFar : 5 ∈ farStock X :=
    mem_filter.mpr ⟨hU, Chen39HardPairGeometry.legal_twenty_five_examples.1.2.2.1⟩
  have hActive : 5 ∈ activeStock X := mem_union_left _ hFar
  have hC : (farFiber X 5).card ≤ regularMass X := by
    rw [regularMass_eq_fibers]
    exact (card_le_card (subset_union_left : farFiber X 5 ⊆ fiber X 5)).trans
      (single_le_sum (f := fun u => (fiber X u).card) (fun _ _ => Nat.zero_le _) hActive)
  exact hCountX.trans (Nat.cast_le.mpr hC)

theorem core_without_either_lift : Core 59 ∧ ¬farFlag 59 ∧ ¬nearFlag 59 := by
  refine ⟨?_, ?_, ?_⟩
  · change 59 % 6 = 5 ∧ Nat.Prime 59 ∧ Nat.Prime 293
    norm_num
  · intro h
    exact (by norm_num : ¬ Nat.Prime 287) h.1
  · intro h
    exact (by norm_num : ¬ Nat.Prime 299) h.1

end

end Chen39CommonCoreAnchor
