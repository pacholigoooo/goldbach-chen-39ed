import Chen39CofactorLowerTail
import Chen39BothEndDebits

/-! Both ends of the composite least-factor range on the actual
    squarefree Chen candidates, with an explicit frozen lower-tail target. -/

namespace Chen39MiddleCofactor

open Finset Filter Sol39Chen Chen39CofactorLowerTail Chen39SmallCofactorEstimate
open ChenHighBandAsymptotic ChenNearRightProductSquarefree
open scoped Classical
noncomputable section

def endWeight (S : Finset ℕ) (Y U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
    ((q + 6).minFac ≤ Y ∨ U ≤ (q + 6).minFac)), rightWeight q

def middleWeight (S : Finset ℕ) (Y U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
    Y < (q + 6).minFac ∧ (q + 6).minFac < U), rightWeight q

theorem split_composite (S : Finset ℕ) (Y U : ℕ) :
    smallCompositeWeight S Y + largeCompositeWeight S Y = endWeight S Y U + middleWeight S Y U := by
  unfold smallCompositeWeight largeCompositeWeight endWeight middleWeight
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  simp only [lt_iff_not_ge]
  by_cases htwo : (q + 6).primeFactorsList.length = 2 <;>
    by_cases hlo : (q + 6).minFac ≤ Y <;> by_cases hhi : U ≤ (q + 6).minFac <;>
    simp_all [rightWeight]
  split_ifs <;> first | rfl | omega

def centralRemainder (X z n : ℕ) (β : ℝ) : ℝ :=
  let S := productSquarefreeAnchored X z n β
  let Y := subpowerCut X
  (∑ q ∈ S, rightWeight q) - middleWeight S Y (highCut X Y)

theorem failure_central_small {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z, ¬HasRepresentation n →
      centralRemainder X z n β ≤ ε * X / Real.log X ^ 2 := by
  let ξ := min (β / 2) (1 / 16384)
  have hξ : 0 < ξ := lt_min (by positivity) (by norm_num)
  have hξsmall : ξ ≤ min (β / 2) (1 / 8192) :=
    le_min (min_le_left ..) ((min_le_right ..).trans (by norm_num))
  have hexp : 4129 * ξ < 1 / 2 := by
    linarith only [show ξ ≤ 1 / 16384 from min_le_right ..]
  filter_upwards [Chen39BothEndDebits.eventually_physical_both_ends hβ hξ hξsmall hexp hε,
    eventually_subpower_cut hξ, eventually_ge_atTop (120 : ℕ)] with X h hY hX
  intro n hn hn' z hf
  let S := productSquarefreeAnchored X z n β
  let Y := subpowerCut X
  let U := highCut X Y
  have hend : endWeight S Y U ≤ ε * X / Real.log X ^ 2 := h n hn hn' z Y hY.1 hY.2.1 hY.2.2
  have hsplit : (∑ q ∈ S, rightWeight q) = endWeight S Y U + middleWeight S Y U := by
    apply (failure_mass_eq (Y := Y) (hfail := hf) (hS := ?_)).trans (split_composite S Y U)
    intro q hq
    have hq' := Chen39SmallCofactorCandidates.mem_candidate hX hβ hξsmall hq
    exact ⟨hq'.le_target, hq'.genuine.1, hq'.genuine.2, hq'.shift_squarefree⟩
  change (∑ q ∈ S, rightWeight q) - middleWeight S Y U ≤ _
  rwa [hsplit, add_sub_cancel_right]

def lowCentral (X z : ℕ) (β ε : ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n => centralRemainder X z n β ≤ ε * X / Real.log X ^ 2

def CentralLowerTail (z : ℕ → ℕ) (β ε : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((lowCentral X (z X) β ε).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_central_lower_tail {β ε : ℝ} {z : ℕ → ℕ}
    (hβ : 0 < β) (hε : 0 < ε) (h : CentralLowerTail z β ε) : FrozenRightBound := by
  obtain ⟨δ, C, hd, hd', hC, T, hT⟩ := h
  obtain ⟨U, hU⟩ := eventually_atTop.mp (failure_central_small hβ hε)
  refine ⟨δ, C, hd, hd', hC, max T U, fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := lowCentral X (z X) β ε) ?_))
    (hT X ((le_max_left ..).trans hX))
  intro n hn
  obtain ⟨hw, hm, hf⟩ := mem_filter.mp hn
  obtain ⟨hl, hh⟩ := mem_Icc.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hm⟩,
    hU X ((le_max_right ..).trans hX) n (by omega) hh _ hf⟩

#print axioms split_composite
#print axioms failure_central_small
#print axioms frozen_of_central_lower_tail

end
end Chen39MiddleCofactor
