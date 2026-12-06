import ChenFiniteShiftCounting
import ChenCommonRoughLeft
import ChenTripleBrunOverlap

namespace ChenFiniteShiftAmplification

open Finset Filter Chen39NextPositive ChenSquareSample.ChenMinor
open Sol39ChenObstruction (RightChens RightWindowHits)
open ChenFiniteShiftCounting ChenCommonRoughLeft ChenTripleBrunOverlap
open scoped Classical Topology

/-- Taking the smaller of the two left summands embeds each collision into
the three-form sifted set at the positive difference of the right endpoints. -/
theorem ordered_intersection_le_triple {X q r : ℕ} {α : ℝ} {P : Finset ℕ}
    (hqr : q < r) (hP : P ⊆ rightRoughChens X α) :
    (shiftTargets X P q ∩ shiftTargets X P r).card ≤ (roughTriple X α (r - q)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n - r)
  · intro n hn
    change n - r ∈ roughTriple X α (r - q)
    obtain ⟨hnq, hnr⟩ := mem_inter.mp hn
    obtain ⟨p, hp, _, hnp⟩ := mem_shiftTargets.mp hnq
    obtain ⟨b, hb, _, hnb⟩ := mem_shiftTargets.mp hnr
    obtain ⟨hbWindow, _, _, hbRough⟩ := mem_rightRoughChens.mp (hP hb)
    have hpRough := (mem_rightRoughChens.mp (hP hp)).2.2.2
    obtain ⟨hbLo, hbHi⟩ := mem_Icc.mp hbWindow
    have hDiff : b + (r - q) = p := by omega
    rw [show n - r = b by omega]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hbHi⟩, ?_⟩
    intro ℓ hℓ hCut
    refine ⟨(hbRough ℓ hℓ hCut).1, (hbRough ℓ hℓ hCut).2, ?_⟩
    rw [hDiff]
    exact (hpRough ℓ hℓ hCut).1
  · intro n hn m hm hEq
    change n - r = m - r at hEq
    obtain ⟨b, _, _, hb⟩ := mem_shiftTargets.mp (mem_inter.mp hn).2
    obtain ⟨b', _, _, hb'⟩ := mem_shiftTargets.mp (mem_inter.mp hm).2
    omega

private theorem eventual_ordered_intersection_le_log_cube {P : ℕ → Finset ℕ} {α : ℝ}
    (hα : 0 < α) (hP : ∀ᶠ X : ℕ in atTop, P X ⊆ rightRoughChens X α)
    {q r : ℕ} (hqr : q < r) (hq : q ∈ validRightEndpoints) (hr : r ∈ validRightEndpoints) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      (((shiftTargets X (P X) q ∩ shiftTargets X (P X) r).card : ℝ)) ≤
        K * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  have hq6 : q % 6 = 5 := hq.1
  have hr6 : r % 6 = 5 := hr.1
  have hDiv : 6 ∣ r - q := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨K, hK, hCount⟩ := eventually_card_roughTriple_le_log_cube (Nat.sub_pos_of_lt hqr) hDiv hα
  refine ⟨K, hK, ?_⟩
  filter_upwards [hP, hCount] with X hPX hCountX
  exact le_trans (by exact_mod_cast ordered_intersection_le_triple hqr hPX) hCountX

/-- Every pair of distinct genuine shifts has a log-cube intersection bound. -/
theorem eventual_intersection_le_log_cube {P : ℕ → Finset ℕ} {α : ℝ}
    (hα : 0 < α) (hP : ∀ᶠ X : ℕ in atTop, P X ⊆ rightRoughChens X α)
    {q r : ℕ} (hqr : q ≠ r) (hq : q ∈ validRightEndpoints) (hr : r ∈ validRightEndpoints) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      (((shiftTargets X (P X) q ∩ shiftTargets X (P X) r).card : ℝ)) ≤
        K * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  rcases lt_or_gt_of_ne hqr with h | h
  · exact eventual_ordered_intersection_le_log_cube hα hP h hq hr
  · simpa only [inter_comm (shiftTargets _ _ r) (shiftTargets _ _ q)] using
      eventual_ordered_intersection_le_log_cube hα hP h hr hq

/-- The rank and the positive lower-bound constant are chosen before the
finite set of shifts. All of its targets use the support of one genuine weight. -/
theorem common_genuine_shift_union_log_sq :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ c : ℝ, 0 < c ∧
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ validRightEndpoints → ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (F.biUnion (shiftTargets X (rightBlockSupport X k))) ⊆ RightWindowHits X ∧
        c * (F.card : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
          ((F.biUnion (shiftTargets X (rightBlockSupport X k))).card : ℝ) := by
  obtain ⟨k, hα, a, ha, X₀, hBlock⟩ := right_genuine_block_log_two
  let P (X : ℕ) := rightBlockSupport X k
  have hRough : ∀ᶠ X : ℕ in atTop, P X ⊆ rightRoughChens X (rankAlpha k) :=
    (eventually_ge_atTop X₀).mono (fun X hX => (hBlock X hX).1)
  have hLeft : ∀ᶠ X : ℕ in atTop, P X ⊆ RightChens X ∧
      a * (X : ℝ) / scaleLog X ^ 2 ≤ ((P X).card : ℝ) := by
    filter_upwards [eventually_ge_atTop X₀] with X hX
    obtain ⟨hSet, hMass⟩ := hBlock X hX
    refine ⟨?_, hMass⟩
    intro p hp
    obtain ⟨hpWindow, hpChen, hpMod, _⟩ := mem_rightRoughChens.mp (hSet hp)
    exact mem_filter.mpr ⟨hpWindow, hpChen, hpMod⟩
  refine ⟨k, hα, a / 100, by positivity, ?_⟩
  intro F hF
  apply eventually_atTop.mp (finite_shift_union_lower_of_pair_bounds ha hLeft F hF ?_)
  intro q hq r hr
  obtain ⟨hrq, hrF⟩ := mem_erase.mp hr
  obtain ⟨K, _, hK⟩ := eventual_intersection_le_log_cube hα hRough hrq.symm (hF hq) (hF hrF)
  exact ⟨K, hK⟩

/-- An absolute constant works for every fixed finite family of right endpoints. -/
theorem finite_true_endpoints_log_sq :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Finset ℕ, (F : Set ℕ) ⊆ validRightEndpoints → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (F.card : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((RightWindowHits X).card : ℝ) := by
  obtain ⟨_, _, c, hc, h⟩ := common_genuine_shift_union_log_sq
  refine ⟨c, hc, fun F hF => ?_⟩
  obtain ⟨X₀, hFcount⟩ := h F hF
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hSubset, hCount⟩ := hFcount X hX
  exact hCount.trans (by exact_mod_cast card_le_card hSubset)

theorem success_ratio_tendsto_atTop_of_infinite (hInfinite : validRightEndpoints.Infinite) :
    Tendsto (fun X : ℕ => ((RightWindowHits X).card : ℝ) / ((X : ℝ) / Real.log (X : ℝ) ^ 2)) atTop atTop := by
  obtain ⟨c, hc, h⟩ := finite_true_endpoints_log_sq
  exact tendsto_ratio_of_finite_bounds hc (fun F hF => eventually_atTop.mpr (h F hF)) hInfinite

end ChenFiniteShiftAmplification
