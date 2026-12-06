import ChenRoughLeftTail
import ChenQuadBrunOverlap
import ChenQuadLocalLoss

namespace ChenMovingEndpointBound

open Finset Filter ChenSquareSample.ChenMinor
open ChenFiniteShiftCounting ChenTrimmedShiftMoments ChenCommonRoughLeft
open ChenRoughLeftTail ChenQuadBrunOverlap
open Sol39ChenObstruction (RightChens RightWindowHits)
open ChenZeroTransfer (window failures)
open scoped Classical Topology

open private ChenTrimmedShiftMoments.card_hits_add_failures from ChenTrimmedShiftMoments

def endpointGap (q r : ℕ) : ℕ := max q r - min q r

noncomputable def penaltySum (H : ℕ) : ℝ :=
  ∑ q ∈ rightEndpointsUpTo H, ∑ r ∈ (rightEndpointsUpTo H).erase q, quadPenalty (endpointGap q r)

noncomputable def capLoss (H : ℕ) : ℝ := (1 + Real.log (Real.log (10 * ((H : ℝ) + 2)))) ^ 2

private theorem right_chens_of_rough_subset {X : ℕ} {α : ℝ} {P : Finset ℕ}
    (hP : P ⊆ rightRoughChens X α) : P ⊆ RightChens X := by
  intro p hp
  obtain ⟨hW, hC, hSix, _⟩ := mem_rightRoughChens.mp (hP hp)
  exact mem_filter.mpr ⟨hW, hC, hSix⟩

private theorem gap_positive_le_cap {H q r : ℕ} (hq : q ∈ rightEndpointsUpTo H)
    (hr : r ∈ (rightEndpointsUpTo H).erase q) : 0 < endpointGap q r ∧ endpointGap q r ≤ H ∧ 6 ∣ endpointGap q r := by
  obtain ⟨hqH, hqValid⟩ := mem_rightEndpointsUpTo.mp hq
  obtain ⟨hne, hrF⟩ := mem_erase.mp hr
  obtain ⟨hrH, hrValid⟩ := mem_rightEndpointsUpTo.mp hrF
  have hqSix : q % 6 = 5 := hqValid.1
  have hrSix : r % 6 = 5 := hrValid.1
  rcases lt_or_gt_of_ne hne with h | h
  · rw [endpointGap, max_eq_left h.le, min_eq_right h.le]
    exact ⟨by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
  · rw [endpointGap, max_eq_right h.le, min_eq_left h.le]
    exact ⟨by omega, by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩

theorem ordered_overlap_le_rough_quad {X q r : ℕ} {α : ℝ} {P : Finset ℕ}
    (hqr : q < r) (hP : P ⊆ rightRoughChens X α) :
    (shiftTargets X P q ∩ shiftTargets X P r).card ≤ (roughQuad X α (r - q)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n - r)
  · intro n hn
    change n - r ∈ roughQuad X α (r - q)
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
    rw [hDiff]
    exact ⟨(hbRough ℓ hℓ hCut).1, (hbRough ℓ hℓ hCut).2,
      (hpRough ℓ hℓ hCut).1, (hpRough ℓ hℓ hCut).2⟩
  · intro n hn m hm hEq
    change n - r = m - r at hEq
    obtain ⟨b, _, _, hb⟩ := mem_shiftTargets.mp (mem_inter.mp hn).2
    obtain ⟨b', _, _, hb'⟩ := mem_shiftTargets.mp (mem_inter.mp hm).2
    omega

private theorem overlap_le_rough_quad {X H q r : ℕ} {α : ℝ} {P : Finset ℕ}
    (hqr : q ≠ r) (hP : P ⊆ rightRoughChens X α) :
    (trimmedTargets X H P q ∩ trimmedTargets X H P r).card ≤ (roughQuad X α (endpointGap q r)).card := by
  have hTrim : trimmedLeft X H P ⊆ rightRoughChens X α := (filter_subset _ _).trans hP
  rcases lt_or_gt_of_ne hqr with h | h
  · simpa only [trimmedTargets, endpointGap, max_eq_right h.le, min_eq_left h.le] using
      ordered_overlap_le_rough_quad h hTrim
  · simpa only [trimmedTargets, endpointGap, max_eq_left h.le, min_eq_right h.le, inter_comm] using
      ordered_overlap_le_rough_quad h hTrim

/-- An analytic bound uniform in the gap can be summed over all pairs at any cap. -/
theorem overlap_sum_le_penalty_sum {X H : ℕ} {α K : ℝ} {P : Finset ℕ} (hP : P ⊆ rightRoughChens X α)
    (hBound : ∀ h : ℕ, 0 < h → 6 ∣ h → ((roughQuad X α h).card : ℝ) ≤
      K * quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4) :
    offDiagonal (rightEndpointsUpTo H) (trimmedTargets X H P) ≤
      K * penaltySum H * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  let Q := rightEndpointsUpTo H
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.erase q,
        K * quadPenalty (endpointGap q r) * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      obtain ⟨hPos, _, hSix⟩ := gap_positive_le_cap hq hr
      have hInj := overlap_le_rough_quad (H := H) (mem_erase.mp hr).1.symm hP
      exact (Nat.cast_le.mpr hInj).trans (hBound _ hPos hSix)
    _ = _ := by simp only [penaltySum, Q, mul_sum, sum_mul, sum_div]

/-- Pointwise control of each gap gives a uniform cap bound with the exact
number of ordered distinct pairs in the family. -/
theorem penalty_sum_le_cap (H : ℕ) {B : ℝ}
    (hB : ∀ h : ℕ, 0 < h → h ≤ H → 6 ∣ h → quadPenalty h ≤ B) :
    penaltySum H ≤ ((rightEndpointsUpTo H).card : ℝ) *
      (((rightEndpointsUpTo H).card - 1 : ℕ) : ℝ) * B := by
  let Q := rightEndpointsUpTo H
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.erase q, B := sum_le_sum (fun q hq => sum_le_sum (fun r hr => by
      obtain ⟨hPos, hCap, hSix⟩ := gap_positive_le_cap hq hr
      exact hB _ hPos hCap hSix))
    _ = ∑ _q ∈ Q, ((Q.card - 1 : ℕ) : ℝ) * B := by
      exact sum_congr rfl (fun q hq => by rw [sum_const, card_erase_of_mem hq, nsmul_eq_mul])
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- One fixed genuine support works at every cap. The exact weighted gap
sum can be used when its size is known. Linear-size truncation retains a
logarithm-square amount of the same left support. -/
theorem moving_endpoint_weighted_lower :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ a θ K : ℝ, 0 < a ∧ 0 < θ ∧ 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H : ℕ, let P := rightBlockSupport X k
        (rightEndpointsUpTo H).biUnion (trimmedTargets X H P) ⊆ RightWindowHits X ∧
        totalPairs X H P ^ 2 / (totalPairs X H P + K * penaltySum H * (X : ℝ) / Real.log (X : ℝ) ^ 4) ≤
          (((rightEndpointsUpTo H).biUnion (trimmedTargets X H P)).card : ℝ) ∧
        ((H : ℝ) ≤ θ * X → a * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((trimmedLeft X H P).card : ℝ)) := by
  obtain ⟨k, hα, a, θ, ha, hθ, hTrim⟩ := eventually_trimmed_genuine_support_log_sq
  obtain ⟨K, hK, hQuad⟩ := eventually_card_roughQuad_le_log_four hα
  refine ⟨k, hα, a, θ, K, ha, hθ, hK, ?_⟩
  filter_upwards [hTrim, hQuad] with X hS hQ H
  exact ⟨trimmed_union_subset_frozen_hits (right_chens_of_rough_subset hS.1),
    trimmed_union_lower_of_overlap (overlap_sum_le_penalty_sum hS.1 hQ), hS.2 H⟩

/-- A single constant works for all `H`, including caps chosen as a function
of `X`. The denominator uses the actual size of the true right-end supply. -/
theorem moving_endpoint_uniform_lower :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ a θ C : ℝ, 0 < a ∧ 0 < θ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H : ℕ, let P := rightBlockSupport X k
        let M := (rightEndpointsUpTo H).card
        (rightEndpointsUpTo H).biUnion (trimmedTargets X H P) ⊆ RightWindowHits X ∧
        totalPairs X H P ^ 2 /
          (totalPairs X H P + C * capLoss H * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) *
            (X : ℝ) / Real.log (X : ℝ) ^ 4) ≤
          (((rightEndpointsUpTo H).biUnion (trimmedTargets X H P)).card : ℝ) ∧
        ((H : ℝ) ≤ θ * X → a * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((trimmedLeft X H P).card : ℝ)) := by
  obtain ⟨k, hα, a, θ, ha, hθ, hTrim⟩ := eventually_trimmed_genuine_support_log_sq
  obtain ⟨K, hK, hQuad⟩ := eventually_card_roughQuad_le_log_four hα
  obtain ⟨B, hB, hCap⟩ := ChenQuadLocalLoss.quad_local_loss_loglog
  refine ⟨k, hα, a, θ, K * B, ha, hθ, mul_pos hK hB, ?_⟩
  filter_upwards [hTrim, hQuad] with X hS hQ H
  let P := rightBlockSupport X k
  let M := (rightEndpointsUpTo H).card
  have hOverlap := overlap_sum_le_penalty_sum (H := H) hS.1 hQ
  have hBnd : penaltySum H ≤ (M : ℝ) * ((M - 1 : ℕ) : ℝ) * (B * capLoss H) :=
    penalty_sum_le_cap H (fun h hh hH hSix => hCap H h hh hH hSix)
  have hUpper : offDiagonal (rightEndpointsUpTo H) (trimmedTargets X H P) ≤
      K * B * capLoss H * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
    refine hOverlap.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBnd hK.le) (Nat.cast_nonneg _))
      (by positivity)).trans_eq ?_)
    ring
  exact ⟨trimmed_union_subset_frozen_hits (right_chens_of_rough_subset hS.1),
    trimmed_union_lower_of_overlap hUpper, hS.2 H⟩

/-- The complement of the moving-family lower bound is an explicit upper
bound for the original failures. -/
theorem moving_endpoint_uniform_failures :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ H : ℕ, let P := rightBlockSupport X k
        let M := (rightEndpointsUpTo H).card
        ((failures X).card : ℝ) ≤ ((window X).card : ℝ) -
          totalPairs X H P ^ 2 /
            (totalPairs X H P + C * capLoss H * ((M : ℝ) * ((M - 1 : ℕ) : ℝ)) *
              (X : ℝ) / Real.log (X : ℝ) ^ 4) := by
  obtain ⟨k, hk, _, _, C, _, _, hC, h⟩ := moving_endpoint_uniform_lower
  refine ⟨k, hk, C, hC, ?_⟩
  filter_upwards [h] with X hX H
  obtain ⟨hSub, hLo, _⟩ := hX H
  have hHit := hLo.trans (Nat.cast_le.mpr (card_le_card hSub))
  have hSum : ((RightWindowHits X).card : ℝ) + ((failures X).card : ℝ) = ((window X).card : ℝ) := by
    exact_mod_cast ChenTrimmedShiftMoments.card_hits_add_failures X
  linarith only [hHit, hSum]

end ChenMovingEndpointBound
