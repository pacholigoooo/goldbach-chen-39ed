import ChenSeventeenProgressions
import RightWindowHits

namespace ChenFiniteShiftCounting

open Finset Filter ChenSquareSample Chen39NextPositive
open Sol39ChenObstruction (RightChens RightWindowHits)
open scoped Classical Topology

open private Chen39NextPositive.eventually_scale_ratio_ge from Chen39NextPositive
open private ChenSeventeenProgressions.scaleLog_le_five_log from ChenSeventeenProgressions

def validRightEndpoints : Set ℕ := {q | q % 6 = 5 ∧ IsChen q ∧ IsChen (q + 6)}

/-- Translate one common set of left summands and retain the original upper endpoint. -/
def shiftTargets (X : ℕ) (P : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (P.filter fun p => p + q ≤ 2 * X).image (fun p => p + q)

theorem mem_shiftTargets {X q n : ℕ} {P : Finset ℕ} :
    n ∈ shiftTargets X P q ↔ ∃ p ∈ P, p + q ≤ 2 * X ∧ p + q = n := by
  simp only [shiftTargets, mem_image, mem_filter, and_assoc]

theorem shift_targets_subset_hits {X q : ℕ} {P : Finset ℕ}
    (hP : P ⊆ RightChens X) (hq : q ∈ validRightEndpoints) :
    shiftTargets X P q ⊆ RightWindowHits X := by
  intro n hn
  obtain ⟨p, hp, hHi, hSum⟩ := mem_shiftTargets.mp hn
  obtain ⟨hpWin, hpChen, hpSix⟩ := mem_filter.mp (hP hp)
  obtain ⟨hqSix, hqChen, hqChenSix⟩ := hq
  have hpLo := (mem_Icc.mp hpWin).1
  have hnSix : n % 6 = 4 := by rw [← hSum, Nat.add_mod, hpSix, hqSix]
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnSix,
    p, mem_range.mpr (by omega), hpChen, ?_⟩
  rw [show n - p = q by omega]
  exact ⟨hqChen, hqChenSix⟩

theorem union_shift_targets_subset_hits {X : ℕ} {F P : Finset ℕ}
    (hP : P ⊆ RightChens X) (hF : (F : Set ℕ) ⊆ validRightEndpoints) :
    F.biUnion (shiftTargets X P) ⊆ RightWindowHits X := by
  intro n hn
  obtain ⟨q, hq, hnq⟩ := mem_biUnion.mp hn
  exact shift_targets_subset_hits hP (hF hq) hnq

private theorem card_le_shift_add {X q : ℕ} {P : Finset ℕ} (hP : P ⊆ RightChens X) :
    P.card ≤ (shiftTargets X P q).card + q := by
  let tail := P.filter fun p => ¬p + q ≤ 2 * X
  have hTail : tail ⊆ Ioc (2 * X - q) (2 * X) := by
    intro p hp
    obtain ⟨hpP, hOut⟩ := mem_filter.mp hp
    obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp (hP hpP)).1
    exact mem_Ioc.mpr ⟨by omega, hHi⟩
  have hTailCard : tail.card ≤ q := (card_le_card hTail).trans (by rw [Nat.card_Ioc]; omega)
  have hPart := card_filter_add_card_filter_not (s := P) (fun p => p + q ≤ 2 * X)
  rw [shiftTargets, card_image_of_injective _ (fun _ _ hp => Nat.add_right_cancel hp)]
  change (P.filter fun p => p + q ≤ 2 * X).card + tail.card = P.card at hPart
  omega

/-- Second-order inclusion-exclusion. Counting both orders of each distinct
pair only makes the lower bound weaker. -/
private theorem sum_cards_le_union_add_intersections (F : Finset ℕ) (S : ℕ → Finset ℕ) :
    (∑ q ∈ F, (S q).card) ≤ (F.biUnion S).card +
      ∑ q ∈ F, ∑ r ∈ F.erase q, (S q ∩ S r).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hInterEq : S a ∩ F.biUnion S = F.biUnion fun q => S a ∩ S q := by
      ext n
      simp only [mem_inter, mem_biUnion]
      constructor
      · rintro ⟨hn, q, hq, hnq⟩
        exact ⟨q, hq, hn, hnq⟩
      · rintro ⟨q, hq, hn, hnq⟩
        exact ⟨hn, q, hq, hnq⟩
    have hInter : (S a ∩ F.biUnion S).card ≤ ∑ r ∈ F, (S a ∩ S r).card := by
      rw [hInterEq]
      exact card_biUnion_le
    have hOld : (∑ q ∈ F, ∑ r ∈ F.erase q, (S q ∩ S r).card) ≤
        ∑ q ∈ F, ∑ r ∈ (insert a F).erase q, (S q ∩ S r).card := by
      refine sum_le_sum (fun q _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _))
      intro r hr
      obtain ⟨hNe, hrF⟩ := mem_erase.mp hr
      exact mem_erase.mpr ⟨hNe, mem_insert_of_mem hrF⟩
    have hUnion := card_union_add_card_inter (S a) (F.biUnion S)
    rw [sum_insert ha, biUnion_insert, sum_insert ha, erase_insert ha]
    omega

private theorem scale_square_le {X : ℕ} (hLog : 1 ≤ Real.log (X : ℝ)) :
    scaleLog X ^ 2 ≤ 25 * Real.log (X : ℝ) ^ 2 := by
  calc
    _ ≤ (5 * Real.log (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (scale_log_pos X).le (ChenSeventeenProgressions.scaleLog_le_five_log hLog) 2
    _ = _ := by ring

private theorem literal_lower_le_scaled {X : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hLog : 1 ≤ Real.log (X : ℝ)) :
    (A / 25) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ A * (X : ℝ) / scaleLog X ^ 2 := by
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog
  calc
    _ = A * (X : ℝ) / (25 * Real.log (X : ℝ) ^ 2) := by field_simp [hLogPos.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hA (Nat.cast_nonneg _))
      (sq_pos_of_pos (scale_log_pos X)) (scale_square_le hLog)

private theorem eventually_cube_le_relative {K ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      K * (X : ℝ) / Real.log (X : ℝ) ^ 3 ≤ ε * (X : ℝ) / scaleLog X ^ 2 := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_ge_atTop 1, hLog.eventually_ge_atTop (25 * K / ε)] with X hOne hLarge
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hOne
  have hProduct := (div_le_iff₀ hε).mp hLarge
  change 25 * K ≤ Real.log (X : ℝ) * ε at hProduct
  have hCoeff : K ≤ (ε / 25) * Real.log (X : ℝ) := by nlinarith only [hProduct]
  calc
    _ ≤ ((ε / 25) * Real.log (X : ℝ)) * (X : ℝ) / Real.log (X : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg _)) (by positivity)
    _ = (ε / 25) * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by field_simp [hLogPos.ne']
    _ ≤ _ := literal_lower_le_scaled hε.le hOne

/-- All shifts use `P X`. Only the eventual threshold depends on the finite
family and its pairwise log-cube constants. -/
theorem finite_shift_union_lower_of_pair_bounds {P : ℕ → Finset ℕ} {c : ℝ} (hc : 0 < c)
    (hP : ∀ᶠ X : ℕ in atTop, P X ⊆ RightChens X ∧
      c * (X : ℝ) / scaleLog X ^ 2 ≤ ((P X).card : ℝ))
    (F : Finset ℕ) (hF : (F : Set ℕ) ⊆ validRightEndpoints)
    (hPairs : ∀ q ∈ F, ∀ r ∈ F.erase q, ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      (((shiftTargets X (P X) q ∩ shiftTargets X (P X) r).card : ℝ)) ≤
        K * (X : ℝ) / Real.log (X : ℝ) ^ 3) :
    ∀ᶠ X : ℕ in atTop, (F.biUnion (shiftTargets X (P X))) ⊆ RightWindowHits X ∧
      (c / 100) * (F.card : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        ((F.biUnion (shiftTargets X (P X))).card : ℝ) := by
  let ε : ℝ := (c / 4) / ((F.card : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hSmall : ∀ᶠ X : ℕ in atTop, ∀ q ∈ F, ∀ r ∈ F.erase q,
      (((shiftTargets X (P X) q ∩ shiftTargets X (P X) r).card : ℝ)) ≤
        ε * (X : ℝ) / scaleLog X ^ 2 := by
    refine (eventually_all_finset F).2 (fun q hq => (eventually_all_finset (F.erase q)).2 (fun r hr => ?_))
    obtain ⟨K, hK⟩ := hPairs q hq r hr
    filter_upwards [hK, eventually_cube_le_relative (K := K) hε] with X hInter hRatio
    exact hInter.trans hRatio
  have hTrim := Chen39NextPositive.eventually_scale_ratio_ge 2 (half_pos hc)
    (∑ q ∈ F, (q : ℝ)) (sum_nonneg (fun q _ => Nat.cast_nonneg q))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hP, hSmall, hTrim, hLog.eventually_ge_atTop 1] with X hLeft hInter hTail hOne
  let S := shiftTargets X (P X)
  let T : ℝ := (X : ℝ) / scaleLog X ^ 2
  have hT : 0 ≤ T := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hEach (q : ℕ) (hq : q ∈ F) : (c / 2) * T ≤ ((S q).card : ℝ) := by
    have hEdge : ((P X).card : ℝ) ≤ ((S q).card : ℝ) + q := by
      exact_mod_cast card_le_shift_add (q := q) hLeft.1
    have hqSum : (q : ℝ) ≤ ∑ r ∈ F, (r : ℝ) := single_le_sum (fun r _ => Nat.cast_nonneg r) hq
    have hLeftCount : c * T ≤ ((P X).card : ℝ) := by simpa only [T, mul_div_assoc] using hLeft.2
    have hTailCount : (∑ r ∈ F, (r : ℝ)) ≤ (c / 2) * T := by simpa only [T, mul_div_assoc] using hTail
    linarith only [hLeftCount, hEdge, hqSum, hTailCount]
  have hOnePair (q : ℕ) (hq : q ∈ F) :
      (∑ r ∈ F.erase q, ((S q ∩ S r).card : ℝ)) ≤ (c / 4) * T := by
    have hCard : ((F.erase q).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast card_erase_le
    have hFactor : ((F.card : ℝ) + 1) * ε = c / 4 := by
      dsimp only [ε]
      field_simp
    calc
      _ ≤ ∑ r ∈ F.erase q, ε * T := sum_le_sum (fun r hr => by simpa only [T, mul_div_assoc] using hInter q hq r hr)
      _ = ((F.erase q).card : ℝ) * (ε * T) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((F.card : ℝ) + 1) * (ε * T) := mul_le_mul_of_nonneg_right (by linarith only [hCard]) (mul_nonneg hε.le hT)
      _ = _ := by rw [← mul_assoc, hFactor]
  have hSum : (F.card : ℝ) * ((c / 2) * T) ≤ ∑ q ∈ F, ((S q).card : ℝ) := by
    calc _ = ∑ _q ∈ F, (c / 2) * T := by rw [sum_const, nsmul_eq_mul]
         _ ≤ _ := sum_le_sum hEach
  have hPairSum : (∑ q ∈ F, ∑ r ∈ F.erase q, ((S q ∩ S r).card : ℝ)) ≤
      (F.card : ℝ) * ((c / 4) * T) := by
    calc _ ≤ ∑ _q ∈ F, (c / 4) * T := sum_le_sum hOnePair
         _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hBonferroni : (∑ q ∈ F, ((S q).card : ℝ)) ≤ ((F.biUnion S).card : ℝ) +
      ∑ q ∈ F, ∑ r ∈ F.erase q, ((S q ∩ S r).card : ℝ) := by
    exact_mod_cast sum_cards_le_union_add_intersections F S
  have hMain : ((c / 4) * (F.card : ℝ)) * T ≤ ((F.biUnion S).card : ℝ) := by
    linarith only [hSum, hPairSum, hBonferroni]
  refine ⟨union_shift_targets_subset_hits hLeft.1 hF, ?_⟩
  have hConvert := literal_lower_le_scaled (A := (c / 4) * (F.card : ℝ)) (by positivity) hOne
  rw [show (c / 4 * (F.card : ℝ)) / 25 = c / 100 * (F.card : ℝ) by ring] at hConvert
  exact hConvert.trans (by simpa only [T, mul_div_assoc] using hMain)

/-- A uniform constant for all fixed finite endpoint sets gives divergence if
there are infinitely many genuine endpoints in the required residue. -/
theorem tendsto_ratio_of_finite_bounds {c : ℝ} (hc : 0 < c)
    (hBounds : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ validRightEndpoints → ∀ᶠ X : ℕ in atTop,
      c * (F.card : ℝ) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((RightWindowHits X).card : ℝ))
    (hInfinite : validRightEndpoints.Infinite) :
    Tendsto (fun X : ℕ => ((RightWindowHits X).card : ℝ) / ((X : ℝ) / Real.log (X : ℝ) ^ 2)) atTop atTop := by
  refine tendsto_atTop.2 (fun B => ?_)
  obtain ⟨m, hm⟩ := exists_nat_ge (B / c)
  obtain ⟨F, hF, hCard⟩ := hInfinite.exists_subset_card_eq m
  have hBc : B ≤ c * (F.card : ℝ) := by
    rw [hCard, mul_comm]
    exact (div_le_iff₀ hc).mp hm
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBounds F hF, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with X hLower hOne hX
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hOne
  have hDen : 0 < (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
    div_pos (Nat.cast_pos.mpr (by omega)) (sq_pos_of_pos hLogPos)
  apply (le_div_iff₀ hDen).mpr
  exact (mul_le_mul_of_nonneg_right hBc hDen.le).trans (by simpa only [mul_div_assoc] using hLower)

end ChenFiniteShiftCounting
