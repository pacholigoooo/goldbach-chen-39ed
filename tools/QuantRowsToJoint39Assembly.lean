import QuantRowsToJoint39Auxiliary
import QuantRowsToJoint39Debit
import Chen39SignedFourier
import ChenSixLocalDensity
import ChenNearRightRows
import QuantRowsToJoint39ExplicitFourier

/-!
# Positive joint rough count in the physical Chen block

The two signed convolution errors use the same unmasked error sequence.
Only the second error uses the upper sieve of the right-hand selector.
The three subtracted terms are pointwise debits on the target line.
-/

namespace QuantRowsToJoint39Assembly

open Finset Filter
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open scoped BigOperators Classical

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

noncomputable def rowPair (T d a b : ℕ) (l r : ℕ → ℝ) : ℝ :=
  pairValue T (ChenPrescribedProgressions.mask d a l) (ChenPrescribedProgressions.mask d b r)

private theorem pair_swap (T : ℕ) (l r : ℕ → ℝ) :
    pairValue T l r = pairValue T r l := by
  unfold pairValue
  rw [← sum_range_reflect (fun q => r q * l (T - q)) (T + 1)]
  apply sum_congr rfl
  intro q hq
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (by have := mem_range.mp hq; omega), mul_comm]

theorem rowPair_swap (T d a b : ℕ) (l r : ℕ → ℝ) :
    rowPair T d a b l r = rowPair T d b a r l :=
  pair_swap _ _ _

/-- A common six-root model term, two signed convolutions, and the three
pointwise debit sums, all with the exact same pair of residue rows. -/
theorem row_pair_lower (T d a b : ℕ) (ν m u v f U : ℕ → ℝ)
    (hν : ∀ n, 0 ≤ ν n) (hm : ∀ n, 0 ≤ m n)
    (hf : ∀ n, 0 ≤ f n) (hU : ∀ n, f n ≤ U n)
    (hLower : ∀ n, m n + u n - v n ≤ ν n) :
    rowPair T d a b m (fun q => m q * f q) +
      rowPair T d a b u (fun q => ν q * f q) +
      rowPair T d a b m (fun q => u q * U q) -
      rowPair T d a b v (fun q => ν q * f q) -
      rowPair T d a b m (fun q => v q * f q) -
      rowPair T d a b m (fun q => |u q| * (U q - f q)) ≤
        rowPair T d a b ν (fun q => ν q * f q) := by
  simp only [rowPair, pairValue, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  dsimp only [ChenPrescribedProgressions.mask]
  by_cases hp : Nat.mod p d = a
  · by_cases hq : Nat.mod (T - p) d = b
    · simp only [ite_eq_left hp, ite_eq_left hq]
      simpa only [mul_assoc] using QuantRowsToJoint39Moment.selector_transfer
        (hν (T - p)) (hm p) (hf (T - p)) (hU (T - p)) (hLower p) (hLower (T - p))
    · simp [hq]
  · simp [hp]

noncomputable def leftError (T d a b : ℕ) (ν u f : ℕ → ℝ) : ℝ :=
  rowPair T d a b u (fun q => ν q * f q)

noncomputable def rightError (T d a b : ℕ) (m u U : ℕ → ℝ) : ℝ :=
  rowPair T d a b m (fun q => u q * U q)

noncomputable def rowErrors (N d a b : ℕ) (ν m u f U : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  ((range (4 * N + 1)).filter (fun T => t ≤ |leftError T d a b ν u f|)) ∪
    ((range (4 * N + 1)).filter (fun T => t ≤ |rightError T d a b m u U|))

noncomputable def exceptions (N d : ℕ) (ν m u f U : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  ((range d) ×ˢ (range d)).biUnion fun r => rowErrors N d r.1 r.2 ν m u f U t

/-- Uniform in all rows, selectors, and coefficient arrays. The right Fourier
bound applies to the actual pointwise product of the common residual with
the target-independent upper mask. -/
theorem row_errors_card {N d a b : ℕ} {ν m u f U : ℕ → ℝ} {L G F J t : ℝ}
    (hd : 0 < d) (ha : a < d) (hb : b < d) (ht : 0 < t)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hF : 0 ≤ F) (hJ : 0 ≤ J)
    (hνOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hmOut : ∀ q, q ∉ Ioc N (2 * N) → m q = 0)
    (huOut : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hν : ∀ q ∈ Ioc N (2 * N), |ν q| ≤ L)
    (hm : ∀ q ∈ Ioc N (2 * N), |m q| ≤ G)
    (hf : ∀ q ∈ Ioc N (2 * N), |f q| ≤ 1)
    (hFour : FourierBound (Ioc N (2 * N)) u F)
    (hUpperFour : FourierBound (Ioc N (2 * N)) (fun q => u q * U q) J) :
    ((rowErrors N d a b ν m u f U t).card : ℝ) ≤
      (F ^ 2 * ((N : ℝ) * L ^ 2) + J ^ 2 * ((N : ℝ) * G ^ 2)) / t ^ 2 := by
  have hLeft := Chen39SignedFourier.weighted_error_l2 (b := b)
    hd ha hF hL (show 0 ≤ (1 : ℝ) from zero_le_one) huOut hνOut hFour hν hf
  have hRight := Chen39SignedFourier.weighted_error_l2 (b := a)
    hd hb hJ hG (show 0 ≤ (1 : ℝ) from zero_le_one)
    (fun q hq => by rw [huOut q hq, zero_mul]) hmOut hUpperFour hm
    (fun _ _ => show |(1 : ℝ)| ≤ 1 by simp)
  simp only [Chen39SignedFourier.weightedRowError, mul_one] at hLeft hRight
  have hLeft' : (∑ T ∈ range (4 * N + 1), leftError T d a b ν u f ^ 2) ≤
      F ^ 2 * ((N : ℝ) * L ^ 2) := hLeft
  have hRight' : (∑ T ∈ range (4 * N + 1), rightError T d a b m u U ^ 2) ≤
      J ^ 2 * ((N : ℝ) * G ^ 2) := by
    unfold rightError rowPair
    simp_rw [pair_swap _ (ChenPrescribedProgressions.mask d a m)]
    exact hRight
  have hLe := Chen39SignedFourier.card_abs_le_of_l2 ht hLeft'
  have hRi := Chen39SignedFourier.card_abs_le_of_l2 ht hRight'
  unfold rowErrors
  calc
    (_ : ℝ) ≤ (((range (4 * N + 1)).filter (fun T => t ≤ |leftError T d a b ν u f|)).card : ℝ)
          + (((range (4 * N + 1)).filter (fun T => t ≤ |rightError T d a b m u U|)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by rw [add_div]; exact add_le_add hLe hRi

theorem exceptions_card {N d : ℕ} {ν m u f U : ℕ → ℝ} {L G F J t : ℝ}
    (hd : 0 < d) (ht : 0 < t)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hF : 0 ≤ F) (hJ : 0 ≤ J)
    (hνOut : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hmOut : ∀ q, q ∉ Ioc N (2 * N) → m q = 0)
    (huOut : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hν : ∀ q ∈ Ioc N (2 * N), |ν q| ≤ L)
    (hm : ∀ q ∈ Ioc N (2 * N), |m q| ≤ G)
    (hf : ∀ q ∈ Ioc N (2 * N), |f q| ≤ 1)
    (hFour : FourierBound (Ioc N (2 * N)) u F)
    (hUpperFour : FourierBound (Ioc N (2 * N)) (fun q => u q * U q) J) :
    ((exceptions N d ν m u f U t).card : ℝ) ≤
      (d : ℝ) ^ 2 * ((F ^ 2 * ((N : ℝ) * L ^ 2) + J ^ 2 * ((N : ℝ) * G ^ 2)) / t ^ 2) := by
  classical
  let R := (range d) ×ˢ (range d)
  let E := fun p : ℕ × ℕ => rowErrors N d p.1 p.2 ν m u f U t
  let B := (F ^ 2 * ((N : ℝ) * L ^ 2) + J ^ 2 * ((N : ℝ) * G ^ 2)) / t ^ 2
  calc
    (_ : ℝ) ≤ ∑ p ∈ R, ((E p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      exact row_errors_card hd (mem_range.mp ha) (mem_range.mp hb) ht hL hG hF hJ
        hνOut hmOut huOut hν hm hf hFour hUpperFour
    _ = (d : ℝ) ^ 2 * B := by simp [R, pow_two]

/-- The conclusion counts actual right endpoints. Both coefficients and
the selector are evaluated on the very same reflected pair. -/
noncomputable def selectedRight (T d a b : ℕ) (ν f : ℕ → ℝ) : Finset ℕ :=
  (range (T + 1)).filter fun q =>
    ChenPrescribedProgressions.mask d b (fun x => ν x * f x) q *
      ChenPrescribedProgressions.mask d a ν (T - q) ≠ 0

theorem mem_selectedRight {T d a b q : ℕ} {ν f : ℕ → ℝ} :
    q ∈ selectedRight T d a b ν f ↔
      q ≤ T ∧ q % d = b ∧ (T - q) % d = a ∧ ν q ≠ 0 ∧ ν (T - q) ≠ 0 ∧ f q ≠ 0 := by
  classical
  change _ ↔ q ≤ T ∧ Nat.mod q d = b ∧ Nat.mod (T - q) d = a ∧
    ν q ≠ 0 ∧ ν (T - q) ≠ 0 ∧ f q ≠ 0
  by_cases hq : Nat.mod q d = b <;> by_cases hp : Nat.mod (T - q) d = a
  all_goals simp [selectedRight, ChenPrescribedProgressions.mask, hq, hp]
  tauto

theorem weighted_le_card {T d a b : ℕ} {ν f : ℕ → ℝ} {L : ℝ}
    (hν : ∀ q, 0 ≤ ν q ∧ ν q ≤ L) (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) :
    rowPair T d a b ν (fun q => ν q * f q) ≤ ((selectedRight T d a b ν f).card : ℝ) * L ^ 2 := by
  rw [rowPair_swap]
  let g (q : ℕ) := ChenPrescribedProgressions.mask d b (fun x => ν x * f x) q *
    ChenPrescribedProgressions.mask d a ν (T - q)
  have hSum : (∑ q ∈ selectedRight T d a b ν f, g q) = ∑ q ∈ range (T + 1), g q := by
    apply sum_subset (filter_subset ..)
    intro q hq hno
    by_contra! hz
    exact hno (mem_filter.mpr ⟨hq, hz⟩)
  change (∑ q ∈ range (T + 1), g q) ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ _q ∈ selectedRight T d a b ν f, L ^ 2 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_, hb, ha, _, _, _⟩ := mem_selectedRight.mp hq
      change Nat.mod q d = b at hb
      change Nat.mod (T - q) d = a at ha
      dsimp only [g, ChenPrescribedProgressions.mask]
      rw [ite_eq_left hb, ite_eq_left ha, pow_two]
      have hL := (hν q).1.trans (hν q).2
      have hfν := mul_le_mul (hν q).2 (hf q).2 (hf q).1 hL
      exact mul_le_mul (by simpa only [mul_one] using hfν) (hν (T - q)).2 (hν _).1 hL
    _ = _ := by simp

/-- A finite same-target lower bound after both signed exceptions have been
removed. The final quantity is a number of actual right endpoints. -/
theorem count_of_margin {N T d a b : ℕ} {ν m u v f U : ℕ → ℝ} {L t : ℝ}
    (ha : a < d) (hb : b < d) (hT : T ≤ 4 * N)
    (hGood : T ∉ exceptions N d ν m u f U t)
    (hν : ∀ q, 0 ≤ ν q ∧ ν q ≤ L) (hm : ∀ q, 0 ≤ m q)
    (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (hU : ∀ q, f q ≤ U q)
    (hLower : ∀ q, m q + u q - v q ≤ ν q)
    (hMargin :
      3 * t ≤ rowPair T d a b m (fun q => m q * f q) -
        rowPair T d a b v (fun q => ν q * f q) -
        rowPair T d a b m (fun q => v q * f q) -
        rowPair T d a b m (fun q => |u q| * (U q - f q))) :
    t ≤ ((selectedRight T d a b ν f).card : ℝ) * L ^ 2 := by
  have hRow : T ∉ rowErrors N d a b ν m u f U t := by
    intro h
    exact hGood (mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩, h⟩)
  have h₁ : -t ≤ leftError T d a b ν u f := by
    have hAbs : |leftError T d a b ν u f| < t := by
      by_contra! hh
      exact hRow (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hh⟩))
    linarith only [neg_abs_le (leftError T d a b ν u f), hAbs]
  have h₂ : -t ≤ rightError T d a b m u U := by
    have hAbs : |rightError T d a b m u U| < t := by
      by_contra! hh
      exact hRow (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hh⟩))
    linarith only [neg_abs_le (rightError T d a b m u U), hAbs]
  dsimp only [leftError] at h₁
  dsimp only [rightError] at h₂
  have hLow := row_pair_lower T d a b ν m u v f U
    (fun q => (hν q).1) hm (fun q => (hf q).1) hU hLower
  exact (by linarith only [h₁, h₂, hLow, hMargin] :
    t ≤ rowPair T d a b ν (fun q => ν q * f q)).trans (weighted_le_card hν hf)

#print axioms row_pair_lower
#print axioms exceptions_card
#print axioms count_of_margin

section SixRootMain

open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open ChenAllResidueRows
open scoped Topology

open private ChenNearRightRows.smallRight ChenNearRightRows.smallLeft
  ChenNearRightRows.small_table ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows
open private ChenSixRoughWindow.rawRoots_card ChenSixRoughWindow.wheelRoots_local
  ChenSixRoughWindow.wheel_avoids_raw from ChenSixRoughWindow
open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff
  QuantRowsToJoint39FourMoment.prime_dvd_1050_iff from QuantRowsToJoint39FourMoment
open private ChenSquareSample.RoughModel.primes_eq from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

/-- The mod-150 table leaves the four unstripped anchors clean at five.
At seven there is a free residue because there are only six forms. -/
theorem select_rows {T : ℕ} (hT : T % 6 = 4) :
    ∃ a < 1050, ∃ b < 1050, ∀ q ≤ T, q % 1050 = b →
      (T - q) % 1050 = a ∧ rightWheel q ∧
        Clean 7 q ∧ Clean 7 (q + 2) ∧ Clean 7 (T - q) ∧ Clean 7 (T - q + 2) := by
  classical
  let i : Fin 150 := ⟨T % 150, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 6 = 4 := by dsimp [i]; omega
  let l := ChenNearRightRows.smallLeft i.val
  let r := ChenNearRightRows.smallRight i.val
  obtain ⟨hSum, hProduct, _, _, _⟩ := ChenNearRightRows.small_table i hi
  change T % 150 = (l + r) % 150 at hSum
  change (l * (l + 2) * r * (r + 2)).Coprime 150 at hProduct
  have hr : r = 11 ∨ r = 47 := by unfold r ChenNearRightRows.smallRight; split_ifs <;> simp
  have hCard : (ChenSixRoughWindow.rawRoots T 7).card < (univ : Finset (ZMod 7)).card := by
    rw [card_univ, ZMod.card]
    exact (ChenSixRoughWindow.rawRoots_card T 7).trans_lt (by decide)
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  let V := Nat.chineseRemainder (by decide : Nat.Coprime 150 7) r c.val
  have hV : V.val < 1050 :=
    Nat.chineseRemainder_lt_mul (by decide : Nat.Coprime 150 7) r c.val (by decide) (by decide)
  let b := V.val
  let a := (T + 1050 - b) % 1050
  refine ⟨a, Nat.mod_lt _ (by decide), b, hV, ?_⟩
  intro q hqT hq
  have hqModeq : q ≡ b [MOD 1050] := hq.trans (Nat.mod_eq_of_lt hV).symm
  have h₁₅₀ : q ≡ r [MOD 150] := (hqModeq.of_dvd (by decide : 150 ∣ 1050)).trans V.property.1
  have h₇ : q ≡ c.val [MOD 7] := (hqModeq.of_dvd (by decide : 7 ∣ 1050)).trans V.property.2
  have hZ : (q : ZMod 7) = c := by
    have hCast := (ZMod.natCast_eq_natCast_iff q c.val 7).mpr h₇
    exact hCast.trans (ZMod.natCast_zmod_val c)
  have hC := (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff hqT).mp
    (show (q : ZMod 7) ∉ ChenSixRoughWindow.rawRoots T 7 by rwa [hZ])
  have hLeft : T - q ≡ l [MOD 150] := by
    apply h₁₅₀.add_right_cancel
    rwa [Nat.sub_add_cancel hqT]
  have hP : ((T - q) * (T - q + 2) * q * (q + 2)).Coprime 150 :=
    ChenAllResidueRows.coprime_of_congruent (ChenNearRightRows.four_congruent hLeft h₁₅₀) hProduct
  have hR : q % 150 = 11 ∨ q % 150 = 47 := by
    rcases hr with h | h
    · left
      rw [h] at h₁₅₀
      exact h₁₅₀
    · right
      rw [h] at h₁₅₀
      exact h₁₅₀
  have hLocal (p : ℕ) (hp : p ∈ (7 : ℕ).primesLE) :
      ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2 := by
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases h : p = 7
    · subst p
      exact ⟨hC.1, hC.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2⟩
    have hp2 := hpr.two_le
    have hDiv : p ∣ 150 := by
      interval_cases p <;> first | decide | norm_num at *
    have hNo : ¬ p ∣ (T - q) * (T - q + 2) * q * (q + 2) :=
      fun hD => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpr, hD, hDiv⟩) hP
    simp only [hpr.dvd_mul, not_or] at hNo
    exact ⟨hNo.1.2, hNo.2, hNo.1.1.1, hNo.1.1.2⟩
  have hA : (T - q) % 1050 = a := by dsimp [a]; omega
  exact ⟨hA, ⟨hR, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1⟩,
    fun p hp => (hLocal p hp).1, fun p hp => (hLocal p hp).2.1,
    fun p hp => (hLocal p hp).2.2.1, fun p hp => (hLocal p hp).2.2.2⟩

noncomputable def sixRounding (w : ℕ) : ℝ :=
  (1 + 2 * (FareyBrun.blockCount w : ℝ)) * ((w ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2

private theorem model_clean {N w q : ℕ} {m₀ : ℝ} (hq : q ∈ Ioc N (2 * N))
    (h : Clean w q ∧ Clean w (q + 2)) :
    m₀ * roughWeight (2 * N) w q = m₀ := by
  rw [rough_on_block, onBlock, ite_eq_left hq, ChenSquareSample.ChenMinor.ind, ite_eq_left h, mul_one]

theorem selector_unit_interval (Y q : ℕ) : 0 ≤ exactSelector Y q ∧ exactSelector Y q ≤ 1 := by
  unfold exactSelector
  split_ifs <;> norm_num

/-- Lower bound for the common model term in the selected physical row.
The lower bound counts six simultaneous clean forms at the anchor cutoff. -/
theorem row_model_six {N T w Y a b : ℕ} {m₀ : ℝ}
    (hN : 20000 ≤ N) (hTlo : 5 * N ≤ 2 * T) (hThi : 2 * T ≤ 7 * N)
    (hw : 2 ≤ w) (hY : Y ≤ w) (hm₀ : 0 ≤ m₀) (hb : b < 1050)
    (hRow : ∀ q ≤ T, q % 1050 = b → (T - q) % 1050 = a ∧ rightWheel q ∧
      Clean 7 q ∧ Clean 7 (q + 2) ∧ Clean 7 (T - q) ∧ Clean 7 (T - q + 2)) :
    let m := fun q => m₀ * roughWeight (2 * N) w q
    m₀ ^ 2 * ((N : ℝ) / 8400 * density (rightRoots T) w - sixRounding w) ≤
      rowPair T 1050 a b m (fun q => m q * exactSelector Y q) := by
  dsimp only
  let m := fun q => m₀ * roughWeight (2 * N) w q
  let L := max (N + 1) (T - 2 * N)
  let H := min (2 * N) (T - (N + 1))
  let lo := L / 1050 + 1
  let hi := H / 1050 - 1
  let A := sifted (ChenSixRoughWindow.wheelRoots T b) w lo hi
  let addr (i : ℕ) := 1050 * i + b
  have hInt : lo ≤ hi ∧ N ≤ 4200 * (hi - lo + 1) := by
    dsimp only [lo, hi, L, H]
    omega
  have hV : 0 ≤ density (rightRoots T) w :=
    QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hGeom (i : ℕ) (hiA : i ∈ A) :
      addr i ≤ T ∧ addr i ∈ Ioc N (2 * N) ∧ T - addr i ∈ Ioc N (2 * N) := by
    have hh := mem_Icc.mp (mem_filter.mp hiA).1
    dsimp only [addr, lo, hi, L, H] at hh ⊢
    simp only [mem_Ioc]
    omega
  have hLocal (i : ℕ) (hiA : i ∈ A) (p : ℕ) (hp : p ∈ w.primesLE) (h7 : 7 < p) :
      ¬ p ∣ addr i ∧ ¬ p ∣ addr i + 2 ∧ ¬ p ∣ addr i + 6 ∧ ¬ p ∣ addr i + 8 ∧
        ¬ p ∣ T - addr i ∧ ¬ p ∣ T - addr i + 2 := by
    have hp' : p ∈ FareyBrun.primes w := by rwa [ChenSquareSample.RoughModel.primes_eq]
    have hPrime := Nat.prime_of_mem_primesLE hp
    have hNo : ¬ p ∣ 1050 :=
      fun hd => (not_le_of_gt h7) ((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hPrime).mp hd)
    exact (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff (hGeom i hiA).1).mp
      (ChenSixRoughWindow.wheel_avoids_raw hPrime hNo ((mem_filter.mp hiA).2 p hp'))
  let g (q : ℕ) := ChenPrescribedProgressions.mask 1050 b (fun x => m x * exactSelector Y x) q *
    ChenPrescribedProgressions.mask 1050 a m (T - q)
  have hg (q : ℕ) : 0 ≤ g q := by
    dsimp only [g, ChenPrescribedProgressions.mask]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg hm₀ (rough_weight_bounds ..).1) (selector_unit_interval Y q).1)
        (mul_nonneg hm₀ (rough_weight_bounds ..).1)
    · simp
    · simp
    · simp
  have hS (i : ℕ) (hiA : i ∈ A) : g (addr i) = m₀ ^ 2 := by
    let q := addr i
    obtain ⟨hqT, hqI, hpI⟩ := hGeom i hiA
    have hMod : Nat.mod q 1050 = b := by
      change (1050 * i + b) % 1050 = b
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    obtain ⟨hLeft, _, hq₀, hq₂, hp₀, hp₂⟩ := hRow q hqT hMod
    change Nat.mod (T - q) 1050 = a at hLeft
    have filter_small {p : ℕ} (hp : p ∈ w.primesLE) (h7 : p ≤ 7) : p ∈ (7 : ℕ).primesLE :=
      Nat.mem_primesLE.mpr ⟨h7, Nat.prime_of_mem_primesLE hp⟩
    have hQ : Clean w q ∧ Clean w (q + 2) := by
      constructor <;> intro p hp <;> by_cases h7 : 7 < p
      · exact (hLocal i hiA p hp h7).1
      · exact hq₀ p (filter_small hp (by omega))
      · exact (hLocal i hiA p hp h7).2.1
      · exact hq₂ p (filter_small hp (by omega))
    have hP : Clean w (T - q) ∧ Clean w (T - q + 2) := by
      constructor <;> intro p hp <;> by_cases h7 : 7 < p
      · exact (hLocal i hiA p hp h7).2.2.2.2.1
      · exact hp₀ p (filter_small hp (by omega))
      · exact (hLocal i hiA p hp h7).2.2.2.2.2
      · exact hp₂ p (filter_small hp (by omega))
    have hClean : RightClean Y q := by
      intro p hp h7
      have hpw := Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hY, Nat.prime_of_mem_primesLE hp⟩
      obtain ⟨h₀, h₂, h₆, h₈, _, _⟩ := hLocal i hiA p hpw h7
      exact ⟨h₀, h₂, h₆, h₈⟩
    change g q = _
    dsimp only [g, ChenPrescribedProgressions.mask, m]
    rw [ite_eq_left hMod, ite_eq_left hLeft, model_clean hqI hQ, model_clean hpI hP,
      exactSelector, ite_eq_left hClean, mul_one, pow_two]
  have hImage : A.image addr ⊆ range (T + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := (hGeom j hj).1; omega)
  have hInj : Function.Injective addr := by intro i j hij; dsimp [addr] at hij; omega
  have hCount := ChenSixRoughWindow.interval_lower_six (ChenSixRoughWindow.wheelRoots T b)
    hw hInt.1 (ChenSixRoughWindow.wheelRoots_local T b)
  rw [ChenSquareSample.RoughModel.primes_eq] at hCount
  change ((hi - lo + 1 : ℕ) : ℝ) * density (ChenSixRoughWindow.wheelRoots T b) w / 2 -
    sixRounding w ≤ (A.card : ℝ) at hCount
  rw [wheel_density_eq_right_density] at hCount
  have hLen : (N : ℝ) ≤ 4200 * ((hi - lo + 1 : ℕ) : ℝ) := by exact_mod_cast hInt.2
  have hCount' : (N : ℝ) / 8400 * density (rightRoots T) w - sixRounding w ≤ (A.card : ℝ) := by
    nlinarith only [hCount, mul_le_mul_of_nonneg_right hLen hV]
  change _ ≤ rowPair T 1050 a b m (fun q => m q * exactSelector Y q)
  rw [rowPair_swap]
  change _ ≤ ∑ q ∈ range (T + 1), g q
  calc
    _ ≤ m₀ ^ 2 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hCount' (sq_nonneg _)
    _ = ∑ q ∈ A.image addr, g q := by
      rw [sum_image (fun _ _ _ _ h => hInj h), sum_congr rfl hS]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hImage (fun q _ _ => hg q)

#print axioms select_rows
#print axioms row_model_six

end SixRootMain

section PowerSaving

open scoped Topology

private theorem mask_part_nonzero {Y q : ℕ}
    (h : QuantRowsToJoint39Auxiliary.exactSelector Y q ≠ 0) :
    QuantRowsToJoint39Auxiliary.RightClean Y q := by
  by_contra hh
  exact h (ite_eq_right hh)

/-- The block exception bound for physical caps and Fourier savings,
with a target threshold of order N divided by four logarithms. -/
theorem eventually_power_exceptions {κ c G : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hG : 0 ≤ G) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (ν m u f U : ℕ → ℝ),
      let L := Real.log ((3 * N : ℕ) : ℝ)
      let t := c * (N : ℝ) / L ^ 4
      0 < d →
      (∀ q, q ∉ Ioc N (2 * N) → ν q = 0) →
      (∀ q, q ∉ Ioc N (2 * N) → m q = 0) →
      (∀ q, q ∉ Ioc N (2 * N) → u q = 0) →
      (∀ q ∈ Ioc N (2 * N), |ν q| ≤ L) →
      (∀ q ∈ Ioc N (2 * N), |m q| ≤ G * L) →
      (∀ q ∈ Ioc N (2 * N), |f q| ≤ 1) →
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      FourierBound (Ioc N (2 * N)) (fun q => u q * U q) ((N : ℝ) ^ (1 - κ / 2)) →
      ((exceptions N d ν m u f U t).card : ℝ) ≤ (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - κ / 2) := by
  let C := 1 + G ^ 2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLog := ChenPrescribedProgressions.log_power_le 10 (half_pos hκ)
    (show 0 < c ^ 2 / (C * 2 ^ 10) by positivity)
  filter_upwards [hLog, eventually_ge_atTop (3 : ℕ)] with N hLog hN
  intro d ν m u f U L t hd hνOut hmOut huOut hν hm hf hFour hUpper
  have hN₁ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have ht : 0 < t := by dsimp only [t]; positivity
  have hL2 : L ≤ 2 * Real.log (N : ℝ) := by
    have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have h3Log := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3N
    change Real.log ((3 * N : ℕ) : ℝ) ≤ _
    push_cast
    rw [Real.log_mul (by norm_num) hNpos.ne']
    linarith only [h3Log]
  have hPow : L ^ 10 ≤ 2 ^ 10 * Real.log (N : ℝ) ^ 10 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL.le hL2 10
  have hPow' : C * L ^ 10 ≤ c ^ 2 * (N : ℝ) ^ (κ / 2) := calc
    _ ≤ (C * 2 ^ 10) * Real.log (N : ℝ) ^ 10 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hPow hC.le
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hLog (show 0 ≤ C * 2 ^ 10 by positivity)).trans_eq
      field_simp [hC.ne']
  let F := (N : ℝ) ^ (1 - κ)
  let J := (N : ℝ) ^ (1 - κ / 2)
  have hFJ : F ≤ J := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hκ])
  have hF : 0 ≤ F := Real.rpow_nonneg hNpos.le _
  have hJ : 0 ≤ J := Real.rpow_nonneg hNpos.le _
  have hCard := exceptions_card hd ht hL.le (mul_nonneg hG hL.le) hF hJ
    hνOut hmOut huOut hν hm hf hFour hUpper
  apply hCard.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (d : ℝ))
  have hJ' : J ^ 2 * (N : ℝ) = (N : ℝ) ^ (3 - κ) := by
    dsimp only [J]
    rw [show (3 - κ : ℝ) = (1 - κ / 2) * (2 : ℕ) + 1 by push_cast; ring,
      Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le, Real.rpow_one]
  have hE : F ^ 2 * ((N : ℝ) * L ^ 2) + J ^ 2 * ((N : ℝ) * (G * L) ^ 2) ≤
      C * L ^ 2 * (N : ℝ) ^ (3 - κ) := calc
    _ ≤ J ^ 2 * ((N : ℝ) * L ^ 2) + J ^ 2 * ((N : ℝ) * (G * L) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF hFJ 2) (by positivity)) le_rfl
    _ = _ := by rw [← hJ']; dsimp only [C]; ring
  apply (div_le_div_of_nonneg_right hE (sq_nonneg t)).trans
  calc
    _ = (C * L ^ 10 / c ^ 2) * (N : ℝ) ^ (1 - κ) := by
      dsimp only [t]
      rw [show (3 - κ : ℝ) = (1 - κ) + (2 : ℕ) by push_cast; ring,
        Real.rpow_add hNpos, Real.rpow_natCast]
      field_simp [hL.ne', hc.ne', hNpos.ne']
    _ ≤ (N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (1 - κ) := by
      gcongr
      exact (div_le_iff₀ (by positivity : 0 < c ^ 2)).mpr (hPow'.trans_eq (by ring))
    _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring

#print axioms eventually_power_exceptions

end PowerSaving

section Debit

open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier
open scoped Topology

noncomputable def rowLine (N T d a b : ℕ) : Finset ℕ :=
  (range (T + 1)).filter fun q =>
    q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ q % d = b ∧ (T - q) % d = a

theorem mem_rowLine {N T d a b q : ℕ} :
    q ∈ rowLine N T d a b ↔
      q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ q % d = b ∧ (T - q) % d = a := by
  simp [rowLine]

theorem rowPair_eq_sum_line {N T d a b : ℕ} {l r : ℕ → ℝ}
    (hl : ∀ p, p ∉ Ioc N (2 * N) → l p = 0)
    (hr : ∀ q, q ∉ Ioc N (2 * N) → r q = 0) :
    rowPair T d a b l r = ∑ q ∈ rowLine N T d a b, l (T - q) * r q := by
  rw [rowPair_swap]
  let g q := ChenPrescribedProgressions.mask d b r q *
    ChenPrescribedProgressions.mask d a l (T - q)
  change (∑ q ∈ range (T + 1), g q) = _
  rw [← sum_subset (s₁ := rowLine N T d a b) (filter_subset ..)]
  · apply sum_congr rfl
    intro q hq
    obtain ⟨_, _, _, hRb, hLa⟩ := mem_rowLine.mp hq
    change Nat.mod q d = b at hRb
    change Nat.mod (T - q) d = a at hLa
    simp only [g, ChenPrescribedProgressions.mask, ite_eq_left hRb, ite_eq_left hLa, mul_comm]
  · intro q hq hno
    have hqT : q ≤ T := by have := mem_range.mp hq; omega
    dsimp only [g, ChenPrescribedProgressions.mask]
    by_cases hRb : Nat.mod q d = b <;> by_cases hLa : Nat.mod (T - q) d = a
    · simp only [ite_eq_left hRb, ite_eq_left hLa]
      by_cases hqI : q ∈ Ioc N (2 * N)
      · have hpNo : T - q ∉ Ioc N (2 * N) :=
          fun hpI => hno (mem_rowLine.mpr ⟨hqT, hqI, hpI, hRb, hLa⟩)
        rw [hl _ hpNo, mul_zero]
      · rw [hr _ hqI, zero_mul]
    · simp [hLa]
    · simp [hRb]
    · simp [hRb]

end Debit

section MainScale

open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment
open scoped Topology

open private QuantRowsToJoint39Moment.eventually_density_floor from QuantRowsToJoint39Moment
open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-- The simultaneous clean density is at least a fixed reciprocal sixth
power of the physical block logarithm, uniformly in the target. -/
theorem eventually_density_log :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∀ (T w : ℕ), w ≤ 3 * N →
      A / Real.log ((3 * N : ℕ) : ℝ) ^ 6 ≤ density (rightRoots T) w := by
  obtain ⟨C, hC, hD⟩ := ChenSixLocalDensity.six_root_density
  refine ⟨C / 3 ^ 6, by positivity, ?_⟩
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ChenSquareSample.ChenMinor.tendsto_triple_nat)).eventually_ge_atTop 1
  filter_upwards [hLog, eventually_ge_atTop (2 : ℕ)] with N hLog hN T w hw
  let B := 3 * N
  let L := Real.log (B : ℝ)
  have hL : 1 ≤ L := hLog
  have hB : (2 : ℝ) ≤ B := Nat.cast_le.mpr (by dsimp only [B]; omega)
  have hBpos : (0 : ℝ) < B := by linarith only [hB]
  have hD' := hD (rightRoots T) w
    (fun p _ hp => by simp [rightRoots, show ¬ 7 < p by omega])
    (fun p hp => (rightRoots_local T p hp).1)
  have hLogw : 0 ≤ Real.log ((w : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg w))
  have hLw : 1 + Real.log ((w : ℝ) + 1) ≤ 3 * L := by
    have hArg : (w : ℝ) + 1 ≤ 2 * (B : ℝ) := by
      have h : (w : ℝ) ≤ B := Nat.cast_le.mpr hw
      linarith only [h, hB]
    have hMono := Real.log_le_log (by positivity : 0 < (w : ℝ) + 1) hArg
    rw [Real.log_mul (by norm_num) hBpos.ne'] at hMono
    have hLog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hB
    dsimp only [L] at hL ⊢
    linarith only [hL, hMono, hLog2]
  apply le_trans _ hD'
  calc
    _ = C / (3 * L) ^ 6 := by rw [mul_pow, div_div]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left hC.le (pow_pos (by linarith only [hLogw]) 6)
      exact pow_le_pow_left₀ (by linarith only [hLogw]) hLw 6

/-- The actual block rank's cutoff absorbs the interval rounding cost into
half of the six-root common main term. -/
theorem eventually_six_rounding :
    ∀ᶠ N : ℕ in atTop, ∀ (T w : ℕ),
      2 ≤ w → w ≤ FareyBrun.cut (3 * N) 131072 →
        sixRounding w ≤ (N : ℝ) / 16800 * density (rightRoots T) w := by
  obtain ⟨C, hC, hWidth⟩ := ChenSquareSample.ChenMinor.width_log
  have hLog := ChenPrescribedProgressions.log_power_le 1 (by norm_num : (0 : ℝ) < 1 / 8)
     (show 0 < 1 / (2 * C) by positivity)
  have hL₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 50400
  have hBproof := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    ((QuantRowsToJoint39Moment.eventually_density_floor.and hLog).and (hL₁.and hGrow))
  filter_upwards [hBproof, eventually_ge_atTop (2 : ℕ)] with N hBproof hN T w hw hwcut
  obtain ⟨⟨hDensity, hLog⟩, hL₁, hGrow⟩ := hBproof
  let B := 3 * N
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hB₁ : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hBpos : 0 < (B : ℝ) := zero_lt_one.trans_le hB₁
  have hwB := hwcut.trans ((FareyBrun.cut_le_sqrt B 131072 hB (by decide)).trans (Nat.sqrt_le_self B))
  have hwR : (w : ℝ) ≤ (B : ℝ) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hwcut).trans (Nat.floor_le (Real.rpow_nonneg hBpos.le _))
  have hWpow : ((w ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ (1 / 8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hwR _).trans
    rw [← Real.rpow_mul_natCast hBpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hB₁ (by norm_num)
  have hL₁' : 1 ≤ Real.log (B : ℝ) := hL₁
  have hwidth : ChenSquareSample.BrunCut.width w ≤ (B : ℝ) ^ (1 / 8 : ℝ) := calc
    _ ≤ C * (1 + Real.log (B : ℝ)) := hWidth B w (by omega) hwB
    _ ≤ (2 * C) * (Real.log (B : ℝ)) := by
      have h : 1 + Real.log (B : ℝ) ≤ 2 * Real.log (B : ℝ) := by linarith only [hL₁']
      exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring)
    _ ≤ _ := by
      change Real.log (B : ℝ) ^ 1 ≤ 1 / (2 * C) * (B : ℝ) ^ (1 / 8 : ℝ) at hLog
      rw [pow_one] at hLog
      apply (mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2 * C by positivity)).trans_eq
      field_simp [hC.ne']
  have hV := hDensity (rightRoots T) w hwB (rightRoots_local T)
  change (50400 : ℝ) ≤ (B : ℝ) ^ (5 / 8 : ℝ) at hGrow
  have hSize := mul_le_mul_of_nonneg_right hGrow
    (Real.rpow_nonneg hBpos.le (1 / 4 : ℝ))
  have hRewrite : (B : ℝ) ^ (5 / 8 : ℝ) * (B : ℝ) ^ (1 / 4 : ℝ) =
      (B : ℝ) * (B : ℝ) ^ (-(1 / 8 : ℝ)) := by
    calc
      _ = (B : ℝ) ^ (5 / 8 + 1 / 4 : ℝ) := (Real.rpow_add hBpos _ _).symm
      _ = (B : ℝ) ^ (1 : ℝ) * (B : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hBpos]
        norm_num
      _ = _ := by rw [Real.rpow_one]
  rw [hRewrite] at hSize
  calc
    sixRounding w ≤ (B : ℝ) ^ (1 / 8 : ℝ) * (B : ℝ) ^ (1 / 8 : ℝ) := by
      exact mul_le_mul hwidth hWpow (by positivity) (by positivity)
    _ = (B : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hBpos]; norm_num
    _ ≤ (B : ℝ) / 50400 * (B : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50400)).mpr
      simpa only [mul_comm] using hSize
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (B : ℝ) / 50400)).trans_eq
      dsimp only [B]
      push_cast
      ring

#print axioms eventually_density_log
#print axioms eventually_six_rounding

end MainScale


section PhysicalCount

open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier
open scoped Topology

open private QuantRowsToJoint39FourMoment.clean_right_at_small_prime from QuantRowsToJoint39FourMoment

/-- A counted witness has two actual Chen summands in the same physical
box. The two additional right forms are clean to the indicated cutoff,
with one forced factor of five removed from the last form. -/
noncomputable def jointRight (N T w Y : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter fun q =>
    T - q ∈ Ioc N (2 * N) ∧ IsChen q ∧ IsChen (T - q) ∧
    Clean w q ∧ Clean w (q + 2) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) ∧
    q % 6 = 5 ∧ (q + 8) % 25 ≠ 0 ∧
    Clean Y (q + 6) ∧ Clean Y (ChenAllResidueRows.stripFive (q + 8)) ∧ rightWheel q

private theorem selected_subset_joint {N Q T a b Y : ℕ}
    (hWheel : ∀ q ≤ T, q % 1050 = b → rightWheel q) :
    selectedRight T 1050 a b (canonicalGenuine N Q) (exactSelector Y) ⊆
      jointRight N T (smallCut (3 * N) Q) Y := by
  intro q hq
  obtain ⟨hqT, hb, _, hνq, hνp, hf⟩ := mem_selectedRight.mp hq
  obtain ⟨hqI, _, hChenq, hq₀, hq₂⟩ := canonical_genuine_support hνq
  obtain ⟨hpI, _, hChenp, hp₀, hp₂⟩ := canonical_genuine_support hνp
  have hW := hWheel q hqT hb
  have hY := rightClean_strip_five.mp (mask_part_nonzero hf)
  have hBoth (p : ℕ) (hp : p ∈ Y.primesLE) :
      ¬ p ∣ q + 6 ∧ ¬ p ∣ ChenAllResidueRows.stripFive (q + 8) := by
    by_cases h7 : 7 < p
    · exact (hY p hp h7).2.2
    · exact (QuantRowsToJoint39FourMoment.clean_right_at_small_prime
        (Nat.prime_of_mem_primesLE hp) (by omega) hW).2.2
  refine mem_filter.mpr ⟨hqI, hpI, hChenq, hChenp, hq₀, hq₂, hp₀, hp₂, ?_, ?_,
    fun p hp => (hBoth p hp).1, fun p hp => (hBoth p hp).2, hW⟩
  · rcases hW.1 with h | h <;> omega
  · rcases hW.1 with h | h <;> omega

/-- The two old debit terms and the upper-selector replacement debit all
refer to the exact same set of right endpoints. -/
noncomputable def totalDebit (T : ℕ) (A : Finset ℕ) (ν m u v f U : ℕ → ℝ) : ℝ :=
  ∑ q ∈ A, (v (T - q) * (ν q * f q) + m (T - q) * (v q * f q) +
    m (T - q) * (|u q| * (U q - f q)))

private theorem local_debit_eq {N T d a b : ℕ} {ν m u v f U : ℕ → ℝ}
    (hν : ∀ q, q ∉ Ioc N (2 * N) → ν q = 0)
    (hm : ∀ q, q ∉ Ioc N (2 * N) → m q = 0)
    (hu : ∀ q, q ∉ Ioc N (2 * N) → u q = 0)
    (hv : ∀ q, q ∉ Ioc N (2 * N) → v q = 0) :
    rowPair T d a b v (fun q => ν q * f q) +
      rowPair T d a b m (fun q => v q * f q) +
      rowPair T d a b m (fun q => |u q| * (U q - f q)) =
      totalDebit T (rowLine N T d a b) ν m u v f U := by
  rw [rowPair_eq_sum_line (N := N) hv (fun q hq => by rw [hν q hq, zero_mul]),
    rowPair_eq_sum_line (N := N) hm (fun q hq => by rw [hv q hq, zero_mul]),
    rowPair_eq_sum_line (N := N) hm (fun q hq => by rw [hu q hq, abs_zero, zero_mul])]
  simp only [totalDebit, sum_add_distrib]

/-- The six-root main term and both Fourier exceptions are unconditional
given the ranked block. The remaining input is the explicitly normalized
sum of the three relative debit terms on that same block. -/
theorem eventual_block_counts_of_debits {Q b H b' W K : ℕ} {η τ c₀ C δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (hBlock : ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ)
    (hDebit : ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (A : Finset ℕ),
      (∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ rightWheel q) →
      let B := 3 * N
      let w := smallCut B Q
      let γ := maskExponent (rankAlpha Q) H b'
      let Y := powerFloor B γ
      let ν := canonicalGenuine N Q
      let m := canonicalModel N Q η τ
      let u := canonicalU N Q b η τ
      let v := canonicalDebit N Q b η C δ
      totalDebit T A ν m u v (exactSelector Y) (QuantRowsToJoint39Auxiliary.upper Y H b') ≤
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (B : ℝ) * Real.log (B : ℝ) ^ 2 *
          density (rightRoots T) w / 100800) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (N : ℝ) ^ (1 - savingExponent (rankAlpha Q) / 2) ∧
      ∀ T : ℕ, 5 * N ≤ 2 * T → 2 * T ≤ 7 * N → T % 6 = 4 → T ∉ E →
        c * (N : ℝ) / Real.log ((3 * N : ℕ) : ℝ) ^ 6 ≤
          ((jointRight N T (smallCut (3 * N) Q)
            (powerFloor (3 * N) (maskExponent (rankAlpha Q) H b'))).card : ℝ) := by
  obtain ⟨A₀, hA₀, hDensity⟩ := eventually_density_log
  let κ := savingExponent (rankAlpha Q)
  let s := c₀ * rankAlpha Q ^ 2
  let c := s ^ 2 * A₀ / 100800
  have hs : 0 < s := by dsimp only [s]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hκ : 0 < κ := by dsimp only [κ, savingExponent]; positivity
  have hPower := eventually_power_exceptions hκ hc (show 0 ≤ 5 * C ^ 3 by positivity)
  have hFour := ranked_block_auxiliary_fourier hα hα₁ H b'
  refine ⟨c, hc, ?_⟩
  filter_upwards [hBlock, hDebit, hDensity, eventually_six_rounding, hPower, hFour,
    eventually_ge_atTop (20000 : ℕ)] with N hBlock hDebit hDensity hRound hPower hFour hN
  let B := 3 * N
  let w := smallCut B Q
  let Y := powerFloor B (maskExponent (rankAlpha Q) H b')
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  let f := exactSelector Y
  let U := QuantRowsToJoint39Auxiliary.upper Y H b'
  let L := Real.log (B : ℝ)
  let t := c * (N : ℝ) / L ^ 4
  let m₀ := modelScalar B Q η τ
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B]; omega))
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hm₀ : s * L ≤ m₀ := hBlock.positive_model
  have hm₀' : 0 ≤ m₀ := (mul_nonneg hs.le hL.le).trans hm₀
  have hmCap : m₀ ≤ (5 * C ^ 3) * L := by
    dsimp only [m₀, L, B]
    linarith only [hBlock.core.scalar, hL]
  have hνOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : ν q = 0 := by
    exact ite_eq_right hq
  have hmOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : m q = 0 := by
    change m₀ * roughWeight (2 * N) w q = 0
    rw [rough_on_block, onBlock, ite_eq_right hq, mul_zero]
  have huOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : u q = 0 := by
    exact ite_eq_right hq
  have hvOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : v q = 0 := by
    exact ite_eq_right hq
  have hmRange (q : ℕ) : 0 ≤ m q ∧ m q ≤ (5 * C ^ 3) * L := by
    have hh := rough_weight_bounds (2 * N) w q
    exact ⟨mul_nonneg hm₀' hh.1, ((mul_le_mul_of_nonneg_left hh.2 hm₀').trans_eq
      (mul_one _)).trans hmCap⟩
  obtain ⟨hY, hYw, _, _, _, hFUpper⟩ := hFour
  refine ⟨exceptions N 1050 ν m u f U t, ?_, ?_⟩
  · exact hPower 1050 ν m u f U (by decide) hνOut hmOut huOut
      (fun q _ => (abs_of_nonneg (canonical_genuine_bounds N Q q).1).trans_le
        (canonical_genuine_bounds N Q q).2)
      (fun q _ => (abs_of_nonneg (hmRange q).1).trans_le (hmRange q).2)
      (fun q _ => (abs_of_nonneg (selector_unit_interval Y q).1).trans_le
        (selector_unit_interval Y q).2)
      hBlock.fourier (hFUpper b W K η τ c₀ C δ hBlock)
  intro T hTlo hThi hTmod hGood
  obtain ⟨a, ha, bRow, hbRow, hRow⟩ := select_rows hTmod
  let V := density (rightRoots T) w
  let M := rowPair T 1050 a bRow m (fun q => m q * f q)
  let E := totalDebit T (rowLine N T 1050 a bRow) ν m u v f U
  have hV : A₀ / L ^ 6 ≤ V := hDensity T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₀ / L ^ 6).trans hV
  have hRound' : sixRounding w ≤ (N : ℝ) / 16800 * V :=
    hRound T w hw hBlock.small.cutoffB
  have hMain : s ^ 2 * ((N : ℝ) / 16800 * L ^ 2 * V) ≤ M := calc
    _ = (s * L) ^ 2 * ((N : ℝ) / 16800 * V) := by ring
    _ ≤ m₀ ^ 2 * ((N : ℝ) / 16800 * V) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs.le hL.le) hm₀ 2) (by positivity)
    _ ≤ _ := by
      apply le_trans _ (row_model_six hN hTlo hThi hw hYw hm₀' hbRow hRow)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m₀)
      change (N : ℝ) / 16800 * V ≤ (N : ℝ) / 8400 * V - sixRounding w
      linarith only [hRound']
  have hCost : E ≤ s ^ 2 * (N : ℝ) * L ^ 2 * V / 33600 := by
    have hh := hDebit T (rowLine N T 1050 a bRow) (by
      intro q hq
      obtain ⟨hqT, hqI, hpI, hqR, _⟩ := mem_rowLine.mp hq
      exact ⟨hqT, hqI, hpI, (hRow q hqT hqR).2.1⟩)
    change E ≤ s ^ 2 * (B : ℝ) * L ^ 2 * V / 100800 at hh
    apply hh.trans_eq
    dsimp only [B]
    push_cast
    ring
  have hMargin : 3 * t ≤ M - E := calc
    _ = s ^ 2 * (N : ℝ) * L ^ 2 * (A₀ / L ^ 6) / 33600 := by
      dsimp only [t, c]
      field_simp [hL.ne']
      ring
    _ ≤ s ^ 2 * (N : ℝ) * L ^ 2 * V / 33600 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
    _ ≤ _ := by linarith only [hMain, hCost]
  have hCostEq := local_debit_eq (T := T) (d := 1050) (a := a) (b := bRow) (f := f) (U := U)
    hνOut hmOut huOut hvOut
  have hJ := count_of_margin ha hbRow (by omega) hGood
    (canonical_genuine_bounds N Q) (fun q => (hmRange q).1)
    (selector_unit_interval Y) (fun q => (selector_bounds hY H b' q).2)
    (canonical_lower hBlock) (by
      dsimp only [M, E] at hMargin
      rw [← hCostEq] at hMargin
      linarith only [hMargin])
  have hS := card_le_card (selected_subset_joint (N := N) (Q := Q) (Y := Y)
    (a := a) (fun q hq hRow' => (hRow q hq hRow').2.1))
  have hJ' : t / L ^ 2 ≤ ((jointRight N T w Y).card : ℝ) :=
    ((div_le_iff₀ (sq_pos_of_pos hL)).mpr hJ).trans (Nat.cast_le.mpr hS)
  apply le_trans _ hJ'
  dsimp only [t, L]
  rw [div_div, ← pow_add]

#print axioms eventual_block_counts_of_debits

end PhysicalCount


section OriginalWindow

open ChenSquareSample.WindowModel
open scoped Topology

private theorem jointRight_mono {N T w Y Y' : ℕ} (hY : Y ≤ Y') :
    jointRight N T w Y' ⊆ jointRight N T w Y := by
  intro q hq
  obtain ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25, hOne, hTwo, hWheel⟩ := mem_filter.mp hq
  have cut (p : ℕ) (hp : p ∈ Y.primesLE) : p ∈ Y'.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hY, Nat.prime_of_mem_primesLE hp⟩
  exact mem_filter.mpr ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25,
    fun p hp' => hOne p (cut p hp'), fun p hp' => hTwo p (cut p hp'), hWheel⟩

/-- Transport from the physical box to the original upper-half window.
The fixed power is now written in terms of the original scale X. -/
theorem transport_to_original_window {c γ δ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hδ : δ ≤ 1)
    (w : ℕ → ℕ) (hBlock : ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (N : ℝ) ^ (1 - δ) ∧
      ∀ T : ℕ, 5 * N ≤ 2 * T → 2 * T ≤ 7 * N → T % 6 = 4 → T ∉ E →
        c * (N : ℝ) / Real.log ((3 * N : ℕ) : ℝ) ^ 6 ≤
          ((jointRight N T (w N) (powerFloor (3 * N) γ)).card : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - δ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
        (c / 128) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤
          ((jointRight (3 * X / 5) T (w (3 * X / 5)) (powerFloor X γ)).card : ℝ) := by
  have hScale : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with X hX
    omega
  filter_upwards [hScale.eventually hBlock, eventually_ge_atTop (40 : ℕ)] with X hX hBig
  let N := 3 * X / 5
  obtain ⟨E, hE, hEnough⟩ := hX
  have hNX : N ≤ X := by dsimp only [N]; omega
  have hTransfer : (N : ℝ) ^ (1 - δ) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (sub_nonneg.mpr hδ)
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_left hTransfer (by positivity)), ?_⟩
  intro T hTlo hThi hTmod hNot
  have hLower : 5 * N ≤ 2 * T := by dsimp only [N]; omega
  have hUpper : 2 * T ≤ 7 * N := by dsimp only [N]; omega
  have hHalf : X ≤ 2 * N := by dsimp only [N]; omega
  have hXC : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXb : X ≤ 3 * N := by omega
  have hUpperB : 3 * N ≤ 2 * X := by dsimp only [N]; omega
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let L' := 1 + Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hL' : 0 < L' := by
    dsimp only [L']
    linarith only [Real.log_natCast_nonneg X]
  have hLog : L ≤ 2 * L' := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have hTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    have hBig := Real.log_le_log (Nat.cast_pos.mpr (show 0 < 3 * N by omega))
      (show ((3 * N : ℕ) : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hUpperB)
    rw [Real.log_mul (by norm_num) hXC.ne'] at hBig
    dsimp only [L, L']
    linarith only [hTwo, hBig]
  have hY : powerFloor X γ ≤ powerFloor (3 * N) γ := by
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXb) hγ
  have hCard := card_le_card (jointRight_mono (N := N) (T := T) (w := w N) hY)
  have hCount := (hEnough T hLower hUpper hTmod hNot).trans (Nat.cast_le.mpr hCard)
  apply le_trans _ hCount
  have hXR : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hHalf
  calc
    _ = c * ((X : ℝ) / 2) / (2 * L') ^ 6 := by
      change (c / 128) * (X : ℝ) / L' ^ 6 = c * ((X : ℝ) / 2) / (2 * L') ^ 6
      rw [mul_pow]
      field_simp [hL'.ne']
      ring
    _ ≤ c * (N : ℝ) / (2 * L') ^ 6 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa only [mul_comm] using hXR)) hc.le)
      (by positivity)
    _ ≤ c * (N : ℝ) / L ^ 6 := div_le_div_of_nonneg_left (by positivity)
      (pow_pos hL 6) (pow_le_pow_left₀ hL.le hLog 6)

#print axioms transport_to_original_window

end OriginalWindow


section FixedPower

open ChenSquareSample.WindowModel
open QuantRowsToJoint39Auxiliary QuantRowsToJoint39ExplicitFourier
open scoped Topology

private theorem jointRight_anchor_mono {N T w w' Y : ℕ} (hw : w ≤ w') :
    jointRight N T w' Y ⊆ jointRight N T w Y := by
  intro q hq
  obtain ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25, hOne, hTwo, hWheel⟩ := mem_filter.mp hq
  have cut (r : ℕ) (hr : r ∈ w.primesLE) : r ∈ w'.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hr).1.trans hw, Nat.prime_of_mem_primesLE hr⟩
  exact mem_filter.mpr ⟨hqI, hpI, hCq, hCp, fun r hr => hq r (cut r hr),
    fun r hr => hq₂ r (cut r hr), fun r hr => hp r (cut r hr), fun r hr => hp₂ r (cut r hr),
    h6, h25, hOne, hTwo, hWheel⟩

/-- The right endpoint set uses a single physical cutoff for all six forms.
Two summands remain actual Chen numbers. -/
noncomputable def fixedPowerRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  jointRight (3 * X / 5) T (powerFloor X γ) (powerFloor X γ)

theorem fixed_power_counts_of_debits {Q b H b' W K : ℕ} {η τ c₀ C δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (hBlock : ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ)
    (hDebit : ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (A : Finset ℕ),
      (∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧
        QuantRowsToJoint39FourMoment.rightWheel q) →
      let B := 3 * N
      let w := smallCut B Q
      let Y := powerFloor B (maskExponent (rankAlpha Q) H b')
      totalDebit T A (canonicalGenuine N Q) (canonicalModel N Q η τ) (canonicalU N Q b η τ)
          (canonicalDebit N Q b η C δ) (exactSelector Y) (QuantRowsToJoint39Auxiliary.upper Y H b') ≤
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (B : ℝ) * Real.log (B : ℝ) ^ 2 *
          RoughModel.density (QuantRowsToJoint39FourMoment.rightRoots T) w / 100800) :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T % 6 = 4 → T ∉ E →
        c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤ ((fixedPowerRight X T γ).card : ℝ) := by
  obtain ⟨c, hc, hWeighted⟩ := eventual_block_counts_of_debits hc₀ hC hα hα₁ hBlock hDebit
  let γ := maskExponent (rankAlpha Q) H b'
  let ρ := savingExponent (rankAlpha Q) / 2
  have hγ : 0 < γ := by dsimp only [γ, maskExponent]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ, savingExponent]; positivity
  have hρ₁ : ρ ≤ 1 := by unfold ρ savingExponent; linarith only [hα₁]
  have hOriginal := transport_to_original_window hc hγ.le hρ₁ (fun N => smallCut (3 * N) Q) hWeighted
  have hScale : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with X hX
    omega
  have hFit := hScale.eventually (ranked_block_auxiliary_fourier hα hα₁ H b')
  refine ⟨c / 128, γ, ρ, by positivity, hγ, hρ, ?_⟩
  filter_upwards [hOriginal, hFit, eventually_ge_atTop (40 : ℕ)] with X hOriginal hFit hBig
  obtain ⟨E, hE, hCount⟩ := hOriginal
  refine ⟨E, hE, ?_⟩
  intro T hLo hHi hMod hNot
  let N := 3 * X / 5
  have hXb : X ≤ 3 * N := by dsimp only [N]; omega
  have hY : powerFloor X γ ≤ smallCut (3 * N) Q := by
    apply le_trans _ hFit.2.1
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXb) hγ.le
  exact (hCount T hLo hHi hMod hNot).trans
    (Nat.cast_le.mpr (card_le_card (jointRight_anchor_mono (N := N) (T := T) hY)))

#print axioms fixed_power_counts_of_debits

end FixedPower



end QuantRowsToJoint39Assembly







