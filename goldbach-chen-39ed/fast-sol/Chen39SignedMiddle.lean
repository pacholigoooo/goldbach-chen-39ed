import Chen39FiveAdjustedWeight
import Chen39TrimmedCentral
import Chen39ForcedFiveBand
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Signed middle subtraction with the corrected hard-residue weight

The signs are applied to each candidate before summation. The two subtractive
terms concern the smaller factor of the same shifted value `q+6`.
-/

namespace Chen39SignedMiddle

open Finset Filter ArithmeticFunction Chen39CofactorLowerTail ChenHighBandAsymptotic
open Chen39SmallCofactorCandidates Chen39TrimmedCentral Chen39FiveAdjustedWeight
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_support
  from Chen39SymmetricSquareSieve
open private Chen39TrimmedCentral.lambdaTwo_prime from Chen39TrimmedCentral
open private Chen39BothEndDebits.lambda_two_eq from Chen39BothEndDebits
open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity

noncomputable def envelope (q : ℕ) : ℝ := lambdaTwo (q + 6) * secondWeight (q + 8)

noncomputable def signedMoment (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((moebius (q + 6) : ℤ) : ℝ) * envelope q

private theorem mangoldt_zero_of_squarefree_nonprime {t : ℕ} (hSF : Squarefree t) (hp : ¬ t.Prime) :
    vonMangoldt t = 0 := by
  by_contra h
  exact hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hSF, vonMangoldt_ne_zero_iff.mp h⟩)

private theorem factor_count_two_of_nonprime_nonzero {t : ℕ} (ht : 1 < t) (hSF : Squarefree t)
    (hp : ¬ t.Prime) (hNZ : lambdaTwo t ≠ 0) : t.primeFactorsList.length = 2 := by
  have hPos := lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg t) hNZ.symm
  have hUpper := Chen39SymmetricSquareSieve.lambdaTwo_support hSF hPos
  have hLower : 0 < t.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr ht
  have hNotOne : t.primeFactorsList.length ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
  omega

/-- On squarefree support the Möbius sign is negative on the true prime branch
and positive on the semiprime branch. -/
theorem weight_eq_signed_envelope {q : ℕ} (hSF : Squarefree (q + 6)) :
    weight q = (1 - ((moebius (q + 6) : ℤ) : ℝ)) / 2 * envelope q := by
  by_cases hp : (q + 6).Prime
  · rw [weight, envelope, vonMangoldt_apply_prime hp, Chen39TrimmedCentral.lambdaTwo_prime hp,
      moebius_apply_prime hp]
    push_cast
    ring
  have hZero := mangoldt_zero_of_squarefree_nonprime hSF hp
  by_cases hLam : lambdaTwo (q + 6) = 0
  · simp [weight, envelope, hZero, hLam]
  have hTwo := factor_count_two_of_nonprime_nonzero (by omega : 1 < q + 6) hSF hp hLam
  have hMobius : moebius (q + 6) = 1 := by
    rw [moebius_apply_of_squarefree hSF, cardFactors_apply, hTwo]
    norm_num
  simp [weight, envelope, hZero, hMobius]

theorem sum_weight_eq_signed_half_difference (S : Finset ℕ)
    (hS : ∀ q ∈ S, Squarefree (q + 6)) :
    (∑ q ∈ S, weight q) = ((∑ q ∈ S, envelope q) - signedMoment S) / 2 := by
  unfold signedMoment
  rw [← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro q hq
  rw [weight_eq_signed_envelope (hS q hq)]
  ring

def middlePredicate (Y U q : ℕ) : Prop :=
  (q + 6).primeFactorsList.length = 2 ∧ Y < (q + 6).minFac ∧ (q + 6).minFac < U

def endPredicate (Y U q : ℕ) : Prop :=
  (q + 6).primeFactorsList.length = 2 ∧ ((q + 6).minFac ≤ Y ∨ U ≤ (q + 6).minFac)

noncomputable def correctedMiddle (S : Finset ℕ) (Y U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (middlePredicate Y U), envelope q

noncomputable def correctedEnds (S : Finset ℕ) (Y U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (endPredicate Y U), envelope q

noncomputable def correctedCentral (S : Finset ℕ) (Y U : ℕ) : ℝ :=
  (∑ q ∈ S, envelope q) - correctedMiddle S Y U

private theorem envelope_eq_prime_plus_composite {q : ℕ} (hSF : Squarefree (q + 6)) :
    envelope q = weight q + if (q + 6).primeFactorsList.length = 2 then envelope q else 0 := by
  by_cases hp : (q + 6).Prime
  · rw [weight, envelope, vonMangoldt_apply_prime hp, Chen39TrimmedCentral.lambdaTwo_prime hp]
    simp [Nat.primeFactorsList_prime hp, pow_two]
  have hZero := mangoldt_zero_of_squarefree_nonprime hSF hp
  by_cases hTwo : (q + 6).primeFactorsList.length = 2
  · simp [weight, hTwo, hZero]
  have hLam : lambdaTwo (q + 6) = 0 := by
    by_contra hNZ
    exact hTwo (factor_count_two_of_nonprime_nonzero (by omega : 1 < q + 6) hSF hp hNZ)
  simp [envelope, weight, hTwo, hLam, hZero]

/-- Exact cancellation of each middle-band contribution on the same candidate. -/
theorem correctedCentral_eq_weight_add_ends (S : Finset ℕ) (Y U : ℕ)
    (hS : ∀ q ∈ S, Squarefree (q + 6)) :
    correctedCentral S Y U = (∑ q ∈ S, weight q) + correctedEnds S Y U := by
  unfold correctedCentral correctedMiddle correctedEnds
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have h := envelope_eq_prime_plus_composite (hS q hq)
  unfold middlePredicate endPredicate
  by_cases hTwo : (q + 6).primeFactorsList.length = 2
  · simp only [hTwo, ite_true, true_and] at h ⊢
    have hZero : weight q = 0 := by linarith only [h]
    have hCmp : (Y < (q + 6).minFac ∧ (q + 6).minFac < U) ↔
        ¬ ((q + 6).minFac ≤ Y ∨ U ≤ (q + 6).minFac) := by omega
    by_cases hEnd : (q + 6).minFac ≤ Y ∨ U ≤ (q + 6).minFac
    · have hm : ¬ (Y < (q + 6).minFac ∧ (q + 6).minFac < U) := fun hh => hCmp.mp hh hEnd
      simp [hEnd, hm, hZero]
    · have hm := hCmp.mpr hEnd
      simp [hEnd, hm, hZero]
  · simpa only [hTwo, ite_false, false_and, add_zero, sub_zero] using h

/-- The corrected factor multiplies the old same-candidate weight by one explicit positive factor. -/
theorem envelope_eq_log_scaled_rightWeight {q : ℕ} (hq : 2 < q) (h5 : 5 ∣ q + 8)
    (hSF : Squarefree (q + 8)) :
    envelope q = (Real.log ((q + 8 : ℕ) : ℝ) / (2 * Real.log 5)) * rightWeight q := by
  have hLog : Real.log (5 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold envelope secondWeight rightWeight
  rw [ite_eq_left h5, ← Chen39BothEndDebits.lambda_two_eq (q + 8),
    ChenForcedFiveLambdaTwo.lambdaTwo_right_of_forced_five hq h5 hSF]
  field_simp [hLog]

private theorem forced_five_of_candidate {X n q w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (h : CandidateData X n q w) (hNoFive : ¬5 ∣ q + 6) : 5 ∣ q + 8 := by
  have hP : 5 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  obtain ⟨hp, hp₂, hq, hq₂⟩ := h.anchor_clean
  exact ChenForcedFiveLambdaTwo.forced_five_of_clean_neighbours (Nat.sub_add_cancel h.le_target) hn
    (hp 5 hP) (hp₂ 5 hP) (hq 5 hP) (hq₂ 5 hP) hNoFive

theorem correctedEnds_le_scaled {X n w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (S : Finset ℕ) (Y U : ℕ) (hS : ∀ q ∈ S, CandidateData X n q w) :
    correctedEnds (withoutFive S) Y U ≤
      (Real.log ((n + 8 : ℕ) : ℝ) / (2 * Real.log 5)) * Chen39MiddleCofactor.endWeight (withoutFive S) Y U := by
  let Q := (withoutFive S).filter (endPredicate Y U)
  have hFrozen : Chen39MiddleCofactor.endWeight (withoutFive S) Y U = ∑ q ∈ Q, rightWeight q := by
    unfold Chen39MiddleCofactor.endWeight
    apply sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Q, mem_filter, endPredicate]
  change (∑ q ∈ Q, envelope q) ≤ _
  rw [hFrozen, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hq', _⟩ := mem_filter.mp hq
  obtain ⟨hqS, hNoFive⟩ := mem_filter.mp hq'
  have h := hS q hqS
  have h5 := forced_five_of_candidate hn hw h hNoFive
  have hSmall : 2 < q := by have := h.mod_six; omega
  have hLog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < q + 8))
    (Nat.cast_le.mpr (Nat.add_le_add_right h.le_target 8))
  have hWeight : 0 ≤ rightWeight q := mul_nonneg
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)
  rw [envelope_eq_log_scaled_rightWeight hSmall h5 h.shift_squarefree.2]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLog (by positivity)) hWeight

/-- Positive total envelope in the forced-five branch already needs the two
primes `q` and `(q+8)/5`, even if `q+6` is allowed to be composite. -/
theorem positive_envelope_prime_pair {X n q w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (h : CandidateData X n q w) (hNoFive : ¬5 ∣ q + 6) (hPos : 0 < envelope q) :
    ∃ u : ℕ, u.Prime ∧ (5 * u - 8).Prime ∧ q + 8 = 5 * u := by
  have h5 := forced_five_of_candidate hn hw h hNoFive
  let u := (q + 8) / 5
  have hMul : 5 * u = q + 8 := Nat.mul_div_cancel' h5
  have hSecond := pos_of_mul_pos_right hPos (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 6))
  change 0 < secondWeight (q + 8) at hSecond
  rw [secondWeight, ite_eq_left h5] at hSecond
  have hVon := pos_of_mul_pos_right hSecond (Real.log_natCast_nonneg (q + 8))
  have hU : u.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨h.shift_squarefree.2.squarefree_of_dvd (Nat.div_dvd_of_dvd h5), vonMangoldt_pos_iff.mp hVon⟩
  exact ⟨u, hU, by rw [hMul, Nat.add_sub_cancel]; exact h.genuine.2.1, hMul.symm⟩

/-- Transfer the previously bounded ends to the actual corrected weight. -/
theorem eventually_corrected_ends_le {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCutoff : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        let Y := subpowerCut X
        correctedEnds (withoutFive S) Y (highCut X Y) ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hFive : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hFloor := ((tendsto_rpow_atTop hα).comp hCast).eventually_ge_atTop (5 : ℝ)
  filter_upwards [Chen39ForcedFiveBand.eventually_physical_hard_endWeight_le hβ hα hCutoff hExp (mul_pos hε hFive),
    Chen39CofactorCommonDensity.eventually_log_near_X, hFloor, hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (120 : ℕ)] with X hEnds hNear hFloorX hLogX hX n hn hn5 z S hSub Y
  let w := ⌊(X : ℝ) ^ α⌋₊
  let ℓ := Real.log (X : ℝ)
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  change 1 ≤ ℓ at hLogX
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLogX
  have hnX := (mem_Icc.mp (mem_filter.mp hn).1).2
  have hw₅ : 5 ≤ w := Nat.le_floor hFloorX
  have hData (q : ℕ) (hq : q ∈ S) : CandidateData X n q w := mem_candidate hX hβ hCutoff (hSub hq)
  have hFin := correctedEnds_le_scaled hn5 hw₅ S Y (highCut X Y) hData
  have hR : B / (2 * Real.log 5) ≤ ℓ / Real.log 5 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hFive)).mpr
    have hNear' : B ≤ (11 / 10 : ℝ) * ℓ := hNear n hnX
    have hCancel : ℓ / Real.log 5 * (2 * Real.log 5) = 2 * ℓ := by
      calc
        _ = 2 * (ℓ / Real.log 5 * Real.log 5) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hFive.ne']
    rw [hCancel]
    linarith only [hNear', hℓ.le]
  calc
    _ ≤ (B / (2 * Real.log 5)) * Chen39MiddleCofactor.endWeight (withoutFive S) Y (highCut X Y) := hFin
    _ ≤ (B / (2 * Real.log 5)) * ((ε * Real.log 5) * (X : ℝ) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_left (hEnds n hn hn5 z S hSub) (by dsimp only [B]; positivity)
    _ ≤ (ℓ / Real.log 5) * ((ε * Real.log 5) * (X : ℝ) / ℓ ^ 3) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by
      change (ℓ / Real.log 5) * ((ε * Real.log 5) * (X : ℝ) / ℓ ^ 3) = ε * (X : ℝ) / ℓ ^ 2
      field_simp [hFive.ne', hℓ.ne']

/-- A positive margin on the explicitly signed corrected central sum suffices. -/
theorem eventually_witness_of_corrected_central_lower {β α c : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCutoff : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        let Y := subpowerCut X
        c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ correctedCentral (withoutFive S) Y (highCut X Y) →
          Sol39Chen.HasRepresentation n := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_corrected_ends_le hβ hα hCutoff hExp (half_pos hc),
    hLog.eventually_ge_atTop 1, eventually_ge_atTop (120 : ℕ)]
    with X hEnds hℓ₁ hX n hn hn5 z S hSub Y hMain
  let w := ⌊(X : ℝ) ^ α⌋₊
  have hData (q : ℕ) (hq : q ∈ withoutFive S) : CandidateData X n q w :=
    mem_candidate hX hβ hCutoff (hSub (mem_filter.mp hq).1)
  have hP : 0 < ∑ q ∈ withoutFive S, weight q := by
    have hE := hEnds n hn hn5 z S hSub
    have hEq := correctedCentral_eq_weight_add_ends (withoutFive S) Y (highCut X Y)
      (fun q hq => (hData q hq).shift_squarefree.1)
    have hℓ : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hℓ₁
    have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMargin : 0 < (c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ 2 :=
      div_pos (mul_pos (half_pos hc) hx) (sq_pos_of_pos hℓ)
    rw [hEq] at hMain
    have hMul : c * (X : ℝ) / Real.log (X : ℝ) ^ 2 =
        2 * ((c / 2) * (X : ℝ) / Real.log (X : ℝ) ^ 2) := by ring
    linarith only [hMain, hE, hMargin, hMul]
  have hSome : ∃ q ∈ withoutFive S, 0 < weight q := by
    by_contra! h
    exact not_le_of_gt hP (sum_nonpos h)
  obtain ⟨q, hq, hPos⟩ := hSome
  have h := hData q hq
  have hShift := support_shifts h.shift_squarefree.1 h.shift_squarefree.2 hPos
  refine ⟨n - q, mem_range.mpr (by omega), h.genuine.1, ?_⟩
  rw [show n - (n - q) = q by have := h.le_target; omega]
  exact ⟨h.genuine.2, hShift⟩

def directionPredicate (Y U i q : ℕ) : Prop :=
  middlePredicate Y U q ∧ (q + 6).minFac % 3 = i

noncomputable def directedMiddle (S : Finset ℕ) (Y U i : ℕ) : ℝ :=
  ∑ q ∈ S.filter (directionPredicate Y U i), envelope q

theorem correctedMiddle_eq_directed (S : Finset ℕ) (Y U : ℕ)
    (hS : ∀ q ∈ S, (q + 6) % 3 = 2) :
    correctedMiddle S Y U = directedMiddle S Y U 1 + directedMiddle S Y U 2 := by
  let P := S.filter (directionPredicate Y U 1)
  let Q := S.filter (directionPredicate Y U 2)
  have hDisjoint : Disjoint P Q := disjoint_left.mpr fun q hP hQ => by
    have h₁ : (q + 6).minFac % 3 = 1 := (mem_filter.mp hP).2.2
    have h₂ : (q + 6).minFac % 3 = 2 := (mem_filter.mp hQ).2.2
    omega
  have hUnion : S.filter (middlePredicate Y U) = P ∪ Q := by
    ext q
    constructor
    · intro hq
      obtain ⟨hqS, hM⟩ := mem_filter.mp hq
      have hMod := hS q hqS
      have hNZ : (q + 6).minFac % 3 ≠ 0 := by
        intro h0
        have hDiv := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.minFac_dvd (q + 6))
        have hZero := Nat.mod_eq_zero_of_dvd hDiv
        omega
      have hLt := Nat.mod_lt (q + 6).minFac (by decide : 0 < 3)
      have hChoice : (q + 6).minFac % 3 = 1 ∨ (q + 6).minFac % 3 = 2 := by omega
      rcases hChoice with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hqS, hM, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hqS, hM, h⟩)
    · intro hq
      rcases mem_union.mp hq with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  unfold correctedMiddle directedMiddle
  rw [hUnion, sum_union hDisjoint]

private theorem ordered_factors {t : ℕ} (ht : 1 < t) (hSF : Squarefree t)
    (hTwo : t.primeFactorsList.length = 2) :
    let a := t.minFac
    let b := t / a
    a.Prime ∧ b.Prime ∧ a < b ∧ a * b = t := by
  obtain ⟨v, hv, he, hOrder, _⟩ := ChenAllBandLabels.minFac_complement_above_cutoff
    (w := 0) ht (by omega) hTwo
  have ha := Nat.minFac_prime (by omega : t ≠ 1)
  have hV : t / t.minFac = v := Nat.eq_of_mul_eq_mul_left ha.pos
    ((Nat.mul_div_cancel' (Nat.minFac_dvd t)).trans he)
  have hNe : t.minFac ≠ v := by
    intro hEq
    have hSqEq : t.minFac * t.minFac = t :=
      (congrArg (fun n : ℕ => t.minFac * n) hEq).trans he.symm
    exact Nat.squarefree_iff_prime_squarefree.mp hSF t.minFac ha
      ⟨1, by simpa only [Nat.mul_one] using hSqEq.symm⟩
  change t.minFac.Prime ∧ (t / t.minFac).Prime ∧ t.minFac < t / t.minFac ∧ t.minFac * (t / t.minFac) = t
  rw [hV]
  exact ⟨ha, hv, lt_of_le_of_ne hOrder hNe, he.symm⟩

private theorem minFac_ordered_primes {r v : ℕ} (hr : r.Prime) (hv : v.Prime) (hLt : r < v) :
    (r * v).minFac = r := by
  have hTwo : 4 ≤ r * v := Nat.mul_le_mul hr.two_le hv.two_le
  have hP := Nat.minFac_prime (by omega : r * v ≠ 1)
  have hLe := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r v)
  rcases hP.dvd_mul.mp (Nat.minFac_dvd (r * v)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hP hr).mp h
  · have hEq := (Nat.prime_dvd_prime_iff_eq hP hv).mp h
    omega

noncomputable def switchedPairs (S : Finset ℕ) (n Y U i : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo Y U) ×ˢ range (n + 7)).filter fun rv => rv.1.Prime ∧ rv.2.Prime ∧ rv.1 < rv.2 ∧
    rv.1 % 3 = i ∧ rv.1 * rv.2 - 6 ∈ S

noncomputable def switchedDirection (S : Finset ℕ) (n Y U i : ℕ) : ℝ :=
  ∑ rv ∈ switchedPairs S n Y U i,
    2 * Real.log (rv.1 : ℝ) * Real.log (rv.2 : ℝ) * secondWeight (rv.1 * rv.2 + 2)

/-- The full directed debit is a bilinear sum with its true cofactor weight
and the original two anchors carried by membership in `S`. -/
theorem directedMiddle_eq_switched (S : Finset ℕ) (n Y U i : ℕ)
    (hS : ∀ q ∈ S, q ≤ n ∧ Squarefree (q + 6)) :
    directedMiddle S Y U i = switchedDirection S n Y U i := by
  let Q := S.filter (directionPredicate Y U i)
  let label (q : ℕ) := ((q + 6).minFac, (q + 6) / (q + 6).minFac)
  have hProd (q : ℕ) : (label q).1 * (label q).2 = q + 6 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hInj : Set.InjOn label Q := by
    intro q _ q' _ hEq
    have he := congrArg (fun rv : ℕ × ℕ => rv.1 * rv.2) hEq
    change (label q).1 * (label q).2 = (label q').1 * (label q').2 at he
    rw [hProd, hProd] at he
    omega
  have hImage : Q.image label = switchedPairs S n Y U i := by
    ext rv
    constructor
    · intro hrv
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hrv
      obtain ⟨hqS, ⟨hTwo, hLo, hHi⟩, hMod⟩ := mem_filter.mp hq
      obtain ⟨ha, hb, hLt, _⟩ := ordered_factors (by omega : 1 < q + 6) (hS q hqS).2 hTwo
      have hUpper : (label q).2 ≤ n + 6 := (Nat.div_le_self _ _).trans (Nat.add_le_add_right (hS q hqS).1 6)
      have hBack : (label q).1 * (label q).2 - 6 = q := by rw [hProd, Nat.add_sub_cancel]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioo.mpr ⟨hLo, hHi⟩,
        mem_range.mpr (Nat.lt_succ_of_le hUpper)⟩, ha, hb, hLt, hMod, hBack.symm ▸ hqS⟩
    · intro hrv
      obtain ⟨r, v⟩ := rv
      obtain ⟨hRange, hr, hv, hLt, hMod, hqS⟩ := mem_filter.mp hrv
      obtain ⟨hR, _⟩ := mem_product.mp hRange
      let q := r * v - 6
      have hBase : 6 ≤ r * v := Nat.mul_le_mul hr.two_le (by have := hr.two_le; omega : 3 ≤ v)
      have hEq : q + 6 = r * v := Nat.sub_add_cancel hBase
      have hTwo : (q + 6).primeFactorsList.length = 2 := by
        rw [hEq]
        simpa only [cardFactors_apply] using (hr.mul_isAlmostPrime_two hv).2
      have hrEq : (label q).1 = r := by
        change (q + 6).minFac = r
        rw [hEq]
        exact minFac_ordered_primes hr hv hLt
      have hvEq : (label q).2 = v := by
        apply Nat.eq_of_mul_eq_mul_left hr.pos
        simpa only [hrEq, hEq] using hProd q
      obtain ⟨hLo, hHi⟩ := mem_Ioo.mp hR
      change Y < r at hLo
      change r < U at hHi
      change r % 3 = i at hMod
      have hqQ : q ∈ Q := by
        refine mem_filter.mpr ⟨hqS, ⟨hTwo, ?_, ?_⟩, ?_⟩
        · change Y < (label q).1
          rw [hrEq]
          exact hLo
        · change (label q).1 < U
          rw [hrEq]
          exact hHi
        · change (label q).1 % 3 = i
          rw [hrEq]
          exact hMod
      exact mem_image.mpr ⟨q, hqQ, Prod.ext hrEq hvEq⟩
  change (∑ q ∈ Q, envelope q) = _
  rw [switchedDirection, ← hImage, sum_image hInj]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hqS, ⟨hTwo, _, _⟩, _⟩ := mem_filter.mp hq
  have hSF := (hS q hqS).2
  obtain ⟨ha, hb, _, _⟩ := ordered_factors (by omega : 1 < q + 6) hSF hTwo
  have hShift : q + 8 = (label q).1 * (label q).2 + 2 := by rw [hProd, Nat.add_assoc]
  have hSF' : Squarefree ((label q).1 * (label q).2) := by rwa [hProd]
  have hWeight : lambdaTwo (q + 6) = 2 * Real.log ((label q).1 : ℝ) * Real.log ((label q).2 : ℝ) := by
    exact (congrArg lambdaTwo (hProd q).symm).trans
      (Chen39SmallCofactorSupport.lambdaTwo_mul_distinct_primes ha hb hSF')
  rw [envelope, hWeight, hShift]

theorem correctedCentral_eq_switched (S : Finset ℕ) (n Y U : ℕ)
    (hS : ∀ q ∈ S, q ≤ n ∧ Squarefree (q + 6) ∧ (q + 6) % 3 = 2) :
    correctedCentral S Y U =
      (∑ q ∈ S, envelope q) - switchedDirection S n Y U 1 - switchedDirection S n Y U 2 := by
  have hData (q : ℕ) (hq : q ∈ S) : q ≤ n ∧ Squarefree (q + 6) := ⟨(hS q hq).1, (hS q hq).2.1⟩
  unfold correctedCentral
  rw [correctedMiddle_eq_directed S Y U (fun q hq => (hS q hq).2.2),
    directedMiddle_eq_switched S n Y U 1 hData, directedMiddle_eq_switched S n Y U 2 hData]
  ring

private theorem six_mod_three_of_candidate {X n q w : ℕ} (h : CandidateData X n q w) : (q + 6) % 3 = 2 := by
  have hMod := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)
  rw [h.mod_six] at hMod
  omega

/-- The larger prime has the opposite nonzero residue modulo three. -/
theorem switched_v_mod_three {S : Finset ℕ} {n Y U i r v : ℕ} (hi : i = 1 ∨ i = 2)
    (hS : ∀ q ∈ S, (q + 6) % 3 = 2) (hPair : (r, v) ∈ switchedPairs S n Y U i) :
    v % 3 = 3 - i := by
  obtain ⟨_, hr, _, hLt, hMod, hMem⟩ := mem_filter.mp hPair
  change r % 3 = i at hMod
  change r < v at hLt
  have hr₂ : 2 ≤ r := hr.two_le
  have hv₃ : 3 ≤ v := by omega
  have hBase : 6 ≤ r * v := Nat.mul_le_mul hr₂ hv₃
  have hProduct := hS (r * v - 6) hMem
  rw [Nat.sub_add_cancel hBase] at hProduct
  have hEq : ((r % 3) * (v % 3)) % 3 = 2 := by rw [← Nat.mul_mod, hProduct]
  have hLtV := Nat.mod_lt v (by decide : 0 < 3)
  rcases hi with rfl | rfl
  · rw [hMod] at hEq
    omega
  · rw [hMod] at hEq
    omega

/-- The switched term retains the prime cofactor of `rv+2`, on exactly the
same physical candidate `rv-6` as the anchors. -/
theorem switchedDirection_eq_forced_five {X n w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (S : Finset ℕ) (Y U i : ℕ) (hS : ∀ q ∈ S, CandidateData X n q w) :
    switchedDirection (withoutFive S) n Y U i =
      ∑ rv ∈ switchedPairs (withoutFive S) n Y U i,
        2 * Real.log (rv.1 : ℝ) * Real.log (rv.2 : ℝ) *
          (Real.log ((rv.1 * rv.2 + 2 : ℕ) : ℝ) * vonMangoldt ((rv.1 * rv.2 + 2) / 5)) := by
  unfold switchedDirection
  apply sum_congr rfl
  intro rv hrv
  obtain ⟨r, v⟩ := rv
  obtain ⟨_, hr, _, hLt, _, hMem⟩ := mem_filter.mp hrv
  let q := r * v - 6
  have h5 := forced_five_of_candidate hn hw (hS q (mem_filter.mp hMem).1) (mem_filter.mp hMem).2
  change r < v at hLt
  have hr₂ : 2 ≤ r := hr.two_le
  have hv₃ : 3 ≤ v := by omega
  have hProd : 6 ≤ r * v := Nat.mul_le_mul hr₂ hv₃
  have hAdd : q + 8 = r * v + 2 := by dsimp only [q]; omega
  have hDiv : 5 ∣ r * v + 2 := hAdd ▸ h5
  change 2 * Real.log (r : ℝ) * Real.log (v : ℝ) * secondWeight (r * v + 2) = _
  rw [secondWeight, ite_eq_left hDiv]

/-- A lower bound for the whole corrected envelope and two upper bounds for
the actual directed switched sums are sufficient at the corrected scale. -/
theorem eventually_witness_of_directed_budget {β α j d₁ d₂ : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCutoff : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hGap : 0 < j - d₁ - d₂) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        let T := withoutFive S
        let Y := subpowerCut X
        let U := highCut X Y
        let B := (X : ℝ) / Real.log (X : ℝ) ^ 2
        j * B ≤ (∑ q ∈ T, envelope q) →
        switchedDirection T n Y U 1 ≤ d₁ * B → switchedDirection T n Y U 2 ≤ d₂ * B →
          Sol39Chen.HasRepresentation n := by
  filter_upwards [eventually_witness_of_corrected_central_lower hβ hα hCutoff hExp hGap,
    eventually_ge_atTop (120 : ℕ)] with X hW hX n hn hn5 z S hSub T Y U B hJ h₁ h₂
  have hData (q : ℕ) (hq : q ∈ T) : CandidateData X n q ⌊(X : ℝ) ^ α⌋₊ :=
    mem_candidate hX hβ hCutoff (hSub (mem_filter.mp hq).1)
  have hIdentity := correctedCentral_eq_switched T n Y U (fun q hq =>
    ⟨(hData q hq).le_target, (hData q hq).shift_squarefree.1, six_mod_three_of_candidate (hData q hq)⟩)
  apply hW n hn hn5 z S hSub
  change (j - d₁ - d₂) * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ correctedCentral T Y U
  rw [hIdentity]
  calc
    _ = j * B - d₁ * B - d₂ * B := by dsimp only [B]; ring
    _ ≤ _ := sub_le_sub (sub_le_sub hJ h₁) h₂

#print axioms weight_eq_signed_envelope
#print axioms sum_weight_eq_signed_half_difference
#print axioms correctedCentral_eq_weight_add_ends
#print axioms correctedEnds_le_scaled
#print axioms positive_envelope_prime_pair
#print axioms eventually_corrected_ends_le
#print axioms eventually_witness_of_corrected_central_lower
#print axioms correctedMiddle_eq_directed
#print axioms directedMiddle_eq_switched
#print axioms correctedCentral_eq_switched
#print axioms switched_v_mod_three
#print axioms switchedDirection_eq_forced_five
#print axioms eventually_witness_of_directed_budget

end Chen39SignedMiddle
