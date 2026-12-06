import Chen39CaiWideRepeated
import Chen39AsymptoticSieveSign

namespace Chen39SixDivisorStock

open Finset Filter ArithmeticFunction
open Chen39AsymptoticSieveSign Chen39AsymptoticSieveRows
open Chen39CaiSlidingBudget Chen39CaiWideRepeated
open Chen39P10ShapeTrims Chen39P11QuotientOmega Chen39OddBuchstabCuts
open Chen39CofactorChenCore Chen39TrueChenShiftTransfer
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical Topology ArithmeticFunction.Moebius
noncomputable section

open private capped_of_narrow right_data from Chen39AsymptoticSieveSign
open private card_divisors_eq_pow_omega from ChenSquarefreeOmegaBound
open private card_filter_or_le card_after_filter rough_filter from Chen39P10ShapeTrims

def topOutside (t : ℕ) : Prop :=
  t.primeFactorsList.length = 11 ∧
    ((∃ p ∈ t.primeFactors, (t : ℝ) ^ (83 / 100 : ℝ) < (p : ℝ)) ∨
      ∃ p ∈ t.primeFactors, ∃ r ∈ t.primeFactors, p ≠ r ∧
        (t : ℝ) ^ (39 / 125 : ℝ) ≤ (p : ℝ) ∧ (t : ℝ) ^ (39 / 125 : ℝ) ≤ (r : ℝ) ∧
        (t : ℝ) ^ (83 / 100 : ℝ) < (p : ℝ) * (r : ℝ))

def rejected (X q : ℕ) : Prop := wideDebit X q ∨ topOutside (q + 6)

def postRights (a b X Z : ℕ) : Finset ℕ := retainedRights rejected a b X Z

def postStock (a b X n Z : ℕ) : Finset ℕ :=
  (roughFiber X n Z (postRights a b X Z)).image (fun q => q + 6)

def tunedBand (t d : ℕ) : Prop :=
  (t : ℝ) ^ (143 / 1000 : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ (t : ℝ) ^ (333 / 1000 : ℝ)

/-- The paper proof of the combinatorial input uses ordered exponents
normalized by the logarithm of the product. -/
def SixGeometry : Prop :=
  ∀ t : ℕ, 1 < t → Squarefree t → t.primeFactorsList.length = 11 →
    (t : ℝ) ^ (1 / 200 : ℝ) ≤ (t.minFac : ℝ) → ¬ topOutside t →
    6 ≤ (t.divisors.filter (tunedBand t)).card

theorem common_budget :
    (13 / 100 : ℚ) * (57 / 100000 + 247 / 100000) < 40 / 100000 ∧
    (113 / 100000 : ℚ) < 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - (77 + 40) / 100000 := by
  norm_num

theorem marginal_budget :
    (137 / 100000 : ℚ) < 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - (77 / 100000 + 161 / 1000000) ∧
    (1343 / 1000000 : ℚ) < 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - (77 / 100000 + (161 + 29) / 1000000) := by
  norm_num

theorem union_debit {X : ℕ} (A : Finset ℕ) {M top : ℝ}
    (hWide : ((A.filter (wideDebit X)).card : ℝ) ≤ 77 * M / 100000)
    (hTop : ((A.filter (fun q => topOutside (q + 6))).card : ℝ) ≤ top * M) :
    ((A.filter (rejected X)).card : ℝ) ≤ (77 / 100000 + top) * M := by
  have hEq : A.filter (rejected X) =
      A.filter (fun q => wideDebit X q ∨ topOutside (q + 6)) := by
    ext q
    simp only [mem_filter, rejected]
  rw [hEq]
  have h := card_filter_or_le A (wideDebit X) (fun q => topOutside (q + 6))
  linarith only [h, hWide, hTop]

theorem common_rough_stock {a b X n Z : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hRows :
      let S := roughFiber X n Z (wheelRights a b X Z)
      let F := roughFiber X n Z (finalRights a b X Z)
      let A := roughFiber X n Z (narrowRights a b X Z)
      (83 / 10000 - 1 / 1024) * M ≤ (S.card : ℝ) ∧
        ((S.filter fun q => ¬ raisedCut X q).card : ℝ) ≤ 8 * M / 100000 ∧
        ((S.filter (balancedOdd X)).card : ℝ) ≤ M / 2000 ∧
        ((S.filter (highOdd X)).card : ℝ) ≤ 2 * M / 100000 ∧
        ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 ∧
        ((F.filter (leastBand X)).card : ℝ) ≤ 292 * M / 100000 ∧
        ((F.filter (topPairBands X)).card : ℝ) ≤ 75 * M / 100000 ∧
        ((F.filter (manySmallFactors X)).card : ℝ) ≤ 2 * M / 100000 ∧
        ((A.filter (wideDebit X)).card : ℝ) ≤ 77 * M / 100000 ∧
        ((A.filter (fun q => topOutside (q + 6))).card : ℝ) ≤ (161 / 1000000 : ℝ) * M) :
    (13724375 / 10000000000 : ℝ) * M ≤ ((roughFiber X n Z (postRights a b X Z)).card : ℝ) := by
  obtain ⟨hMass, hRaise, hBalance, hHigh, hMax, hLeast, hPair, hSmall, hWide, hTop⟩ := hRows
  exact card_after_debits (P := rejected) (extra := 77 / 100000 + 161 / 1000000)
    hM (by norm_num) ⟨hMass, hRaise, hBalance, hHigh, hMax, hLeast, hPair, hSmall,
      union_debit _ hWide hTop⟩

def shortCofactorDebit (X q : ℕ) : Prop :=
  let t := q + 6
  t.primeFactorsList.length = 11 ∧
    ∃ j ∈ Icc (6 : ℕ) 9, j + 1 ≤ (t.primeFactors.filter fun p =>
      (X : ℝ) ^ ((144 / 1000 : ℝ) / (j : ℝ)) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (X : ℝ) ^ ((224 / 1000 : ℝ) / (j : ℝ))).card

def shortPostRights (a b X Z : ℕ) : Finset ℕ :=
  (postRights a b X Z).filter fun q => ¬ shortCofactorDebit X q

theorem short_post_rough_stock {a b X n Z : ℕ} {M : ℝ}
    (hMass : (13724375 / 10000000000 : ℝ) * M ≤
      ((roughFiber X n Z (postRights a b X Z)).card : ℝ))
    (hDebit : (((roughFiber X n Z (postRights a b X Z)).filter (shortCofactorDebit X)).card : ℝ) ≤
      (29 / 1000000 : ℝ) * M) :
    (13434375 / 10000000000 : ℝ) * M ≤ ((roughFiber X n Z (shortPostRights a b X Z)).card : ℝ) := by
  unfold shortPostRights
  rw [rough_filter]
  convert card_after_filter _ _ hMass hDebit using 1
  ring

theorem post_stock_card (a b X n Z : ℕ) :
    (postStock a b X n Z).card = (roughFiber X n Z (postRights a b X Z)).card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

theorem post_stock_sq {a b X n Z t : ℕ} (ht : t ∈ postStock a b X n Z) :
    Squarefree t ∧ t.primeFactorsList.length ≤ 11 := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  have hN : q ∈ narrowRights a b X Z := (mem_filter.mp (mem_filter.mp hq).1).1
  exact (right_data hN).2

theorem scale_inside_band {X t : ℕ} (hX : 1 < X) (hUpper : t < X)
    (hLower : (X : ℝ) ^ (1999 / 2000 : ℝ) < (t : ℝ)) :
    t.divisors.filter (tunedBand t) ⊆ t.divisors.filter (divisorBand X) := by
  intro d hd
  obtain ⟨hDiv, hLo, hHi⟩ := mem_filter.mp hd
  have hX' : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans hX'
  have hLower' : (X : ℝ) ^ (1 / 7 : ℝ) < (t : ℝ) ^ (143 / 1000 : ℝ) := by
    calc
      _ < (X : ℝ) ^ ((1999 / 2000 : ℝ) * (143 / 1000 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt hX' (by norm_num)
      _ = ((X : ℝ) ^ (1999 / 2000 : ℝ)) ^ (143 / 1000 : ℝ) :=
        Real.rpow_mul hXpos.le _ _
      _ < _ := Real.rpow_lt_rpow (Real.rpow_nonneg hXpos.le _) hLower (by norm_num)
  have hUpper' : (t : ℝ) ^ (333 / 1000 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
    (Real.rpow_le_rpow (Nat.cast_nonneg t) (by exact_mod_cast hUpper.le) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hX'.le (by norm_num))
  exact mem_filter.mpr ⟨hDiv, hLower'.trans hLo, hHi.trans hUpper'⟩

private theorem scale_floor_bound {X q : ℕ} (hX : 49 ≤ X)
    (hScale : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ))
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    (X : ℝ) ^ (1999 / 2000 : ℝ) < ((q + 6 : ℕ) : ℝ) := by
  have hL := (mem_Ioc.mp hq).1
  have hP : 0 < (X : ℝ) := by positivity
  have hPow : (X : ℝ) ^ (1999 / 2000 : ℝ) ≤ (X : ℝ) / 2 := calc
    _ = (X : ℝ) / (X : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [show (1999 / 2000 : ℝ) = 1 - 1 / 2000 from by norm_num,
        Real.rpow_sub hP, Real.rpow_one]
    _ ≤ _ := div_le_div_of_nonneg_left hP.le (by norm_num) hScale
  have hHalf : (X : ℝ) / 2 < ((q + 6 : ℕ) : ℝ) :=
    (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (show X < (q + 6) * 2 by omega))
  exact hPow.trans_lt hHalf

theorem post_stock_hits (hGeometry : SixGeometry) {a b X n Z t : ℕ} (hX : 49 ≤ X)
    (hScale : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ))
    (ht : t ∈ postStock a b X n Z) (ht11 : t.primeFactorsList.length = 11) :
    6 ≤ incidenceCount X t := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  obtain ⟨hN, hNot⟩ := mem_filter.mp (mem_filter.mp hq).1
  obtain ⟨hWin, hSq, _⟩ := right_data hN
  have hC := (mem_filter.mp (capped_of_narrow hN)).1
  have hMin := (factor_cut_membership hC).2
  have htUpper := (mem_Ioc.mp hWin).2
  have hLower : ((q + 6 : ℕ) : ℝ) ^ (1 / 200 : ℝ) ≤ ((q + 6).minFac : ℝ) := by
    have hN' : q + 6 ≤ (q + 6).minFac ^ 200 := (show q + 6 ≤ X by omega).trans hMin
    exact (factor_threshold_iff (X := q + 6) (r := (q + 6).minFac)
      (u := 1) (v := 200) (by decide)).mpr (by simpa only [pow_one] using hN')
  have hMain := hGeometry (q + 6) (by omega) hSq ht11 hLower (fun h => hNot (Or.inr h))
  exact hMain.trans (card_le_card (scale_inside_band (by omega) (by omega)
    (scale_floor_bound hX hScale hWin)))

theorem post_band_small {a b X n Z t : ℕ} (hX : 49 ≤ X)
    (hScale : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ))
    (ht : t ∈ postStock a b X n Z) {d : ℕ} (hd : d ∈ t.divisors.filter (divisorBand X)) :
    d ^ 2 < t := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
  have hN : q ∈ narrowRights a b X Z := (mem_filter.mp (mem_filter.mp hq).1).1
  have hLo := scale_floor_bound hX hScale (right_data hN).1
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hUpper := (mem_filter.mp hd).2.2
  have hPow : (d : ℝ) ^ 2 ≤ (X : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hUpper _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
      congr 1
      norm_num
  have hLt := (hPow.trans (Real.rpow_le_rpow_of_exponent_le hX' (by norm_num))).trans_lt hLo
  exact_mod_cast hLt

def signedCount (A : Finset ℕ) (weights : ℕ → ℕ) : ℝ :=
  ∑ t ∈ A, (moebius t : ℝ) * (weights t : ℝ)

def goodFactors (t : ℕ) : Prop := t.primeFactorsList.length ≤ 10

def clippedIncidence (X : ℕ) (A : Finset ℕ) : ℝ :=
  signedCount A (fun t => min 6 (incidenceCount X t))

theorem signed_six {A : Finset ℕ} {weights : ℕ → ℕ} {upper : ℕ}
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hBad : ∀ t ∈ A, t.primeFactorsList.length = 11 → 6 ≤ weights t)
    (hGood : ∀ t ∈ A, goodFactors t → weights t ≤ upper) :
    6 * (A.card : ℝ) + signedCount A weights ≤
      (6 + (upper : ℝ)) * ((A.filter goodFactors).card : ℝ) := by
  have hBase : 6 * (A.card : ℝ) = ∑ _t ∈ A, (6 : ℝ) := by simp [mul_comm]
  have hSize : ((A.filter goodFactors).card : ℝ) = ∑ _t ∈ A.filter goodFactors, (1 : ℝ) := by simp
  rw [hBase, signedCount, ← sum_add_distrib, hSize, mul_sum, sum_filter]
  apply sum_le_sum
  intro t ht
  obtain ⟨hs, hK⟩ := hA t ht
  by_cases hG : goodFactors t
  · rw [ite_eq_left hG]
    have hWeight : (weights t : ℝ) ≤ (upper : ℝ) := by exact_mod_cast hGood t ht hG
    have hAbs : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := t)
    have hMu : (moebius t : ℝ) ≤ 1 := (le_abs_self _).trans hAbs
    have hMul := mul_le_mul_of_nonneg_right hMu (Nat.cast_nonneg (weights t))
    linarith only [hMul, hWeight]
  · rw [ite_eq_right hG]
    have h11 : t.primeFactorsList.length = 11 := by
      unfold goodFactors at hG
      omega
    have hWeight : (6 : ℝ) ≤ (weights t : ℝ) := by exact_mod_cast hBad t ht h11
    have hMu : moebius t = -1 := by
      rw [moebius_apply_of_squarefree hs, cardFactors_apply, h11]
      norm_num
    rw [show (moebius t : ℝ) = -1 from by exact_mod_cast hMu]
    linarith only [hWeight]

theorem six_clipped_lower (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 6 ≤ incidenceCount X t)
    (hSign : -(5 : ℝ) * (A.card : ℝ) ≤ clippedIncidence X A) :
    (A.card : ℝ) / 12 ≤ ((A.filter goodFactors).card : ℝ) := by
  have hBound := signed_six (weights := fun t => min 6 (incidenceCount X t)) (upper := 6) hA
    (fun t ht h11 => le_min le_rfl (hHit t ht h11)) (fun t _ _ => min_le_left ..)
  change 6 * (A.card : ℝ) + clippedIncidence X A ≤ _ at hBound
  norm_num at hBound
  linarith only [hBound, hSign]

theorem half_incidence {X t : ℕ} (ht : 0 < t)
    (hSmall : ∀ d ∈ t.divisors.filter (divisorBand X), d ^ 2 < t) :
    2 * incidenceCount X t ≤ t.divisors.card := by
  let B := t.divisors.filter (divisorBand X)
  let C := B.image (fun d => t / d)
  have hDvd {d : ℕ} (hd : d ∈ B) : d ∣ t :=
    (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hSub : C ⊆ t.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hDvd hs), ht.ne'⟩
  have hDis : Disjoint B C := by
    apply disjoint_left.mpr
    intro d hd hCd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hCd
    have hMul := Nat.mul_div_cancel' (hDvd hs)
    have hDd := hSmall (t / s) hd
    have hSs := hSmall s hs
    rcases le_total (t / s) s with h | h
    · have hLe : s * (t / s) ≤ s ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left s h
      rw [hMul] at hLe
      exact (not_lt_of_ge hLe) hSs
    · have hLe : s * (t / s) ≤ (t / s) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul_right (t / s) h
      rw [hMul] at hLe
      exact (not_lt_of_ge hLe) hDd
  have hCard : C.card = B.card :=
    card_image_of_injOn (fun _ hx _ hy h =>
      by_contra fun hne => Chen39RepeatedLongDivisor.distinct_complements ht (hDvd hx) (hDvd hy) hne h)
  have hUnion := card_le_card (union_subset (filter_subset (divisorBand X) _) hSub)
  rw [card_union_of_disjoint hDis, hCard] at hUnion
  change 2 * B.card ≤ _
  omega

theorem six_plain_lower (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 6 ≤ incidenceCount X t)
    (hSize : ∀ t ∈ A, ∀ d ∈ t.divisors.filter (divisorBand X), d ^ 2 < t)
    (hSign : -(5 : ℝ) * (A.card : ℝ) ≤ signedIncidence X A) :
    (A.card : ℝ) / 518 ≤ ((A.filter goodFactors).card : ℝ) := by
  have hGood (t : ℕ) (ht : t ∈ A) (h : goodFactors t) : incidenceCount X t ≤ 512 := by
    have hSq := (hA t ht).1
    have hDiv := half_incidence (Nat.pos_of_ne_zero hSq.ne_zero) (hSize t ht)
    rw [card_divisors_eq_pow_omega hSq] at hDiv
    change 2 * incidenceCount X t ≤ 2 ^ t.primeFactorsList.length at hDiv
    have hUpper : 2 ^ t.primeFactorsList.length ≤ 1024 := Nat.pow_le_pow_right (by decide) h
    omega
  have h := signed_six hA hHit hGood
  change 6 * (A.card : ℝ) + signedIncidence X A ≤ _ at h
  norm_num at h
  linarith only [h, hSign]

def postP10Rights (a b X Z : ℕ) : Finset ℕ :=
  (postRights a b X Z).filter fun q => goodFactors (q + 6)

theorem post_p10_subset (a b X Z : ℕ) : postP10Rights a b X Z ⊆ p10Rights a b X Z := by
  intro q hq
  obtain ⟨hP, hK⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_filter.mp hP).1, hK⟩

theorem post_p10_stock_card (a b X n Z : ℕ) :
    ((postStock a b X n Z).filter goodFactors).card =
      (roughFiber X n Z (postP10Rights a b X Z)).card := by
  have hEq : (postStock a b X n Z).filter goodFactors =
      (roughFiber X n Z (postP10Rights a b X Z)).image (fun q => q + 6) := by
    ext t
    constructor
    · intro ht
      obtain ⟨htA, hG⟩ := mem_filter.mp ht
      obtain ⟨q, hq, rfl⟩ := mem_image.mp htA
      obtain ⟨hP, hLeft⟩ := mem_filter.mp hq
      exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hP, hG⟩, hLeft⟩, rfl⟩
    · intro ht
      obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
      obtain ⟨hP, hLeft⟩ := mem_filter.mp hq
      obtain ⟨hR, hG⟩ := mem_filter.mp hP
      exact mem_filter.mpr ⟨mem_image.mpr ⟨q, mem_filter.mpr ⟨hR, hLeft⟩, rfl⟩, hG⟩
  rw [hEq, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

theorem post_plain_p10_count {a b X n Z : ℕ} (hGeometry : SixGeometry) (hX : 49 ≤ X)
    (hScale : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ))
    (hSign : -(5 : ℝ) * ((postStock a b X n Z).card : ℝ) ≤ signedIncidence X (postStock a b X n Z)) :
    ((postStock a b X n Z).card : ℝ) / 518 ≤
      ((roughFiber X n Z (postP10Rights a b X Z)).card : ℝ) := by
  rw [← post_p10_stock_card]
  exact six_plain_lower X _ (fun _ ht => post_stock_sq ht)
    (fun _ ht h11 => post_stock_hits hGeometry hX hScale ht h11)
    (fun _ ht _ hd => post_band_small hX hScale ht hd) hSign

theorem conditional_p10_relative {a b : ℕ} {targets : ℕ → Finset ℕ} (hGeometry : SixGeometry)
    (hSupply : RelativeRoughSupply certifiedEta targets (postRights a b))
    (hSign : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let A := postStock a b X n (powerFloor X certifiedEta)
      (-(5 : ℝ) * (A.card : ℝ)) ≤ clippedIncidence X A) :
    RelativeRoughSupply certifiedEta targets (postP10Rights a b) := by
  obtain ⟨u, hu, hSupply⟩ := hSupply
  have hScale := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  refine ⟨u / 12, by positivity, ?_⟩
  filter_upwards [hSupply, hSign, hScale, eventually_ge_atTop (49 : ℕ)] with X hS hI hPow hX
  intro n hn Z
  let A := postStock a b X n Z
  have hHits : ∀ t ∈ A, t.primeFactorsList.length = 11 → 6 ≤ incidenceCount X t :=
    fun _ ht h11 => post_stock_hits hGeometry hX hPow ht h11
  have hNew := six_clipped_lower X A (fun _ ht => post_stock_sq ht) hHits (hI n hn)
  have hCount : (A.card : ℝ) / 12 ≤ ((roughFiber X n Z (postP10Rights a b X Z)).card : ℝ) := by
    rw [← post_p10_stock_card]
    exact hNew
  have hOld : u * (X : ℝ) * density (rightRoots n) Z ≤ (A.card : ℝ) := by
    rw [show A.card = (roughFiber X n Z (postRights a b X Z)).card from post_stock_card a b X n Z]
    exact hS n hn
  calc
    _ = (u * (X : ℝ) * density (rightRoots n) Z) / 12 := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right hOld (by norm_num)).trans hCount

theorem conditional_p10_true_both {a b : ℕ} {targets : ℕ → Finset ℕ} (hGeometry : SixGeometry)
    (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hSupply : RelativeRoughSupply certifiedEta targets (postRights a b))
    (hSign : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let A := postStock a b X n (powerFloor X certifiedEta)
      (-(5 : ℝ) * (A.card : ℝ)) ≤ clippedIncidence X A) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X certifiedEta
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤
              ((chenFiber X n w (postP10Rights a b X Z)).card : ℝ) :=
  true_both_chen_of_shift_supply (K := 10) (by norm_num [certifiedEta]) (by norm_num [certifiedEta])
    hTargets (fun X Z => (post_p10_subset a b X Z).trans (p10_subset_shift a b X Z))
    (conditional_p10_relative hGeometry hSupply hSign)

#print axioms common_budget
#print axioms marginal_budget
#print axioms union_debit
#print axioms common_rough_stock
#print axioms short_post_rough_stock
#print axioms post_stock_hits
#print axioms six_clipped_lower
#print axioms half_incidence
#print axioms six_plain_lower
#print axioms post_plain_p10_count
#print axioms conditional_p10_true_both

end
end Chen39SixDivisorStock
