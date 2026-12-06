import Chen39AsymptoticSieveRows
import Chen39CaiPhysicalPointwise
import ChenSquarefreeOmegaBound

/-! A divisor window detects every surviving eleven-factor point. The
signed incidence estimate is sufficient for P₁₀ on the literal stock. -/

namespace Chen39AsymptoticSieveSign

open Finset Filter ArithmeticFunction Chen39AsymptoticSieveRows Chen39CaiPhysicalPointwise
open Chen39P10ShapeTrims Chen39OddBuchstabCuts Chen39P11QuotientOmega Chen39CofactorChenCore
open Chen39TrueChenShiftTransfer ChenSquareSample ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39FourMoment
open ChenAllResidueRows (stripFive)
open scoped Classical Topology
noncomputable section

open private card_divisors_eq_pow_omega from ChenSquarefreeOmegaBound

def divisorBand (X d : ℕ) : Prop :=
  (X : ℝ) ^ (1 / 7 : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ)

private theorem exponent_lt_of_rpow_lt {X d : ℕ} (hX : 1 < X) (hd : 0 < d) {z : ℝ} :
    z < exponent X d ↔ (X : ℝ) ^ z < (d : ℝ) := by
  have hXp : (0 : ℝ) < X := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  exact (lt_div_iff₀ hLog).trans (Real.rpow_lt_iff_lt_log hXp hd').symm

private theorem exponent_le_of_le_rpow {X d : ℕ} (hX : 1 < X) (hd : 0 < d) {z : ℝ} :
    exponent X d ≤ z ↔ (d : ℝ) ≤ (X : ℝ) ^ z := by
  have hXp : (0 : ℝ) < X := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  exact (div_le_iff₀ hLog).trans (Real.le_rpow_iff_log_le hd' hXp).symm

private theorem exponent_product (X : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r) :
    (∑ r ∈ S, exponent X r) = exponent X (∏ r ∈ S, r) := by
  simp only [exponent, ← sum_div, Nat.cast_prod]
  congr 1
  have hNonzero (r : ℕ) (hr : r ∈ S) : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hS r hr)).ne'
  rw [← Real.log_prod hNonzero]

private theorem subset_sum_crosses {S : Finset ℕ} {z : ℝ} {w : ℕ → ℝ}
    (hz : 0 < z) (hSmall : ∀ r ∈ S, w r ≤ z) (hTotal : z < ∑ r ∈ S, w r) :
    ∃ U ⊆ S, z < (∑ r ∈ U, w r) ∧ (∑ r ∈ U, w r) ≤ 2 * z := by
  induction S using Finset.induction_on with
  | empty => simp at hTotal; linarith only [hz, hTotal]
  | insert r S hr ih =>
    by_cases hRest : z < ∑ s ∈ S, w s
    · obtain ⟨U, hUS, hLow, hHigh⟩ := ih
        (fun s hs => hSmall s (mem_insert_of_mem hs)) hRest
      exact ⟨U, hUS.trans (subset_insert _ _), hLow, hHigh⟩
    · refine ⟨insert r S, subset_rfl, hTotal, ?_⟩
      rw [sum_insert hr]
      linarith only [le_of_not_gt hRest, hSmall r (mem_insert_self ..)]

theorem divisor_band_of_shape {X t : ℕ} (hX : 1 < X) (hSq : Squarefree t)
    (hLo : (X : ℝ) ^ (139 / 140 : ℝ) < (t : ℝ)) (hHi : t < X)
    (hMax : ∀ r ∈ t.primeFactors, exponent X r ≤ 17 / 20)
    (hPair : ∀ r ∈ t.primeFactors, ∀ s ∈ t.primeFactors, r ≠ s →
      1 / 3 < exponent X r → 1 / 3 < exponent X s → exponent X r + exponent X s ≤ 21 / 25) :
    ∃ d ∈ t.divisors, divisorBand X d := by
  let P := t.primeFactors
  have hPos (r : ℕ) (hr : r ∈ P) : 0 < r := (Nat.prime_of_mem_primeFactors hr).pos
  by_cases hPoint : ∃ r ∈ P, divisorBand X r
  · obtain ⟨r, hr, hBand⟩ := hPoint
    exact ⟨r, Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hr, hSq.ne_zero⟩, hBand⟩
  let S := P.filter (fun r => exponent X r ≤ 1 / 7)
  let L := P.filter (fun r => 1 / 3 < exponent X r)
  have hSep : Disjoint S L := disjoint_left.mpr fun r hr ht => by
    have hS := (mem_filter.mp hr).2
    have hL := (mem_filter.mp ht).2
    linarith only [hS, hL]
  have hJoin : S ∪ L = P := by
    ext r
    simp only [S, L, mem_union, mem_filter]
    constructor
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    · intro hr
      by_cases hs : exponent X r ≤ 1 / 7
      · exact Or.inl ⟨hr, hs⟩
      · refine Or.inr ⟨hr, lt_of_not_ge fun hu => hPoint ⟨r, hr, ?_⟩⟩
        exact ⟨(exponent_lt_of_rpow_lt hX (hPos r hr)).mp (lt_of_not_ge hs),
          (exponent_le_of_le_rpow hX (hPos r hr)).mp hu⟩
  have hExp : (∑ r ∈ P, exponent X r) = exponent X t := by
    rw [exponent_product X P hPos]
    rw [show (∏ r ∈ P, r) = t from Nat.prod_primeFactors_of_squarefree hSq]
  have hUpper : (∑ r ∈ P, exponent X r) < 1 := by
    rw [hExp]
    have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
    apply (div_lt_iff₀ hLog).mpr
    rw [one_mul]
    exact Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hSq.ne_zero) (by exact_mod_cast hHi)
  have hLower : (139 / 140 : ℝ) < ∑ r ∈ P, exponent X r := by
    rw [hExp]
    exact (exponent_lt_of_rpow_lt hX (Nat.pos_of_ne_zero hSq.ne_zero)).mpr hLo
  have hSplit : (∑ r ∈ P, exponent X r) = (∑ r ∈ S, exponent X r) + ∑ r ∈ L, exponent X r := by
    rw [← hJoin, sum_union hSep]
  have hS0 : 0 ≤ ∑ r ∈ S, exponent X r := by
    apply sum_nonneg
    intro r hr
    have hr1 := (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).one_lt
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hr1.le)) (Real.log_nonneg (by exact_mod_cast hX.le))
  have hLCard : L.card ≤ 2 := by
    by_contra! hLarge
    have hSum := sum_lt_sum_of_nonempty (f := fun _ : ℕ => (1 / 3 : ℝ))
      (card_pos.mp (by omega : 0 < L.card)) (fun r hr => (mem_filter.mp hr).2)
    simp only [sum_const, nsmul_eq_mul] at hSum
    have hThree : (3 : ℝ) ≤ L.card := by exact_mod_cast (show 3 ≤ L.card by omega)
    linarith only [hUpper, hSplit, hSum, hThree, hS0]
  have hLMax : (∑ r ∈ L, exponent X r) ≤ 17 / 20 := by
    interval_cases hC : L.card
    · rw [card_eq_zero.mp hC, sum_empty]; norm_num
    · obtain ⟨r, hEq⟩ := card_eq_one.mp hC
      have hr : r ∈ L := by rw [hEq]; simp
      rw [hEq, sum_singleton]
      exact hMax r (mem_filter.mp hr).1
    · obtain ⟨r, s, hrs, hEq⟩ := card_eq_two.mp hC
      have hr : r ∈ L := by rw [hEq]; simp
      have hs : s ∈ L := by rw [hEq]; simp
      rw [hEq, sum_pair hrs]
      exact (hPair r (mem_filter.mp hr).1 s (mem_filter.mp hs).1 hrs
        (mem_filter.mp hr).2 (mem_filter.mp hs).2).trans (by norm_num)
  have hSTotal : (1 / 7 : ℝ) < ∑ r ∈ S, exponent X r := by
    linarith only [hLower, hSplit, hLMax]
  obtain ⟨U, hUS, hLow, hHigh⟩ := subset_sum_crosses (w := exponent X)
    (by norm_num : 0 < (1 / 7 : ℝ)) (fun r hr => (mem_filter.mp hr).2) hSTotal
  have hUP : U ⊆ P := hUS.trans (filter_subset ..)
  have hUProd := exponent_product X U (fun r hr => hPos r (hUP hr))
  have hUPos : 0 < ∏ r ∈ U, r := prod_pos fun r hr => hPos r (hUP hr)
  have hDiv : (∏ r ∈ U, r) ∣ t :=
    (Finset.prod_dvd_prod_of_subset _ _ id hUP).trans
      (Nat.prod_primeFactors_of_squarefree hSq).dvd
  refine ⟨∏ r ∈ U, r, Nat.mem_divisors.mpr ⟨hDiv, hSq.ne_zero⟩, ?_, ?_⟩
  · exact (exponent_lt_of_rpow_lt hX hUPos).mp (hUProd ▸ hLow)
  · exact (exponent_le_of_le_rpow hX hUPos).mp ((hUProd ▸ hHigh).trans (by norm_num))

private theorem capped_of_narrow {a b X Z q : ℕ} (hq : q ∈ narrowRights a b X Z) :
    q ∈ cappedP11Rights a 127 X Z := by
  have hFinal := (mem_filter.mp hq).1
  have hTrim := (mem_filter.mp hFinal).1
  have hWheel := (mem_filter.mp hTrim).1
  exact (mem_filter.mp hWheel).1

private theorem right_data {a b X Z q : ℕ} (hq : q ∈ narrowRights a b X Z) :
    q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧ Squarefree (q + 6) ∧ (q + 6).primeFactorsList.length ≤ 11 := by
  have hBase := capped_of_narrow hq
  have hR := capped_rights_subset a 127 X Z hBase
  have hs := (mem_filter.mp hBase).2.2.2.2
  have hSq : Squarefree (q + 6) := hs.squarefree_of_dvd (by
    unfold Chen39OneSidedSquarefree.rightProduct
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _))
  exact ⟨(mem_filter.mp hR).2.1, hSq, (mem_filter.mp hR).2.2.2.2.1⟩

theorem literal_eleven_hits_band {a b X Z q : ℕ} (hX : 49 ≤ X)
    (hq : q ∈ narrowRights a b X Z) (h11 : (q + 6).primeFactorsList.length = 11)
    (hLo : (X : ℝ) ^ (139 / 140 : ℝ) < ((q + 6 : ℕ) : ℝ)) :
    ∃ d ∈ (q + 6).divisors, divisorBand X d := by
  have hX' : 1 < X := by omega
  obtain ⟨hFinal, hRemoved⟩ := mem_filter.mp hq
  have hMaxCut := (mem_filter.mp hFinal).2
  obtain ⟨hWindow, hSq, _⟩ := right_data hq
  have hU := (mem_Ioc.mp hWindow).2
  refine divisor_band_of_shape hX' hSq hLo (by omega) ?_ ?_
  · intro r hr
    exact (exponent_le_of_le_rpow hX' (Nat.prime_of_mem_primeFactors hr).pos).mpr
      (le_of_not_gt fun h => hMaxCut (Or.inr ⟨h11, r, hr, h⟩))
  · intro r hr s hs hne hRbig hSbig
    have hrp := (Nat.prime_of_mem_primeFactors hr).pos
    have hsp := (Nat.prime_of_mem_primeFactors hs).pos
    have hrBig : r ∈ largeFactors X (q + 6) (33 / 100) :=
      mem_filter.mpr ⟨hr, (exponent_lt_of_rpow_lt hX' hrp).mp ((by norm_num : (33 / 100 : ℝ) < 1 / 3).trans hRbig)⟩
    have hsBig : s ∈ largeFactors X (q + 6) (33 / 100) :=
      mem_filter.mpr ⟨hs, (exponent_lt_of_rpow_lt hX' hsp).mp ((by norm_num : (33 / 100 : ℝ) < 1 / 3).trans hSbig)⟩
    have hB : (r : ℝ) * (s : ℝ) ≤ (X : ℝ) ^ (21 / 25 : ℝ) :=
      le_of_not_gt fun h => hRemoved (Or.inr (Or.inl ⟨h11, Or.inr (Or.inl ⟨r, hrBig, s, hsBig, hne, h⟩)⟩))
    have he := (exponent_le_of_le_rpow hX' (Nat.mul_pos hrp hsp)).mpr (by simpa using hB)
    have hProd : exponent X (r * s) = exponent X r + exponent X s := by
      simp [exponent, Real.log_mul (Nat.cast_pos.mpr hrp).ne' (Nat.cast_pos.mpr hsp).ne', add_div]
    exact hProd ▸ he

def incidenceCount (X t : ℕ) : ℕ := (t.divisors.filter (divisorBand X)).card

def signedIncidence (X : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ t ∈ A, (moebius t : ℝ) * (incidenceCount X t : ℝ)

theorem signed_incidence_controls_eleven (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → ∃ d ∈ t.divisors, divisorBand X d) :
    (A.card : ℝ) + signedIncidence X A ≤
      1025 * ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by
  unfold signedIncidence
  rw [show (A.card : ℝ) = ∑ _t ∈ A, (1 : ℝ) by simp, ← sum_add_distrib]
  have hCount : (∑ _t ∈ A.filter (fun t => t.primeFactorsList.length ≤ 10), (1 : ℝ)) =
      ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by simp
  rw [← hCount, mul_sum, sum_filter]
  apply sum_le_sum
  intro t ht
  obtain ⟨hs, hK⟩ := hA t ht
  by_cases hGood : t.primeFactorsList.length ≤ 10
  · rw [ite_eq_left hGood]
    have hInc : incidenceCount X t ≤ 1024 := calc
      _ ≤ t.divisors.card := card_filter_le _ _
      _ = 2 ^ t.primeFactorsList.length := card_divisors_eq_pow_omega hs
      _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hGood
    have hMu : (moebius t : ℝ) ≤ 1 := by
      have hh : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := t)
      exact (le_abs_self _).trans hh
    have hInc' : (incidenceCount X t : ℝ) ≤ 1024 := by exact_mod_cast hInc
    have hUp := mul_le_mul_of_nonneg_right hMu (Nat.cast_nonneg (α := ℝ) (incidenceCount X t))
    linarith only [hUp, hInc']
  · rw [ite_eq_right hGood]
    have h11 : t.primeFactorsList.length = 11 := by omega
    obtain ⟨d, hd, hBand⟩ := hHit t ht h11
    have hInc : 1 ≤ incidenceCount X t := card_pos.mpr ⟨d, mem_filter.mpr ⟨hd, hBand⟩⟩
    have hMu : moebius t = -1 := by
      rw [moebius_apply_of_squarefree hs, cardFactors_apply, h11]
      norm_num
    have hInc' : (1 : ℝ) ≤ incidenceCount X t := by exact_mod_cast hInc
    rw [show (moebius t : ℝ) = -1 from by exact_mod_cast hMu]
    linarith only [hInc']

def p10Rights (a b X Z : ℕ) : Finset ℕ :=
  (narrowRights a b X Z).filter fun q => (q + 6).primeFactorsList.length ≤ 10

theorem p10_subset_shift (a b X Z : ℕ) : p10Rights a b X Z ⊆ shiftRights 10 X Z := by
  intro q hq
  obtain ⟨hqR, hK⟩ := mem_filter.mp hq
  obtain ⟨hBlock, hWin, hClass, hChen, _, h₀, h₂, h₆, hg⟩ :=
    mem_filter.mp (narrower_subset_shift a b X Z hqR)
  exact mem_filter.mpr ⟨hBlock, hWin, hClass, hChen, hK, h₀, h₂, h₆, hg⟩

theorem p10_same_q {a b X n Z w q : ℕ} (hq : q ∈ chenFiber X n w (p10Rights a b X Z)) :
    let p := n - q
    p + q = n ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧
      IsChen p ∧ IsChen q ∧ q % 6 = 5 ∧ (q + 6).primeFactorsList.length ≤ 10 ∧
      (stripFive (q + 8)).primeFactorsList.length ≤ 127 ∧
      Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
      X ≤ (q + 2).minFac ^ 13 ∧ X ≤ (q + 6).minFac ^ 200 ∧ ¬ 25 ∣ q + 8 := by
  obtain ⟨hAdd, hLeftWin, _, hLeft, hRight, hRightWin, hSix, hTen, _, h25, _⟩ :=
    same_q_membership (chen_fiber_mono (p10_subset_shift a b X Z) hq)
  have hCap : p10Rights a b X Z ⊆ cappedP11Rights a 127 X Z :=
    fun _ hr => capped_of_narrow (mem_filter.mp hr).1
  obtain ⟨_, _, _, h13, h200, _, h127, hSq⟩ := same_q_cutoffs_of_mem (chen_fiber_mono hCap hq)
  exact ⟨hAdd, hLeftWin, hRightWin, hLeft, hRight, hSix, hTen, h127, hSq, h13, h200, h25⟩

theorem signed_stock_controls_p10 {a b X n Z : ℕ} (hX : 49 ≤ X)
    (hScale : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 140 : ℝ)) :
    ((shiftStock a b X n Z).card : ℝ) + signedIncidence X (shiftStock a b X n Z) ≤
      1025 * ((roughFiber X n Z (p10Rights a b X Z)).card : ℝ) := by
  let A := shiftStock a b X n Z
  have hK (t : ℕ) (ht : t ∈ A) : Squarefree t ∧ t.primeFactorsList.length ≤ 11 := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    exact (right_data (mem_filter.mp hq).1).2
  have hHit (t : ℕ) (ht : t ∈ A) (h11 : t.primeFactorsList.length = 11) :
      ∃ d ∈ t.divisors, divisorBand X d := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    have hqR := (mem_filter.mp hq).1
    have hLo := (mem_Ioc.mp (right_data hqR).1).1
    have hXpos : 0 < (X : ℝ) := by positivity
    have hPow : (X : ℝ) ^ (139 / 140 : ℝ) ≤ (X : ℝ) / 2 := calc
      _ = (X : ℝ) / (X : ℝ) ^ (1 / 140 : ℝ) := by
        rw [show (139 / 140 : ℝ) = 1 - 1 / 140 from by norm_num,
          Real.rpow_sub hXpos, Real.rpow_one]
      _ ≤ _ := div_le_div_of_nonneg_left hXpos.le (by norm_num) hScale
    have hHalf : (X : ℝ) / 2 < ((q + 6 : ℕ) : ℝ) :=
      (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (show X < (q + 6) * 2 by omega))
    exact literal_eleven_hits_band hX hqR h11 (hPow.trans_lt hHalf)
  have hEq : (A.filter (fun t => t.primeFactorsList.length ≤ 10)).card =
      (roughFiber X n Z (p10Rights a b X Z)).card := by
    have hSets : A.filter (fun t => t.primeFactorsList.length ≤ 10) =
        (roughFiber X n Z (p10Rights a b X Z)).image (fun q => q + 6) := by
      ext t
      constructor
      · intro ht
        obtain ⟨htA, hGood⟩ := mem_filter.mp ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp htA
        obtain ⟨hR, hLocal⟩ := mem_filter.mp hq
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_filter.mpr ⟨hR, hGood⟩, hLocal⟩, rfl⟩
      · intro ht
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        obtain ⟨hq10, hLocal⟩ := mem_filter.mp hq
        obtain ⟨hR, hGood⟩ := mem_filter.mp hq10
        exact mem_filter.mpr ⟨mem_image.mpr ⟨q, mem_filter.mpr ⟨hR, hLocal⟩, rfl⟩, hGood⟩
    rw [hSets, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  have hBound := signed_incidence_controls_eleven X A hK hHit
  rw [hEq] at hBound
  exact hBound

theorem p10_relative_supply_of_sign {a b : ℕ} {targets : ℕ → Finset ℕ}
    (hSupply : RelativeRoughSupply certifiedEta targets (narrowRights a b))
    (hSign : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let A := shiftStock a b X n (powerFloor X certifiedEta)
      (-(A.card : ℝ) / 2) ≤ signedIncidence X A) :
    RelativeRoughSupply certifiedEta targets (p10Rights a b) := by
  obtain ⟨c, hc, hSupply⟩ := hSupply
  have hScale := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 140)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  refine ⟨c / 2050, by positivity, ?_⟩
  filter_upwards [hSupply, hSign, hScale, eventually_ge_atTop (49 : ℕ)] with X hS hSign hScale hX
  intro n hn Z
  have hBand := signed_stock_controls_p10 (a := a) (b := b) (n := n) (Z := Z) hX hScale
  have hSigned := hSign n hn
  have hStock : c * (X : ℝ) * density (rightRoots n) Z ≤ (shiftStock a b X n Z).card := by
    rw [shift_stock_card]
    exact hS n hn
  calc
    _ = (c * (X : ℝ) * density (rightRoots n) Z) / 2050 := by ring
    _ ≤ _ := by linarith only [hBand, hSigned, hStock]

theorem p10_true_both_chen_of_sign {a b : ℕ} {targets : ℕ → Finset ℕ}
    (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hSupply : RelativeRoughSupply certifiedEta targets (narrowRights a b))
    (hSign : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let A := shiftStock a b X n (powerFloor X certifiedEta)
      (-(A.card : ℝ) / 2) ≤ signedIncidence X A) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X certifiedEta
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤
              ((chenFiber X n w (p10Rights a b X Z)).card : ℝ) :=
  true_both_chen_of_shift_supply (by norm_num [certifiedEta]) (by norm_num [certifiedEta])
    hTargets (p10_subset_shift a b) (p10_relative_supply_of_sign hSupply hSign)

#print axioms divisor_band_of_shape
#print axioms literal_eleven_hits_band
#print axioms signed_incidence_controls_eleven
#print axioms p10_same_q
#print axioms signed_stock_controls_p10
#print axioms p10_relative_supply_of_sign
#print axioms p10_true_both_chen_of_sign

end
end Chen39AsymptoticSieveSign
