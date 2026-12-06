import Chen39CofactorP2Moment
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! The finite five-mark lower bound on the actual squarefree prime factors.
The proof uses a factorial-moment lower bound in place of optimizing the
distribution of the individual weights. -/

namespace Chen39CofactorP2MomentDiscrete

open Finset Chen39CofactorP2Moment
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39OneSideP2
open scoped Classical

noncomputable section

private def elementary {α : Type*} (s : Finset α) (k : ℕ) (w : α → ℝ) : ℝ :=
  ∑ A ∈ s.powersetCard k, ∏ i ∈ A, w i

private theorem elementary_recursion {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (w : α → ℝ) :
    (∑ A ∈ s.powersetCard k, ∑ i ∈ s \ A, w i * ∏ j ∈ A, w j) =
      (k + 1 : ℝ) * elementary s (k + 1) w := by
  unfold elementary
  calc
    _ = ∑ A ∈ s.powersetCard (k + 1), ∑ _i ∈ A, ∏ j ∈ A, w j := by
      rw [Finset.sum_sigma' (s.powersetCard k) (fun A => s \ A)
          (fun A i => w i * ∏ j ∈ A, w j),
        Finset.sum_sigma' (s.powersetCard (k + 1)) (fun A => A)
          (fun A _i => ∏ j ∈ A, w j)]
      refine Finset.sum_nbij' (fun a => ⟨insert a.2 a.1, a.2⟩)
        (fun a => ⟨a.1.erase a.2, a.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨A, i⟩ h
        obtain ⟨hA, hi⟩ := mem_sigma.mp h
        obtain ⟨hAs, hAk⟩ := mem_powersetCard.mp hA
        obtain ⟨his, hiA⟩ := mem_sdiff.mp hi
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset his hAs,
          by rw [card_insert_of_notMem hiA, hAk]⟩, mem_insert_self _ _⟩
      · rintro ⟨A, i⟩ h
        obtain ⟨hA, hi⟩ := mem_sigma.mp h
        obtain ⟨hAs, hAk⟩ := mem_powersetCard.mp hA
        exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hAs,
          by rw [card_erase_of_mem hi, hAk, Nat.add_sub_cancel]⟩,
          mem_sdiff.mpr ⟨hAs hi, notMem_erase _ _⟩⟩
      · rintro ⟨A, i⟩ h
        have hi := (mem_sdiff.mp (mem_sigma.mp h).2).2
        simp [erase_insert hi]
      · rintro ⟨A, i⟩ h
        simp [insert_erase (mem_sigma.mp h).2]
      · rintro ⟨A, i⟩ h
        rw [prod_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
    _ = _ := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hA).2, Nat.cast_add, Nat.cast_one]

private theorem elementary_step {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (w : α → ℝ) {S M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ M) (hS : S ≤ ∑ i ∈ s, w i) :
    (S - (k : ℝ) * M) * elementary s k w ≤ (k + 1 : ℝ) * elementary s (k + 1) w := by
  rw [← elementary_recursion]
  unfold elementary
  rw [mul_sum]
  apply sum_le_sum
  intro A hA
  obtain ⟨hAs, hAk⟩ := mem_powersetCard.mp hA
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i hi => (hw i (hAs hi)).1)
  have hBound : (∑ i ∈ A, w i) ≤ (k : ℝ) * M := by
    calc
      _ ≤ ∑ _i ∈ A, M := sum_le_sum fun i hi => (hw i (hAs hi)).2
      _ = _ := by rw [sum_const, hAk, nsmul_eq_mul]
  have hSplit := sum_sdiff hAs (f := w)
  linarith only [hS, hBound, hSplit]

private theorem factorial_elementary_lower {α : Type*} [DecidableEq α]
    (s : Finset α) (k : ℕ) (w : α → ℝ) {S M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ M) (hS : S ≤ ∑ i ∈ s, w i)
    (hRange : ∀ i < k, 0 ≤ S - (i : ℝ) * M) :
    (∏ i ∈ range k, (S - (i : ℝ) * M)) ≤ (k.factorial : ℝ) * elementary s k w := by
  induction k with
  | zero => simp [elementary]
  | succ k ih =>
      rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      calc
        _ ≤ ((k.factorial : ℝ) * elementary s k w) * (S - (k : ℝ) * M) :=
          mul_le_mul_of_nonneg_right (ih fun i hi => hRange i (Nat.lt_succ_of_lt hi))
            (hRange k (Nat.lt_succ_self k))
        _ = (k.factorial : ℝ) * ((S - (k : ℝ) * M) * elementary s k w) := by ring
        _ ≤ (k.factorial : ℝ) * ((k + 1 : ℝ) * elementary s (k + 1) w) :=
          mul_le_mul_of_nonneg_left (elementary_step s k w hw hS) (Nat.cast_nonneg _)
        _ = _ := by ring

def excess {α : Type*} (s : Finset α) (x : α → ℝ) : Finset (Finset α) :=
  (s.powersetCard 5).filter fun A => (493 / 1000 : ℝ) < ∑ i ∈ A, x i

theorem excess_card_le {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hs : s.card = 14)
    (hMin : ∀ i ∈ s, (7 / 2000 : ℝ) ≤ x i) (hSum : ∑ i ∈ s, x i ≤ 1) :
    (excess s x).card ≤ 715 := by
  let e : s ≃ Fin 14 := Fintype.equivFinOfCardEq (by simpa using hs)
  let lift (A : Finset α) : Finset (Fin 14) := (A.subtype (· ∈ s)).map e.toEmbedding
  let F := (excess s x).image lift
  have hInfo {A : Finset α} (hA : A ∈ excess s x) :
      (A ⊆ s ∧ A.card = 5) ∧ (493 / 1000 : ℝ) < ∑ i ∈ A, x i := by
    obtain ⟨hA, hLog⟩ := mem_filter.mp hA
    exact ⟨mem_powersetCard.mp hA, hLog⟩
  have hInj : Set.InjOn lift (excess s x) := by
    intro A hA B hB he
    have hin := map_injective e.toEmbedding he
    have hOut := congrArg (fun U : Finset s => U.map (Function.Embedding.subtype (· ∈ s))) hin
    simpa only [subtype_map_of_mem (hInfo hA).1.1, subtype_map_of_mem (hInfo hB).1.1] using hOut
  have hIntersect : (F : Set (Finset (Fin 14))).Intersecting := by
    intro V hV W hW hDisj
    change V ∈ F at hV
    change W ∈ F at hW
    obtain ⟨A, hAF, rfl⟩ := mem_image.mp hV
    obtain ⟨B, hBF, rfl⟩ := mem_image.mp hW
    obtain ⟨⟨hAs, hAc⟩, hAo⟩ := hInfo hAF
    obtain ⟨⟨hBs, hBc⟩, hBo⟩ := hInfo hBF
    have hSub := (disjoint_map e.toEmbedding).mp hDisj
    have hMaps := (disjoint_map (Function.Embedding.subtype (· ∈ s))).mpr hSub
    rw [subtype_map_of_mem hAs, subtype_map_of_mem hBs] at hMaps
    exact over_budget_not_disjoint x hs hAs hBs hAc hBc hMin hSum hAo hBo hMaps
  have hSized : (F : Set (Finset (Fin 14))).Sized 5 := by
    intro V hV
    change V ∈ F at hV
    obtain ⟨A, hAF, rfl⟩ := mem_image.mp hV
    obtain ⟨⟨hAs, hAc⟩, _⟩ := hInfo hAF
    dsimp only [lift]
    rw [card_map, card_subtype, filter_eq_self.mpr hAs, hAc]
  have hEKR := Finset.erdos_ko_rado hIntersect hSized (by decide)
  have hFC : F.card = (excess s x).card := card_image_of_injOn hInj
  rw [hFC] at hEKR
  exact hEKR.trans_eq (by decide)

def markWeight (x : ℝ) : ℝ := max 0 (1 - x / (28 / 125))

private def excessUnit : ℝ := (1 - (493 / 1000) / (5 * (28 / 125))) ^ 5

private theorem excess_prod_le {α : Type*} (A : Finset α) (x : α → ℝ)
    (hCard : A.card = 5) (hSum : (493 / 1000 : ℝ) < ∑ i ∈ A, x i) :
    (∏ i ∈ A, markWeight (x i)) ≤ excessUnit := by
  classical
  have hNonneg (i : α) : 0 ≤ markWeight (x i) := le_max_left _ _
  have hUnit : 0 ≤ excessUnit := by norm_num [excessUnit]
  by_cases hZero : ∃ i ∈ A, (28 / 125 : ℝ) ≤ x i
  · obtain ⟨i, hi, hxi⟩ := hZero
    have hW : markWeight (x i) = 0 := by
      unfold markWeight
      apply max_eq_left
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 28 / 125)).mpr
        (show (1 : ℝ) * (28 / 125) ≤ x i by simpa using hxi)
      linarith only [this]
    rw [prod_eq_zero hi hW]
    exact hUnit
  · have hFormula (i : α) (hi : i ∈ A) : markWeight (x i) = 1 - x i / (28 / 125) := by
      have hx : x i < 28 / 125 := lt_of_not_ge (fun h => hZero ⟨i, hi, h⟩)
      unfold markWeight
      exact max_eq_right (sub_nonneg.mpr ((div_le_iff₀ (by norm_num)).mpr (by simpa using hx.le)))
    have hAverage : (∑ i ∈ A, markWeight (x i)) / 5 ≤ 1 - (493 / 1000) / (5 * (28 / 125)) := by
      have hW : (∑ i ∈ A, markWeight (x i)) = 5 - (∑ i ∈ A, x i) / (28 / 125) := by
        rw [sum_congr rfl hFormula, sum_sub_distrib, ← sum_div, sum_const, hCard]
        norm_num
      rw [hW]
      linarith only [hSum]
    have hGM := Real.geom_mean_le_arith_mean A (fun _ => 1) (fun i => markWeight (x i))
      (fun _ _ => zero_le_one) (by simp [hCard]) (fun i _ => hNonneg i)
    simp only [Real.rpow_one, one_mul, sum_const, hCard, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one] at hGM
    have hP : 0 ≤ ∏ i ∈ A, markWeight (x i) := prod_nonneg fun i _ => hNonneg i
    have hRaised := pow_le_pow_left₀ (Real.rpow_nonneg hP _) (hGM.trans hAverage) 5
    have hPow : ((∏ i ∈ A, markWeight (x i)) ^ (5 : ℝ)⁻¹)^5 =
        ∏ i ∈ A, markWeight (x i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]
      norm_num
    rw [hPow] at hRaised
    exact hRaised

def retainedOn {α : Type*} (s : Finset α) (x : α → ℝ) : ℝ :=
  ∑ A ∈ (s.powersetCard 5).filter (fun A => (∑ i ∈ A, x i) ≤ 493 / 1000),
    ∏ i ∈ A, markWeight (x i)

private def weightTotal : ℝ := 14 - 1 / (28 / 125)

private def weightCap : ℝ := 63 / 64

private def factorialBound : ℝ :=
  (∏ i ∈ range 5, (weightTotal - (i : ℝ) * weightCap)) / 120

/-- A finite lower bound with enough margin for the sieve even without the
sharp optimizer of the five-fold elementary symmetric sum. -/
theorem retained_on_lower {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hs : s.card = 14)
    (hMin : ∀ i ∈ s, (7 / 2000 : ℝ) ≤ x i) (hSum : ∑ i ∈ s, x i ≤ 1) :
    (150 : ℝ) ≤ retainedOn s x := by
  have hW (i : α) (hi : i ∈ s) : 0 ≤ markWeight (x i) ∧ markWeight (x i) ≤ weightCap := by
    refine ⟨le_max_left _ _, max_le (by norm_num [weightCap]) ?_⟩
    have h := div_le_div_of_nonneg_right (hMin i hi) (by norm_num : (0 : ℝ) ≤ 28 / 125)
    unfold weightCap
    linarith only [h]
  have hWeight : weightTotal ≤ ∑ i ∈ s, markWeight (x i) := calc
    _ ≤ 14 - (∑ i ∈ s, x i) / (28 / 125) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hSum (by norm_num)) _
    _ = ∑ i ∈ s, (1 - x i / (28 / 125)) := by
      rw [sum_sub_distrib, ← sum_div, sum_const, hs]
      norm_num
    _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _
  have hRange (i : ℕ) (hi : i < 5) : 0 ≤ weightTotal - (i : ℝ) * weightCap := by
    have h : (i : ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
    unfold weightTotal weightCap
    linarith only [h]
  have hFac := factorial_elementary_lower s 5 (fun i => markWeight (x i)) hW hWeight hRange
  have hFull : factorialBound ≤ elementary s 5 (fun i => markWeight (x i)) := by
    unfold factorialBound
    apply (div_le_iff₀ (by norm_num)).mpr
    convert hFac using 1
    norm_num [Nat.factorial]
    ring
  have hExcess : (∑ A ∈ excess s x, ∏ i ∈ A, markWeight (x i)) ≤ 715 * excessUnit := calc
    _ ≤ ∑ _A ∈ excess s x, excessUnit := by
      apply sum_le_sum
      intro A hA
      obtain ⟨hA, hLog⟩ := mem_filter.mp hA
      exact excess_prod_le A x (mem_powersetCard.mp hA).2 hLog
    _ = ((excess s x).card : ℝ) * excessUnit := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (excess_card_le s x hs hMin hSum))
      (by norm_num [excessUnit])
  have hPart :
      (∑ A ∈ excess s x, ∏ i ∈ A, markWeight (x i)) + retainedOn s x =
        elementary s 5 (fun i => markWeight (x i)) := by
    simpa only [excess, retainedOn, elementary, not_lt] using
      sum_filter_add_sum_filter_not (s.powersetCard 5)
        (fun A => (493 / 1000 : ℝ) < ∑ i ∈ A, x i) (fun A => ∏ i ∈ A, markWeight (x i))
  have hNumeric : (150 : ℝ) + 715 * excessUnit ≤ factorialBound := by
    norm_num [excessUnit, factorialBound, weightTotal, weightCap, Finset.prod_range_succ]
  linarith only [hFull, hExcess, hPart, hNumeric]

def logExponent (X r : ℕ) : ℝ :=
  Real.log (r : ℝ) / Real.log (X : ℝ)

def retainedFive (X v : ℕ) : ℝ :=
  retainedOn v.primeFactors (logExponent X)

theorem retained_five_nonneg (X v : ℕ) : 0 ≤ retainedFive X v := by
  unfold retainedFive retainedOn
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => le_max_left _ _

/-- The logarithmic cutoff selects exactly the divisors below the power
cutoff used for the available distribution level. -/
theorem cutoff_iff_product {X : ℕ} (hX : 1 < X) {A : Finset ℕ}
    (hPrime : ∀ r ∈ A, r.Prime) :
    (∑ r ∈ A, logExponent X r) ≤ (493 / 1000 : ℝ) ↔
      ((∏ r ∈ A, r : ℕ) : ℝ) ≤ (X : ℝ) ^ (493 / 1000 : ℝ) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxPos := zero_lt_one.trans hx
  have hP : 0 < ∏ r ∈ A, r := prod_pos fun r hr => (hPrime r hr).pos
  unfold logExponent
  rw [← sum_div, div_le_iff₀ (Real.log_pos hx),
    ← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (hPrime r hr).ne_zero), ← Nat.cast_prod,
    ← Real.log_rpow hxPos]
  exact Real.log_le_log_iff (by exact_mod_cast hP) (Real.rpow_pos_of_pos hxPos _)

private theorem exponent_lower {X v r : ℕ} (hX : 1 < X)
    (hClean : Clean (powerFloor X (7 / 2000)) v) (hr : r ∈ v.primeFactors) :
    (7 / 2000 : ℝ) ≤ logExponent X r := by
  obtain ⟨hPrime, hDiv, _⟩ := Nat.mem_primeFactors.mp hr
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxPos : (0 : ℝ) < X := zero_lt_one.trans hx
  have hrPow : (X : ℝ) ^ (7 / 2000 : ℝ) ≤ r := by
    by_contra! h
    have hrFloor : r ≤ powerFloor X (7 / 2000) :=
      (Nat.le_floor_iff (by positivity)).mpr h.le
    exact hClean r (Nat.mem_primesLE.mpr ⟨hrFloor, hPrime⟩) hDiv
  unfold logExponent
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  simpa only [Real.log_rpow hxPos] using Real.log_le_log (by positivity) hrPow

/-- If v has at least fourteen distinct prime factors, its actual
truncated five-mark score is at least the denominator used in the sieve. -/
theorem retained_five_of_many_factors {X v : ℕ} (hX : 1 < X) (hv : v ≤ X)
    (hSF : Squarefree v) (hClean : Clean (powerFloor X (7 / 2000)) v)
    (hMany : 13 < v.primeFactorsList.length) : (150 : ℝ) ≤ retainedFive X v := by
  have hCard : 14 ≤ v.primeFactors.card := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hSF.nodup_primeFactorsList]
    omega
  obtain ⟨s, hSub, hs⟩ := exists_subset_card_eq hCard
  have hPrime (r : ℕ) (hr : r ∈ s) : r.Prime := (Nat.mem_primeFactors.mp (hSub hr)).1
  have hSum : ∑ r ∈ s, logExponent X r ≤ 1 := by
    have hDvd : (∏ r ∈ s, r) ∣ v :=
      (prod_dvd_prod_of_subset s v.primeFactors id hSub).trans (Nat.prod_primeFactors_dvd v)
    have hN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hSF.ne_zero) hDvd).trans hv
    have hP : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (hPrime r hr).pos
    have hLog : (∑ r ∈ s, Real.log (r : ℝ)) ≤ Real.log (X : ℝ) := by
      rw [← Real.log_prod (fun r hr => Nat.cast_ne_zero.mpr (hPrime r hr).ne_zero), ← Nat.cast_prod]
      exact Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hN)
    unfold logExponent
    rw [← sum_div, div_le_iff₀ (Real.log_pos (by exact_mod_cast hX))]
    simpa using hLog
  refine (retained_on_lower s (logExponent X) hs
    (fun r hr => exponent_lower hX hClean (hSub hr)) hSum).trans ?_
  unfold retainedFive retainedOn
  apply sum_le_sum_of_subset_of_nonneg
  · intro A hA
    obtain ⟨hA, hLog⟩ := mem_filter.mp hA
    obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hAs.trans hSub, hAc⟩, hLog⟩
  · intro A _ _
    exact prod_nonneg fun _ _ => le_max_left _ _

/-- The concrete signed switch weight only has positive mass at a witness
meeting both factor bounds. The score is on the actual factors of v. -/
theorem actual_switch_weight_le_indicator {X t v : ℕ} (hX : 1 < X)
    (ht : t ≤ X) (hv : v ≤ X) (hTSF : Squarefree t) (hVSF : Squarefree v)
    (hClean : Clean (powerFloor X (7 / 2000)) v) :
    (1 : ℝ) - ((cubeMarks X t).card : ℝ) / 2 -
        (if SwitchedTriple X t then 1 else 0) / 2 - retainedFive X v / 150 ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 13 then 1 else 0) := by
  apply switch_joint_weight_le_indicator ht hTSF
    (div_nonneg (retained_five_nonneg X v) (by norm_num))
  intro hMany
  exact (le_div_iff₀ (by norm_num)).mpr
    (by simpa using retained_five_of_many_factors hX hv hVSF hClean hMany)

#print axioms elementary_recursion
#print axioms factorial_elementary_lower
#print axioms excess_card_le
#print axioms retained_on_lower
#print axioms cutoff_iff_product
#print axioms retained_five_of_many_factors
#print axioms actual_switch_weight_le_indicator

end
end Chen39CofactorP2MomentDiscrete
