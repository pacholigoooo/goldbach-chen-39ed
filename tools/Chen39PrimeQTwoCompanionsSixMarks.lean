import Chen39PrimeQTwoCompanions
import Chen39CofactorP2MomentDiscrete

/-! The retained six-mark score on each actual companion. This uses the
same factorial-moment recurrence as the five-mark construction. -/

namespace Chen39PrimeQTwoCompanionsSixMarks

open Finset Chen39PrimeQTwoCompanions
open Chen39CofactorP2MomentDiscrete (logExponent)
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39OneSideP2
open scoped Classical

open private Chen39CofactorP2MomentDiscrete.elementary
  Chen39CofactorP2MomentDiscrete.factorial_elementary_lower from Chen39CofactorP2MomentDiscrete

noncomputable section

private def highFamily {α : Type*} (s : Finset α) (x : α → ℝ) : Finset (Finset α) :=
  (s.powersetCard 6).filter fun A => (2481 / 5000 : ℝ) < ∑ i ∈ A, x i

private theorem excessive_sets_intersect {α : Type*} [DecidableEq α]
    {s A B : Finset α} (x : α → ℝ) (hs : s.card = 16)
    (hMin : ∀ i ∈ s, (19 / 10000 : ℝ) ≤ x i) (hTotal : ∑ i ∈ s, x i ≤ 1)
    (hA : A ∈ highFamily s x) (hB : B ∈ highFamily s x) : ¬Disjoint A B := by
  obtain ⟨hA, hOA⟩ := mem_filter.mp hA
  obtain ⟨hB, hOB⟩ := mem_filter.mp hB
  obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hBs, hBc⟩ := mem_powersetCard.mp hB
  intro hD
  have hU := union_subset hAs hBs
  have hRest : (s \ (A∪B)).card = 4 := by
    rw [card_sdiff_of_subset hU, hs, card_union_of_disjoint hD, hAc, hBc]
  have hR : (4 : ℝ)*(19/10000) ≤ ∑ i ∈ s \ (A∪B), x i := calc
    _ = ∑ _i ∈ s \ (A∪B), (19/10000 : ℝ) := by
      simp only [sum_const, hRest, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ _ := sum_le_sum fun i hi => hMin i (mem_sdiff.mp hi).1
  have hPart := sum_sdiff hU (f := x)
  rw [sum_union hD] at hPart
  linarith only [hR, hPart, hTotal, hOA, hOB]

private theorem excessive_card {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hs : s.card = 16)
    (hMin : ∀ i ∈ s, (19 / 10000 : ℝ) ≤ x i) (hTotal : ∑ i ∈ s, x i ≤ 1) :
    (highFamily s x).card ≤ 3003 := by
  let e : s ≃ Fin 16 := Fintype.equivFinOfCardEq (by simpa using hs)
  let lift (A : Finset α) : Finset (Fin 16) := (A.subtype (· ∈ s)).map e.toEmbedding
  let F := (highFamily s x).image lift
  have hInfo {A : Finset α} (hA : A ∈ highFamily s x) : A ⊆ s ∧ A.card = 6 :=
    mem_powersetCard.mp (mem_filter.mp hA).1
  have hInj : Set.InjOn lift (highFamily s x) := by
    intro A hA B hB he
    have hin := map_injective e.toEmbedding he
    have hOut := congrArg (fun U : Finset s => U.map (Function.Embedding.subtype (· ∈ s))) hin
    simpa only [subtype_map_of_mem (hInfo hA).1, subtype_map_of_mem (hInfo hB).1] using hOut
  have hIntersect : (F : Set (Finset (Fin 16))).Intersecting := by
    intro V hV W hW hDisj
    change V ∈ F at hV
    change W ∈ F at hW
    obtain ⟨A, hAF, rfl⟩ := mem_image.mp hV
    obtain ⟨B, hBF, rfl⟩ := mem_image.mp hW
    have hSub := (disjoint_map e.toEmbedding).mp hDisj
    have hMaps := (disjoint_map (Function.Embedding.subtype (· ∈ s))).mpr hSub
    rw [subtype_map_of_mem (hInfo hAF).1, subtype_map_of_mem (hInfo hBF).1] at hMaps
    exact excessive_sets_intersect x hs hMin hTotal hAF hBF hMaps
  have hSized : (F : Set (Finset (Fin 16))).Sized 6 := by
    intro V hV
    change V ∈ F at hV
    obtain ⟨A, hAF, rfl⟩ := mem_image.mp hV
    obtain ⟨hAs, hAc⟩ := hInfo hAF
    dsimp only [lift]
    rw [card_map, card_subtype, filter_eq_self.mpr hAs, hAc]
  have hEKR := Finset.erdos_ko_rado hIntersect hSized (by decide)
  have hFC : F.card = (highFamily s x).card := card_image_of_injOn hInj
  rw [hFC] at hEKR
  exact hEKR.trans_eq (by decide)

def markWeight (x : ℝ) : ℝ := max 0 (1 - x/(27/125))

private def excessUnit : ℝ := (1 - (2481/5000)/(6*(27/125)))^6

private theorem product_excess_le {α : Type*} (A : Finset α) (x : α → ℝ)
    (hCard : A.card = 6) (hSum : (2481/5000 : ℝ) < ∑ i ∈ A, x i) :
    (∏ i ∈ A, markWeight (x i)) ≤ excessUnit := by
  classical
  have hNonneg (i : α) : 0 ≤ markWeight (x i) := le_max_left _ _
  have hUnit : 0 ≤ excessUnit := by norm_num [excessUnit]
  by_cases hZero : ∃ i ∈ A, (27/125 : ℝ) ≤ x i
  · obtain ⟨i, hi, hxi⟩ := hZero
    have hW : markWeight (x i) = 0 := by
      unfold markWeight
      apply max_eq_left
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 27/125)).mpr
        (show (1 : ℝ)*(27/125) ≤ x i by simpa using hxi)
      linarith only [this]
    rw [prod_eq_zero hi hW]
    exact hUnit
  · have hFormula (i : α) (hi : i ∈ A) : markWeight (x i) = 1 - x i/(27/125) := by
      have hx : x i < 27/125 := lt_of_not_ge (fun h => hZero ⟨i, hi, h⟩)
      unfold markWeight
      exact max_eq_right (sub_nonneg.mpr ((div_le_iff₀ (by norm_num)).mpr (by simpa using hx.le)))
    have hAverage : (∑ i ∈ A, markWeight (x i))/6 ≤ 1 - (2481/5000)/(6*(27/125)) := by
      have hW : (∑ i ∈ A, markWeight (x i)) = 6 - (∑ i ∈ A, x i)/(27/125) := by
        rw [sum_congr rfl hFormula, sum_sub_distrib, ← sum_div, sum_const, hCard]
        norm_num
      rw [hW]
      linarith only [hSum]
    have hGM := Real.geom_mean_le_arith_mean A (fun _ => 1) (fun i => markWeight (x i))
      (fun _ _ => zero_le_one) (by simp [hCard]) (fun i _ => hNonneg i)
    simp only [Real.rpow_one, one_mul, sum_const, hCard, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hGM
    have hP : 0 ≤ ∏ i ∈ A, markWeight (x i) := prod_nonneg fun i _ => hNonneg i
    have hRaised := pow_le_pow_left₀ (Real.rpow_nonneg hP _) (hGM.trans hAverage) 6
    have hPow : ((∏ i ∈ A, markWeight (x i)) ^ (6 : ℝ)⁻¹)^6 =
        ∏ i ∈ A, markWeight (x i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]
      norm_num
    rw [hPow] at hRaised
    exact hRaised

private def retainedOn {α : Type*} (s : Finset α) (x : α → ℝ) : ℝ :=
  ∑ A ∈ (s.powersetCard 6).filter (fun A => (∑ i ∈ A, x i) ≤ 2481/5000),
    ∏ i ∈ A, markWeight (x i)

private def weightTotal : ℝ := 16 - 1/(27/125)

private def weightCap : ℝ := 2141/2160

private def momentLower : ℝ :=
  (∏ i ∈ range 6, (weightTotal-(i : ℝ)*weightCap))/720

private theorem retained_lower {α : Type*} [DecidableEq α]
    (s : Finset α) (x : α → ℝ) (hs : s.card = 16)
    (hMin : ∀ i ∈ s, (19/10000 : ℝ) ≤ x i) (hSum : ∑ i ∈ s, x i ≤ 1) :
    (447 : ℝ) ≤ retainedOn s x := by
  have hW (i : α) (hi : i ∈ s) : 0 ≤ markWeight (x i) ∧ markWeight (x i) ≤ weightCap := by
    refine ⟨le_max_left _ _, max_le (by norm_num [weightCap]) ?_⟩
    have h := div_le_div_of_nonneg_right (hMin i hi) (by norm_num : (0 : ℝ) ≤ 27/125)
    unfold weightCap
    linarith only [h]
  have hWeight : weightTotal ≤ ∑ i ∈ s, markWeight (x i) := calc
    _ ≤ 16 - (∑ i ∈ s, x i)/(27/125) :=
      sub_le_sub_left (div_le_div_of_nonneg_right hSum (by norm_num)) _
    _ = ∑ i ∈ s, (1 - x i/(27/125)) := by
      rw [sum_sub_distrib, ← sum_div, sum_const, hs]
      norm_num
    _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _
  have hRange (i : ℕ) (hi : i < 6) : 0 ≤ weightTotal-(i : ℝ)*weightCap := by
    have h : (i : ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    unfold weightTotal weightCap
    linarith only [h]
  have hFac := Chen39CofactorP2MomentDiscrete.factorial_elementary_lower
    s 6 (fun i => markWeight (x i)) hW hWeight hRange
  have hFull : momentLower ≤ Chen39CofactorP2MomentDiscrete.elementary s 6
      (fun i => markWeight (x i)) := by
    unfold momentLower
    apply (div_le_iff₀ (by norm_num)).mpr
    convert hFac using 1
    norm_num [Nat.factorial]
    ring
  have hExcess : (∑ A ∈ highFamily s x, ∏ i ∈ A, markWeight (x i)) ≤ 3003 * excessUnit := calc
    _ ≤ ∑ _A ∈ highFamily s x, excessUnit := by
      apply sum_le_sum
      intro A hA
      obtain ⟨hA, hLog⟩ := mem_filter.mp hA
      exact product_excess_le A x (mem_powersetCard.mp hA).2 hLog
    _ = ((highFamily s x).card : ℝ) * excessUnit := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (excessive_card s x hs hMin hSum))
      (by norm_num [excessUnit])
  have hPart :
      (∑ A ∈ highFamily s x, ∏ i ∈ A, markWeight (x i)) + retainedOn s x =
        Chen39CofactorP2MomentDiscrete.elementary s 6 (fun i => markWeight (x i)) := by
    simpa only [highFamily, retainedOn, Chen39CofactorP2MomentDiscrete.elementary, not_lt] using
      sum_filter_add_sum_filter_not (s.powersetCard 6)
        (fun A => (2481/5000 : ℝ) < ∑ i ∈ A, x i) (fun A => ∏ i ∈ A, markWeight (x i))
  have hNumeric : (447 : ℝ) + 3003 * excessUnit ≤ momentLower := by
    norm_num [excessUnit, momentLower, weightTotal, weightCap, Finset.prod_range_succ]
  linarith only [hFull, hExcess, hPart, hNumeric]

def retainedSix (X v : ℕ) : ℝ := retainedOn v.primeFactors (logExponent X)

theorem retained_six_nonneg (X v : ℕ) : 0 ≤ retainedSix X v := by
  unfold retainedSix retainedOn
  exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => le_max_left _ _

private theorem exponent_lower {X v r : ℕ} (hX : 1 < X)
    (hClean : Clean (powerFloor X (19/10000)) v) (hr : r ∈ v.primeFactors) :
    (19/10000 : ℝ) ≤ logExponent X r := by
  obtain ⟨hPrime, hDiv, _⟩ := Nat.mem_primeFactors.mp hr
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hxPos : (0 : ℝ) < X := zero_lt_one.trans hx
  have hrPow : (X : ℝ)^(19/10000 : ℝ) ≤ r := by
    by_contra! h
    have hrFloor : r ≤ powerFloor X (19/10000) :=
      (Nat.le_floor_iff (by positivity)).mpr h.le
    exact hClean r (Nat.mem_primesLE.mpr ⟨hrFloor, hPrime⟩) hDiv
  unfold logExponent
  apply (le_div_iff₀ (Real.log_pos hx)).mpr
  simpa only [Real.log_rpow hxPos] using Real.log_le_log (by positivity) hrPow

theorem retained_six_of_many_factors {X v : ℕ} (hX : 1 < X) (hv : v ≤ X)
    (hSF : Squarefree v) (hClean : Clean (powerFloor X (19/10000)) v)
    (hMany : 15 < v.primeFactorsList.length) : (447 : ℝ) ≤ retainedSix X v := by
  have hCard : 16 ≤ v.primeFactors.card := by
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
  refine (retained_lower s (logExponent X) hs
    (fun r hr => exponent_lower hX hClean (hSub hr)) hSum).trans ?_
  unfold retainedSix retainedOn
  apply sum_le_sum_of_subset_of_nonneg
  · intro A hA
    obtain ⟨hA, hLog⟩ := mem_filter.mp hA
    obtain ⟨hAs, hAc⟩ := mem_powersetCard.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hAs.trans hSub, hAc⟩, hLog⟩
  · intro A _ _
    exact prod_nonneg fun _ _ => le_max_left _ _

theorem actual_joint_switch_weight {X t v u : ℕ} (hX : 1 < X)
    (ht : t ≤ X) (hv : v ≤ X) (hu : u ≤ X) (htSF : Squarefree t)
    (hvSF : Squarefree v) (huSF : Squarefree u)
    (hvClean : Clean (powerFloor X (19/10000)) v) (huClean : Clean (powerFloor X (19/10000)) u) :
    (1 : ℝ) - ((cubeMarks X t).card : ℝ)/2 -
        (if SwitchedTriple X t then 1 else 0)/2 - retainedSix X v/447 - retainedSix X u/447 ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 15 ∧
        u.primeFactorsList.length ≤ 15 then 1 else 0) := by
  apply joint_switch_weight ht htSF (div_nonneg (retained_six_nonneg X v) (by norm_num))
    (div_nonneg (retained_six_nonneg X u) (by norm_num))
  · intro hMany
    exact (le_div_iff₀ (by norm_num)).mpr
      (by simpa using retained_six_of_many_factors hX hv hvSF hvClean hMany)
  · intro hMany
    exact (le_div_iff₀ (by norm_num)).mpr
      (by simpa using retained_six_of_many_factors hX hu huSF huClean hMany)

#print axioms excessive_card
#print axioms retained_six_of_many_factors
#print axioms actual_joint_switch_weight

end
end Chen39PrimeQTwoCompanionsSixMarks
