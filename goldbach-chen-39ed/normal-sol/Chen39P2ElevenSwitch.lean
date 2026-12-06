import Chen39P2SwitchDebit
import Chen39CofactorP2Moment

/-! The second, whole-companion debit uses the same true prime-cofactor point. -/

set_option autoImplicit false

namespace Chen39P2ElevenSwitch

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open Chen39CofactorPrimeSieve Chen39CofactorChenCore
open Chen39CofactorParityP2 Chen39DHRSevenTransfer ChenNearRightProductSquarefree
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open QuantRowsToJoint39OneSideP2 Chen39TripleSwitch
open scoped Classical Topology

noncomputable section

def companionValue (u : ℕ) : ℕ := 5 * u - 6

def companionClass (n : ℕ) : ℕ := 5 * sevenClass n - 6

def companionLower (X : ℕ) : ℕ := 5 * (X / 6) - 6

def companionUpper (X : ℕ) : ℕ := 5 * (7 * X / 40) - 6

theorem companion_class_coprime (n : ℕ) : (companionClass n).Coprime 1050 := by
  unfold companionClass sevenClass
  split <;> decide

theorem companion_modEq {u v : ℕ} (n : ℕ) (h : v + 6 = 5 * u) :
    u ≡ sevenClass n [MOD 210] ↔ v ≡ companionClass n [MOD 1050] := by
  have ha : 6 ≤ 5 * sevenClass n := by unfold sevenClass; split <;> decide
  have hv : 5 * u - 6 = v := by omega
  unfold companionClass
  constructor
  · intro hU
    exact hv ▸ (Nat.ModEq.sub_right (by omega : 6 ≤ 5 * u) ha (Nat.ModEq.mul_left' 5 hU))
  · intro hV
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    have hm := hV.add_right 6
    rwa [h, Nat.sub_add_cancel ha] at hm

theorem companion_window {X u v : ℕ} (hX : 480 ≤ X) (h : v + 6 = 5 * u) :
    u ∈ cofactorWindow X ↔ v ∈ Ioc (companionLower X) (companionUpper X) := by
  simp only [cofactorWindow, mem_Ioc, companionLower, companionUpper]
  omega

theorem companion_window_width {X : ℕ} (hX : 480 ≤ X) :
    companionUpper X - companionLower X = 5 * (7 * X / 40 - X / 6) := by
  unfold companionUpper companionLower
  omega

theorem companion_is_same_point {X u : ℕ} (hX : 480 ≤ X) (hu : u ∈ cofactorWindow X) :
    companionValue u = rightOf u + 2 ∧
      companionValue u + 4 = Chen39P2SwitchDebit.switchValue u ∧
      companionValue u + 6 = 5 * u := by
  have h := (mem_Ioc.mp hu).1
  unfold companionValue rightOf Chen39P2SwitchDebit.switchValue at *
  omega

/-- The reversed \(v\) sum retains the weight and all predicates of the same point. -/
theorem companion_sum_exact {X : ℕ} (hX : 480 ≤ X) (n : ℕ) (keep : ℕ → Prop)
    (weight : ℕ → ℝ) :
    (∑ u ∈ (cofactorWindow X).filter
        (fun u => u % 210 = sevenClass n ∧ keep (companionValue u)), weight u) =
      ∑ v ∈ (Ioc (companionLower X) (companionUpper X)).filter
        (fun v => v % 1050 = companionClass n ∧ keep v), weight ((v + 6) / 5) := by
  have ha : sevenClass n < 210 := by
    unfold sevenClass
    split <;> decide
  have hb : companionClass n < 1050 := by
    unfold companionClass sevenClass
    split <;> decide
  have hmod {u v : ℕ} (h : v + 6 = 5 * u) :
      u % 210 = sevenClass n ↔ v % 1050 = companionClass n := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using companion_modEq n h
  have hDiv (v : ℕ) (hv : v % 1050 = companionClass n) : 5 ∣ v + 6 := by
    have hm : v ≡ companionClass n [MOD 1050] := by
      change v % 1050 = companionClass n % 1050
      rwa [Nat.mod_eq_of_lt hb]
    have h5 := hm.of_dvd (show 5 ∣ 1050 by decide)
    change v % 5 = companionClass n % 5 at h5
    have h4 : companionClass n % 5 = 4 := by
      unfold companionClass sevenClass
      split <;> decide
    rw [h4] at h5
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hBack (v : ℕ) (hv : v % 1050 = companionClass n) :
      v + 6 = 5 * ((v + 6) / 5) :=
    (Nat.mul_div_cancel' (hDiv v hv)).symm
  apply Finset.sum_nbij' companionValue (fun v => (v + 6) / 5)
  · intro u hu
    obtain ⟨huW, huM, huKeep⟩ := mem_filter.mp hu
    have hf := (companion_is_same_point hX huW).2.2
    exact mem_filter.mpr ⟨(companion_window hX hf).mp huW, (hmod hf).mp huM, huKeep⟩
  · intro v hv
    obtain ⟨hvW, hvM, hvKeep⟩ := mem_filter.mp hv
    have hEq := hBack v hvM
    have hFwd : companionValue ((v + 6) / 5) = v := by
      unfold companionValue
      omega
    exact mem_filter.mpr
      ⟨(companion_window hX hEq).mpr hvW, (hmod hEq).mpr hvM, hFwd.symm ▸ hvKeep⟩
  · intro u hu
    have he := (companion_is_same_point hX (mem_filter.mp hu).1).2.2
    omega
  · intro v hv
    have he := hBack v (mem_filter.mp hv).2.1
    unfold companionValue
    omega
  · intro u hu
    have he := (companion_is_same_point hX (mem_filter.mp hu).1).2.2
    have hinv : (companionValue u + 6) / 5 = u := by omega
    rw [hinv]

private def shiftFour (l : ℕ) : ZMod l ↪ ZMod l where
  toFun x := x - 4
  inj' := fun a b h => by linear_combination h

def companionRoots (n l : ℕ) : Finset (ZMod l) := (sixRoots n l).map (shiftFour l)

theorem companion_roots_translate (n l : ℕ) (v : ZMod l) :
    v ∈ companionRoots n l ↔ v + 4 ∈ sixRoots n l := by
  rw [companionRoots, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    change x - 4 = v at h
    have he : v + 4 = x := by linear_combination -h
    rwa [he]
  · intro hv
    exact ⟨v + 4, hv, by change v + 4 - 4 = v; ring⟩

theorem same_reduced_low_root_count (n l : ℕ) :
    ((companionRoots n l).erase 0).card = (forwardUnitRoots n l).card := by
  have hz : (0 : ZMod l) ∈ companionRoots n l := by
    rw [companion_roots_translate]
    simp [sixRoots]
  have h₁ := card_erase_add_one hz
  have h₂ := (shared_small_root_count n l).1
  have h₃ : (companionRoots n l).card = (sixRoots n l).card := by
    simp [companionRoots]
  omega

theorem companion_high_roots (l : ℕ) (hl : 7 < l) :
    (-6 : ZMod l) ≠ 0 ∧ (-4 : ZMod l) ≠ 0 ∧ (-6 : ZMod l) ≠ -4 := by
  have hNZ (k : ℕ) (hk : 0 < k) (hkl : k < l) : (k : ZMod l) ≠ 0 := by
    intro hz
    exact hkl.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k l).mp hz))
  refine ⟨neg_ne_zero.mpr (hNZ 6 (by decide) (by omega)),
    neg_ne_zero.mpr (hNZ 4 (by decide) (by omega)), ?_⟩
  intro he
  have hz : (2 : ZMod l) = 0 := by linear_combination -he
  exact hNZ 2 (by decide) (by omega) hz

theorem no_mark_iff {Y t : ℕ} :
    smallCount Y t = 0 ↔ ∀ p ∈ t.primeFactors, Y ≤ p := by
  simp [smallCount, filter_eq_empty_iff]

def companionDebit (Y K t v : ℕ) : ℝ :=
  if K < v.primeFactorsList.length then
    if smallCount Y t = 0 then 1 else 1 / 2
  else 0

private theorem chen_le_tail_share (Y t : ℕ) :
    chenDebit Y t ≤ if smallCount Y t = 0 then 1 else 1 / 2 := by
  by_cases h : smallCount Y t = 0
  · rw [ite_eq_left h]
    have h₀ : 0 ≤ (smallCount Y t : ℝ) := Nat.cast_nonneg _
    unfold chenDebit
    split_ifs <;> linarith
  · rw [ite_eq_right h]
    have h₁ : 1 ≤ (smallCount Y t : ℝ) := by
      exact_mod_cast (show 1 ≤ smallCount Y t by omega)
    unfold chenDebit
    split_ifs <;> linarith

/-- The second rejection costs only half on any point carrying a true mark on t. -/
theorem joint_weight_le_indicator {Z Y K t v : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (ht : t < Z * Y ^ 3) (hSq : Squarefree t)
    (hRough : ∀ p ∈ t.primeFactors, Z ≤ p) :
    chenDebit Y t - companionDebit Y K t v ≤
      if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ K then 1 else 0 := by
  by_cases hV : K < v.primeFactorsList.length
  · simp only [companionDebit, ite_eq_left hV, not_le.mpr hV, and_false, ite_false]
    exact sub_nonpos.mpr (chen_le_tail_share Y t)
  · simpa only [companionDebit, ite_eq_right hV, not_lt.mp hV, and_true, sub_zero] using
      (chenDebit_le_p2 hZ hZY ht hSq hRough)

theorem joint_weight_with_extra_le {Z Y K t v : ℕ} {keep : Prop} {extra : ℝ}
    (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (ht : t < Z * Y ^ 3) (hSq : Squarefree t)
    (hRough : ∀ p ∈ t.primeFactors, Z ≤ p) (hExtra : 0 ≤ extra) (hReject : ¬ keep → 1 ≤ extra) :
    chenDebit Y t - companionDebit Y K t v - extra ≤
      if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ K ∧ keep then 1 else 0 := by
  have h := joint_weight_le_indicator (K := K) (v := v) hZ hZY ht hSq hRough
  by_cases hk : keep
  · simpa only [hk, and_true] using (sub_le_self _ hExtra).trans h
  · have hCap : (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ K
        then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    simpa only [hk, and_false, ite_false] using sub_nonpos.mpr ((h.trans hCap).trans (hReject hk))

/-- Both inverse tail counts can be charged on the actual forward carrier. -/
theorem joint_weighted_debits {Z Y K : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (U : Finset ℕ) (weight : ℕ → ℝ) (hWeight : ∀ u ∈ U, 0 ≤ weight u)
    (ht : ∀ u ∈ U, Chen39P2SwitchDebit.switchValue u < Z * Y ^ 3)
    (hSq : ∀ u ∈ U, Squarefree (Chen39P2SwitchDebit.switchValue u))
    (hRough : ∀ u ∈ U, ∀ p ∈ (Chen39P2SwitchDebit.switchValue u).primeFactors, Z ≤ p) :
    let t := Chen39P2SwitchDebit.switchValue
    let v := companionValue
    (∑ u ∈ U, weight u * chenDebit Y (t u)) -
      (∑ u ∈ U with K < (v u).primeFactorsList.length, weight u) / 2 -
      (∑ u ∈ U with K < (v u).primeFactorsList.length ∧ smallCount Y (t u) = 0, weight u) / 2 ≤
      ∑ u ∈ U with (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ K, weight u := by
  intro t v
  have hEach (u : ℕ) (hu : u ∈ U) :
      weight u * (chenDebit Y (t u) - companionDebit Y K (t u) (v u)) ≤
        if (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ K
          then weight u else 0 := by
    have h := mul_le_mul_of_nonneg_left
      (joint_weight_le_indicator (K := K) (v := v u) hZ hZY (ht u hu) (hSq u hu) (hRough u hu))
      (hWeight u hu)
    change _ ≤ weight u * (if (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ K
      then (1 : ℝ) else 0) at h
    by_cases hu' : (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ K
    · simpa only [ite_eq_left hu', mul_one] using h
    · simpa only [ite_eq_right hu', mul_zero] using h
  have hDebitEq (u : ℕ) :
      weight u * (chenDebit Y (t u) - companionDebit Y K (t u) (v u)) =
        weight u * chenDebit Y (t u) -
          (if K < (v u).primeFactorsList.length then weight u else 0) / 2 -
          (if K < (v u).primeFactorsList.length ∧ smallCount Y (t u) = 0 then weight u else 0) / 2 := by
    by_cases hB : K < (v u).primeFactorsList.length <;>
      by_cases hM : smallCount Y (t u) = 0 <;> simp [companionDebit, hB, hM] <;> ring
  have h := sum_le_sum hEach
  simp_rw [hDebitEq] at h
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div] at h
  simpa only [← sum_filter] using h

/-- A further right-end condition is frozen before doing the left Chen transfer. -/
def rightSupport (K : ℕ) (keep : ℕ → ℕ → Prop) (X Z : ℕ) : Finset ℕ :=
  (p2Right X Z).filter fun q =>
    Clean (powerFloor X (9 / 100)) (q + 6) ∧
    Clean (powerFloor X (9 / 2000)) (q + 2) ∧
    (q + 2).primeFactorsList.length ≤ K ∧ keep X q

def Supply (κ : ℝ) (K : ℕ) (keep : ℕ → ℕ → Prop) : Prop :=
  RelativeRoughSupply κ hardTargets (rightSupport K keep)

theorem true_left_of_supply {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {K : ℕ} {keep : ℕ → ℕ → Prop} (hSupply : Supply κ K keep) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ)^6 ≤
              ((squarefreeFiber X T w (rightSupport K keep X Z)).card : ℝ) := by
  have hSub (X Z : ℕ) : rightSupport K keep X Z ⊆ cofactorRight X Z :=
    (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨Q, _, c, ρ, hQ, _, hc, hρ, hρ₁, hEv⟩ := squarefree_transfer hκ hκ₁
    (fun X Z q hq => (mem_filter.mp (hSub X Z hq)).1)
    (fun X Z _ _ hw hq => right_clean_of_cofactor hw (hSub X Z hq))
    (fun X Z _ hq => (mem_filter.mp (hSub X Z hq)).2.2.2.2.2.1) hSupply
  refine ⟨Q, c, ρ, hQ, hc, hρ, hρ₁, ?_⟩
  filter_upwards [hEv] with X hData
  obtain ⟨_, _, E, hE, hW⟩ := hData
  exact ⟨E, hE, fun T hT hTE => (hW T hT hTE).2.1⟩

theorem witness_shape {K X T Z w q : ℕ} {keep : ℕ → ℕ → Prop}
    (hq : q ∈ squarefreeFiber X T w (rightSupport K keep X Z)) :
    let p := T - q
    p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
    IsChen p ∧ Clean w p ∧ Clean w (p + 2) ∧ Clean Z q ∧
    (∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u) ∧
    Squarefree (fullProduct T q) ∧
    Clean (powerFloor X (9 / 100)) (q + 6) ∧ Clean (powerFloor X (9 / 2000)) (q + 2) ∧
    (q + 6).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ K ∧ keep X q := by
  obtain ⟨hqChen, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqF, hqT, hp, hChen, hp₀, hp₂⟩ := mem_filter.mp hqChen
  obtain ⟨hqP2, htClean, hvClean, hvCap, hKeep⟩ := mem_filter.mp hqF
  obtain ⟨hqBase, htCap⟩ := mem_filter.mp hqP2
  obtain ⟨hqW, hqClean, _, _, _, _, hCofactor⟩ := mem_filter.mp hqBase
  exact ⟨Nat.sub_add_cancel hqT, hp, hqW, hChen, hp₀, hp₂, hqClean,
    hCofactor, hSF, htClean, hvClean, htCap, hvCap, hKeep⟩

end

end Chen39P2ElevenSwitch

#print axioms Chen39P2ElevenSwitch.companion_modEq
#print axioms Chen39P2ElevenSwitch.companion_window
#print axioms Chen39P2ElevenSwitch.companion_sum_exact
#print axioms Chen39P2ElevenSwitch.same_reduced_low_root_count
#print axioms Chen39P2ElevenSwitch.joint_weighted_debits
#print axioms Chen39P2ElevenSwitch.joint_weight_with_extra_le
#print axioms Chen39P2ElevenSwitch.true_left_of_supply
#print axioms Chen39P2ElevenSwitch.witness_shape
