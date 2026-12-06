import Chen39P2ElevenSwitch
import Chen39P2JointOmegaMarks

/-! Switching both rejected companion tails while retaining the same prime cofactor. -/

set_option autoImplicit false

namespace Chen39P2JointOmegaSwitch

open Finset Chen39TripleSwitch Chen39P2ElevenSwitch Chen39CofactorPrimeSieve
open scoped Classical

noncomputable section

def rightClass (n : ℕ) : ℕ := 5 * sevenClass n - 8

def rightLower (X : ℕ) : ℕ := 5 * (X / 6) - 8

def rightUpper (X : ℕ) : ℕ := 5 * (7 * X / 40) - 8

theorem right_class_coprime (n : ℕ) : (rightClass n).Coprime 1050 := by
  unfold rightClass sevenClass
  split <;> decide

theorem right_modEq {u q : ℕ} (n : ℕ) (h : q + 8 = 5 * u) :
    u ≡ sevenClass n [MOD 210] ↔ q ≡ rightClass n [MOD 1050] := by
  have ha : 8 ≤ 5 * sevenClass n := by unfold sevenClass; split <;> decide
  have hq : 5 * u - 8 = q := by omega
  unfold rightClass
  constructor
  · intro hU
    exact hq ▸ (Nat.ModEq.sub_right (by omega : 8 ≤ 5 * u) ha (Nat.ModEq.mul_left' 5 hU))
  · intro hQ
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    have hm := hQ.add_right 8
    rwa [h, Nat.sub_add_cancel ha] at hm

theorem right_window {X u q : ℕ} (hX : 480 ≤ X) (h : q + 8 = 5 * u) :
    u ∈ cofactorWindow X ↔ q ∈ Ioc (rightLower X) (rightUpper X) := by
  simp only [cofactorWindow, mem_Ioc, rightLower, rightUpper]
  omega

theorem right_window_width {X : ℕ} (hX : 480 ≤ X) :
    rightUpper X - rightLower X = 5 * (7 * X / 40 - X / 6) := by
  unfold rightUpper rightLower
  omega

private def shiftSix (l : ℕ) : ZMod l ↪ ZMod l where
  toFun x := x - 6
  inj' := fun a b h => by linear_combination h

def rightRoots (n l : ℕ) : Finset (ZMod l) := (sixRoots n l).map (shiftSix l)

theorem right_roots_translate (n l : ℕ) (q : ZMod l) :
    q ∈ rightRoots n l ↔ q + 6 ∈ sixRoots n l := by
  rw [rightRoots, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    change x - 6 = q at h
    have he : q + 6 = x := by linear_combination -h
    rwa [he]
  · intro hq
    exact ⟨q + 6, hq, by change q + 6 - 6 = q; ring⟩

theorem same_reduced_low_root_count (n l : ℕ) :
    ((rightRoots n l).erase 0).card = (forwardUnitRoots n l).card := by
  have hz : (0 : ZMod l) ∈ rightRoots n l := by
    rw [right_roots_translate]
    simp [sixRoots]
  have h₁ := card_erase_add_one hz
  have h₂ := (shared_small_root_count n l).1
  have h₃ : (rightRoots n l).card = (sixRoots n l).card := by
    simp [rightRoots]
  omega

theorem right_high_roots (l : ℕ) (hl : 8 < l) :
    (-8 : ZMod l) ≠ 0 ∧ (-6 : ZMod l) ≠ 0 ∧ (-2 : ZMod l) ≠ 0 ∧
    (-8 : ZMod l) ≠ -6 ∧ (-8 : ZMod l) ≠ -2 ∧ (-6 : ZMod l) ≠ -2 := by
  have hNZ (k : ℕ) (hk : 0 < k) (hkl : k < l) : (k : ZMod l) ≠ 0 := by
    intro hz
    exact hkl.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k l).mp hz))
  refine ⟨neg_ne_zero.mpr (hNZ 8 (by decide) hl),
    neg_ne_zero.mpr (hNZ 6 (by decide) (by omega)),
    neg_ne_zero.mpr (hNZ 2 (by decide) (by omega)), ?_, ?_, ?_⟩
  · intro he
    have hz : (2 : ZMod l) = 0 := by linear_combination -he
    exact hNZ 2 (by decide) (by omega) hz
  · intro he
    have hz : (6 : ZMod l) = 0 := by linear_combination -he
    exact hNZ 6 (by decide) (by omega) hz
  · intro he
    have hz : (4 : ZMod l) = 0 := by linear_combination -he
    exact hNZ 4 (by decide) (by omega) hz

theorem companion_debit_nonneg (Y K t m : ℕ) : 0 ≤ companionDebit Y K t m := by
  unfold companionDebit
  split_ifs <;> norm_num

/-- Each rejection is paid on the same u. A zero t-mark retains the stronger
actual roughness condition in both reverse costs. -/
theorem joint_three_weight_le_indicator {Z Y Kq Kv t v q : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (ht : t < Z * Y ^ 3) (hSq : Squarefree t)
    (hRough : ∀ r ∈ t.primeFactors, Z ≤ r) :
    chenDebit Y t - companionDebit Y Kv t v - companionDebit Y Kq t q ≤
      if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ Kv ∧
        q.primeFactorsList.length ≤ Kq then 1 else 0 := by
  have hv := joint_weight_le_indicator (K := Kv) (v := v) hZ hZY ht hSq hRough
  have hq := joint_weight_le_indicator (K := Kq) (v := q) hZ hZY ht hSq hRough
  by_cases hGood : q.primeFactorsList.length ≤ Kq
  · simp only [hGood, and_true]
    exact (sub_le_self _ (companion_debit_nonneg ..)).trans hv
  · simp only [hGood, and_false, ite_false] at hq ⊢
    calc
      _ = (chenDebit Y t - companionDebit Y Kq t q) - companionDebit Y Kv t v := by ring
      _ ≤ (chenDebit Y t - companionDebit Y Kq t q) := sub_le_self _ (companion_debit_nonneg ..)
      _ ≤ 0 := hq

theorem companion_debit_halves (Y K t m : ℕ) :
    companionDebit Y K t m =
      (if K < m.primeFactorsList.length then (1 : ℝ) else 0) / 2 +
      (if K < m.primeFactorsList.length ∧ smallCount Y t = 0 then (1 : ℝ) else 0) / 2 := by
  by_cases h₁ : K < m.primeFactorsList.length <;>
    by_cases h₂ : smallCount Y t = 0 <;> norm_num [companionDebit, h₁, h₂]

theorem joint_three_weighted_debits {Z Y Kq Kv : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (U : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ u ∈ U, 0 ≤ a u)
    (ht : ∀ u ∈ U, Chen39P2SwitchDebit.switchValue u < Z * Y ^ 3)
    (hSq : ∀ u ∈ U, Squarefree (Chen39P2SwitchDebit.switchValue u))
    (hRough : ∀ u ∈ U, ∀ r ∈ (Chen39P2SwitchDebit.switchValue u).primeFactors, Z ≤ r) :
    let t := Chen39P2SwitchDebit.switchValue
    let v := companionValue
    let q := rightOf
    (∑ u ∈ U, a u * (chenDebit Y (t u) - companionDebit Y Kv (t u) (v u) -
      companionDebit Y Kq (t u) (q u))) ≤
      ∑ u ∈ U with (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ Kv ∧
        (q u).primeFactorsList.length ≤ Kq, a u := by
  intro t v q
  rw [sum_filter]
  apply sum_le_sum
  intro u hu
  have h : a u * (chenDebit Y (t u) - companionDebit Y Kv (t u) (v u) -
      companionDebit Y Kq (t u) (q u)) ≤ a u *
      (if (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ Kv ∧
        (q u).primeFactorsList.length ≤ Kq then (1 : ℝ) else 0) := mul_le_mul_of_nonneg_left
    (joint_three_weight_le_indicator (Kq := Kq) (Kv := Kv) (v := v u) (q := q u)
      hZ hZY (ht u hu) (hSq u hu) (hRough u hu)) (ha u hu)
  by_cases hGood : (t u).primeFactorsList.length ≤ 2 ∧ (v u).primeFactorsList.length ≤ Kv ∧
      (q u).primeFactorsList.length ≤ Kq
  · rw [ite_eq_left hGood, mul_one] at h
    rwa [ite_eq_left hGood]
  · rw [ite_eq_right hGood, mul_zero] at h
    rwa [ite_eq_right hGood]

/-- Independent finite fallback using the original prime-u row and capped
eleven-fold marks. -/
theorem joint_weight_with_eleven_marks {X Z Y t v q : ℕ} (hX : 1 < X) (hqX : q ≤ X)
    (hSqQ : Squarefree q) (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (ht : t < Z * Y ^ 3) (hSq : Squarefree t)
    (hRough : ∀ r ∈ t.primeFactors, Z ≤ r) :
    chenDebit Y t - companionDebit Y 11 t v - Chen39P2JointOmegaMarks.omegaPenalty X q ≤
      if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 11 ∧
        q.primeFactorsList.length ≤ 32 then 1 else 0 := by
  have hNonneg : 0 ≤ Chen39P2JointOmegaMarks.omegaPenalty X q := by
    unfold Chen39P2JointOmegaMarks.omegaPenalty
    positivity
  have hReject (hBad : ¬ q.primeFactorsList.length ≤ 32) :
      1 ≤ Chen39P2JointOmegaMarks.omegaPenalty X q :=
    Chen39P2JointOmegaMarks.omegaPenalty_of_large_omega hX hqX hSqQ (lt_of_not_ge hBad)
  have h := joint_weight_with_extra_le (K := 11) (v := v)
    (keep := q.primeFactorsList.length ≤ 32) hZ hZY ht hSq hRough hNonneg hReject
  by_cases hGood : t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 11 ∧
      q.primeFactorsList.length ≤ 32
  · rw [ite_eq_left hGood] at h ⊢
    exact h
  · rw [ite_eq_right hGood] at h ⊢
    exact h

end

end Chen39P2JointOmegaSwitch

#print axioms Chen39P2JointOmegaSwitch.right_modEq
#print axioms Chen39P2JointOmegaSwitch.right_window
#print axioms Chen39P2JointOmegaSwitch.same_reduced_low_root_count
#print axioms Chen39P2JointOmegaSwitch.right_high_roots
#print axioms Chen39P2JointOmegaSwitch.joint_three_weighted_debits
#print axioms Chen39P2JointOmegaSwitch.joint_weight_with_eleven_marks
