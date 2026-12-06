import Chen39TripleSwitchSeven
import Chen39TrueChenShiftTransfer
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-! Fixed-five wheel alignment and simultaneous right-factor count tests. -/

namespace Chen39SamePointMomentAudit

open Finset
open scoped Classical
open Chen39TripleSwitch (sevenClass)
open Chen39TrueChenShiftTransfer (rightWheel)

def fixedFiveRightWheel (n : ℕ) : ℕ := 5 * sevenClass n - 8

/-- The two existing choices of the physical CRT lane agree in just one
of the seven target classes on either hard five class. -/
theorem selected_wheels_agree_iff {n : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) :
    fixedFiveRightWheel n = rightWheel n ↔ n % 7 = 2 := by
  unfold fixedFiveRightWheel sevenClass rightWheel
  have h7 : n % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize h : n % 7 = j at *
  interval_cases j <;> simp [hn]

theorem selected_cofactor_right_mod {n u : ℕ} (hu : 2 ≤ u)
    (hclass : u % 210 = sevenClass n) : (5 * u - 8) % 1050 = fixedFiveRightWheel n := by
  unfold fixedFiveRightWheel sevenClass at *
  by_cases hn : n % 7 = 0 ∨ n % 7 = 2
  · simp only [ite_eq_left hn] at hclass ⊢
    omega
  · simp only [ite_eq_right hn] at hclass ⊢
    omega

theorem selected_overlap_requires_two {n u q : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4)
    (hu : 2 ≤ u) (hclass : u % 210 = sevenClass n) (hq : q = 5 * u - 8)
    (hrow : q % 1050 = rightWheel n) : n % 7 = 2 := by
  have h := selected_cofactor_right_mod hu hclass
  rw [← hq, hrow] at h
  exact (selected_wheels_agree_iff hn).mp h.symm

/-- Only the first two cofactor positions can fall below the prime-q window. -/
theorem cofactor_in_prime_q_window {X u : ℕ} (hlo : X / 6 + 2 < u) (hhi : u ≤ 7 * X / 40) :
    5 * u - 8 ∈ Ioc (5 * X / 6) (7 * X / 8) := by
  apply mem_Ioc.mpr
  constructor <;> omega

/-- At the upper end the inverse image can extend by just two cofactor positions. -/
theorem prime_q_window_inverse_bounds {X q u : ℕ} (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8))
    (he : q + 8 = 5 * u) : X / 6 < u ∧ u ≤ 7 * X / 40 + 2 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hq
  constructor <;> omega

theorem double_five_on_hard_sixteen {n q : ℕ} (hn : n % 5 = 1) (hqn : q ≤ n) (hq : q % 5 = 3) :
    5 ∣ q + 2 ∧ 5 ∣ n - q + 2 ∧ ¬5 ∣ q + 6 ∧ ¬5 ∣ q + 8 := by
  have hleft : (n - q + 2) % 5 = 0 := by omega
  have hright : (q + 2) % 5 = 0 := by omega
  refine ⟨Nat.dvd_of_mod_eq_zero hright, Nat.dvd_of_mod_eq_zero hleft, ?_, ?_⟩
  · intro h
    have hzero := Nat.mod_eq_zero_of_dvd h
    omega
  · intro h
    have hzero := Nat.mod_eq_zero_of_dvd h
    omega

theorem finite_aligned_four :
    let X : ℕ := 760
    let n : ℕ := 1234
    let u : ℕ := 131
    let q : ℕ := 647
    let p : ℕ := 587
    n ∈ Icc (X + X / 2 + 1) (2 * X) ∧ n % 30 = 4 ∧ n % 7 = 2 ∧
      u ∈ Ioc (X / 6) (7 * X / 40) ∧ q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧
      u % 210 = sevenClass n ∧ q % 1050 = rightWheel n ∧ q = 5 * u - 8 ∧ p + q = n ∧
      u.Prime ∧ q.Prime ∧ (q + 6).Prime ∧ p.Prime ∧
      p + 2 = 19 * 31 ∧ q + 2 = 11 * 59 ∧ q + 8 = 5 * u ∧
      Nat.Prime 19 ∧ Nat.Prime 31 ∧ Nat.Prime 11 ∧ Nat.Prime 59 ∧ Nat.Prime 5 := by
  norm_num [mem_Icc, mem_Ioc, sevenClass, rightWheel]

theorem finite_aligned_sixteen :
    let X : ℕ := 4413
    let n : ℕ := 6736
    let u : ℕ := 761
    let q : ℕ := 3797
    let p : ℕ := 2939
    n ∈ Icc (X + X / 2 + 1) (2 * X) ∧ n % 30 = 16 ∧ n % 7 = 2 ∧
      u ∈ Ioc (X / 6) (7 * X / 40) ∧ q ∈ Ioc (5 * X / 6) (7 * X / 8) ∧
      u % 210 = sevenClass n ∧ q % 1050 = rightWheel n ∧ q = 5 * u - 8 ∧ p + q = n ∧
      u.Prime ∧ q.Prime ∧ (q + 6).Prime ∧ p.Prime ∧
      p + 2 = 17 * 173 ∧ q + 2 = 29 * 131 ∧ q + 8 = 5 * u ∧
      Nat.Prime 17 ∧ Nat.Prime 173 ∧ Nat.Prime 29 ∧ Nat.Prime 131 ∧ Nat.Prime 5 := by
  norm_num [mem_Icc, mem_Ioc, sevenClass, rightWheel]

noncomputable section

/-- Positive weighted binomial moments of two integer-valued factor-count statistics. -/
def mixedMoment {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → ℕ) (i j : ℕ) : ℝ :=
  ∑ x ∈ S, w x * ((a x).choose i : ℝ) * ((b x).choose j : ℝ)

private theorem two_three_point (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 2) :
    (if a = 0 ∧ b ≤ 1 then (1 : ℝ) else 0) =
      1 - (a : ℝ) - (b.choose 2 : ℝ) + (a : ℝ) * (b.choose 2 : ℝ) := by
  interval_cases a <;> interval_cases b <;> norm_num [Nat.choose]

/-- For a two-factor cap on the first form and a three-factor cap on the
second, this is the exact same-point test. Here the statistics count the
number of prime factors minus one. -/
theorem two_three_overlap_exact {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → ℕ)
    (ha : ∀ x ∈ S, a x ≤ 1) (hb : ∀ x ∈ S, b x ≤ 2) :
    (∑ x ∈ S, w x * (if a x = 0 ∧ b x ≤ 1 then 1 else 0)) =
      mixedMoment S w a b 0 0 - mixedMoment S w a b 1 0 - mixedMoment S w a b 0 2 +
      mixedMoment S w a b 1 2 := by
  simp only [mixedMoment, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [two_three_point _ _ (ha x hx) (hb x hx)]
  ring

private theorem cast_choose_three (n : ℕ) (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  change (n.descFactorial 3 : ℝ) = ((Nat.factorial 3 * n.choose 3 : ℕ) : ℝ) at h
  rw [Nat.descFactorial_succ n 2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
    Nat.cast_two, Nat.cast_descFactorial_two] at h
  norm_num [Nat.factorial_succ] at h
  nlinarith only [h]

private theorem first_brackets (a : ℕ) :
    1 - (a : ℝ) + (a.choose 2 : ℝ) - (a.choose 3 : ℝ) ≤ (if a = 0 then 1 else 0) ∧
      (if a = 0 then (1 : ℝ) else 0) ≤ 1 - (a : ℝ) + (a.choose 2 : ℝ) := by
  by_cases ha : 3 ≤ a
  · have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
    have h₂ : 0 ≤ ((a : ℝ) - 1) * ((a : ℝ) - 2) := mul_nonneg (by linarith) (by linarith)
    have h₃ : 0 ≤ (((a : ℝ) - 1) * ((a : ℝ) - 2)) * ((a : ℝ) - 3) :=
      mul_nonneg h₂ (by linarith)
    rw [ite_eq_right (by omega : a ≠ 0), Nat.cast_choose_two, cast_choose_three a (by omega)]
    constructor <;> nlinarith only [h₂, h₃]
  · interval_cases a <;> norm_num [Nat.choose]

private theorem second_brackets (b : ℕ) :
    1 - (b.choose 2 : ℝ) ≤ (if b ≤ 1 then 1 else 0) ∧
      (if b ≤ 1 then (1 : ℝ) else 0) ≤ 1 - (b.choose 2 : ℝ) + 2 * (b.choose 3 : ℝ) := by
  by_cases hb : 3 ≤ b
  · have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
    have h₂ : 0 ≤ ((b : ℝ) - 2) * ((b : ℝ) + 1) := mul_nonneg (by linarith) (by linarith)
    have h₃ : 0 ≤ (((b : ℝ) - 2) * ((b : ℝ) - 3)) * (2 * (b : ℝ) + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    rw [ite_eq_right (by omega : ¬ b ≤ 1), Nat.cast_choose_two, cast_choose_three b (by omega)]
    constructor <;> nlinarith only [h₂, h₃]
  · interval_cases b <;> norm_num [Nat.choose]

private theorem product_bracket {l₁ u₁ l₂ u₂ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : l₁ ≤ x) (h₂ : l₂ ≤ y) (h₃ : x ≤ u₁) (h₄ : y ≤ u₂) :
    l₁ * u₂ + u₁ * l₂ - u₁ * u₂ ≤ x * y := by
  have hL := mul_le_mul_of_nonneg_right h₁ (hy.trans h₄)
  have hR := mul_le_mul_of_nonneg_left h₂ (hx.trans h₃)
  have hP := mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₄)
  nlinarith only [hL, hR, hP]

theorem degree_six_pointwise_minorant (a b : ℕ) :
    (1 - (a : ℝ) + (a.choose 2 : ℝ)) * (1 - (b.choose 2 : ℝ)) -
      (a.choose 3 : ℝ) * (1 - (b.choose 2 : ℝ) + 2 * (b.choose 3 : ℝ)) ≤
        (if a = 0 ∧ b ≤ 1 then 1 else 0) := by
  have ha := first_brackets a
  have hb := second_brackets b
  have hx : 0 ≤ (if a = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hy : 0 ≤ (if b ≤ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have h := product_bracket hx hy ha.1 hb.1 ha.2 hb.2
  have hProduct : (if a = 0 then (1 : ℝ) else 0) * (if b ≤ 1 then 1 else 0) =
      (if a = 0 ∧ b ≤ 1 then 1 else 0) := by
    by_cases ha : a = 0 <;> by_cases hb : b ≤ 1 <;> simp [ha, hb]
  rw [hProduct] at h
  convert h using 1
  ring

theorem degree_six_moment_lower {ι : Type*} (S : Finset ι) (w : ι → ℝ) (a b : ι → ℕ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    mixedMoment S w a b 0 0 - mixedMoment S w a b 1 0 + mixedMoment S w a b 2 0 -
      mixedMoment S w a b 3 0 - mixedMoment S w a b 0 2 + mixedMoment S w a b 1 2 -
      mixedMoment S w a b 2 2 + mixedMoment S w a b 3 2 - 2 * mixedMoment S w a b 3 3 ≤
        ∑ x ∈ S, w x * (if a x = 0 ∧ b x ≤ 1 then 1 else 0) := by
  calc
    _ = ∑ x ∈ S, w x *
        ((1 - (a x : ℝ) + ((a x).choose 2 : ℝ)) * (1 - ((b x).choose 2 : ℝ)) -
          ((a x).choose 3 : ℝ) * (1 - ((b x).choose 2 : ℝ) + 2 * ((b x).choose 3 : ℝ))) := by
      simp only [mixedMoment, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one,
        Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ _ := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (degree_six_pointwise_minorant (a x) (b x)) (hw x hx)

/-- Centering two prime indicator variables makes the missing signed
correction explicit on the common physical carrier. -/
theorem centered_product_mass {ι : Type*} (S : Finset ι) (w p q : ι → ℝ) (a b : ℝ) :
    (∑ x ∈ S, w x * ((p x - a) * (q x - b))) =
      (∑ x ∈ S, w x * (p x * q x)) - b * (∑ x ∈ S, w x * p x) -
        a * (∑ x ∈ S, w x * q x) + (a * b) * ∑ x ∈ S, w x := by
  simp only [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  ring

end

/-- The two tables assign the tensor binomial weights to opposite alternating cells. -/
def alternatingMass (even : Bool) (a j : ℕ) : ℕ :=
  if decide ((a + j) % 2 = 0) = even then (4 : ℕ).choose a * (4 : ℕ).choose j else 0

def gridMoment (even : Bool) (i j : ℕ) : ℕ :=
  ∑ a ∈ range 5, ∑ b ∈ range 5, alternatingMass even a b * a.choose i * (2 * b).choose j

def gridGood (even : Bool) : ℕ :=
  ∑ a ∈ range 5, ∑ b ∈ range 5, if a = 0 ∧ 2 * b ≤ 1 then alternatingMass even a b else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem numeric_mixed_moment_agreement :
    ∀ i j : Fin 8, (i : ℕ) + (j : ℕ) ≤ 7 → gridMoment true i j = gridMoment false i j := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem numeric_identical_marginals :
    (∀ a : Fin 5, (∑ j ∈ range 5, alternatingMass true a j) =
      ∑ j ∈ range 5, alternatingMass false a j) ∧
    (∀ j : Fin 5, (∑ a ∈ range 5, alternatingMass true a j) =
      ∑ a ∈ range 5, alternatingMass false a j) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem numeric_mass_and_good :
    gridMoment true 0 0 = 128 ∧ gridMoment false 0 0 = 128 ∧ gridGood true = 1 ∧ gridGood false = 0 := by
  decide +kernel

#print axioms selected_overlap_requires_two
#print axioms finite_aligned_four
#print axioms finite_aligned_sixteen
#print axioms two_three_overlap_exact
#print axioms degree_six_pointwise_minorant
#print axioms degree_six_moment_lower
#print axioms centered_product_mass
#print axioms numeric_mixed_moment_agreement
#print axioms numeric_identical_marginals
#print axioms numeric_mass_and_good

end Chen39SamePointMomentAudit
