import Mathlib

/-! Pointwise portion of the coupled Λ₂ moment. The arguments of the
finite differences are the normalized logs of distinct prime factors. -/

namespace CoupledSignedGate

noncomputable def diff (x : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t - f (t - x)

noncomputable def foldDiff : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | x :: xs, f => foldDiff xs (diff x f)

theorem fold_zero (xs : List ℝ) : foldDiff xs (fun _ => 0) = fun _ => 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : diff x (fun _ => 0) = fun _ => 0 := by ext t; simp [diff]
    simpa only [foldDiff, h] using ih

theorem third_zero (x y z : ℝ) :
    diff z (diff y (diff x (fun t => t^2))) = fun _ => 0 := by
  ext t
  simp only [diff]
  ring

theorem on_three (x y z : ℝ) (xs : List ℝ) :
    foldDiff (x::y::z::xs) (fun t => t^2) 1 = 0 := by
  simp only [foldDiff, third_zero, fold_zero]

theorem on_two (x y : ℝ) :
    foldDiff [x,y] (fun t => t^2) 1 = 2*x*y := by
  simp only [foldDiff, diff]
  ring

theorem two_range {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) :
    0 ≤ 2*x*y ∧ 2*x*y ≤ 1/2 := by
  constructor
  · positivity
  · have h : (x+y)^2 = 1 := by rw [hs]; norm_num
    nlinarith [sq_nonneg (x-y)]

theorem one_value : foldDiff [1] (fun t : ℝ => t^2) 1 = 1 := by
  norm_num [foldDiff, diff]

noncomputable def gate (x y : ℝ) : ℝ := 3*x*y-x-y

theorem double_range {x y : ℝ} (hx : 0 ≤ x) (ux : x ≤ 1/2)
    (hy : 0 ≤ y) (uy : y ≤ 1/2) :
    -(1/2 : ℝ) ≤ gate x y ∧ gate x y ≤ 0 := by
  have xx : 0 ≤ 1-2*x := by linarith
  have yy : 0 ≤ 1-2*y := by linarith
  unfold gate
  constructor
  · nlinarith [mul_nonneg xx yy, mul_nonneg hx hy]
  · nlinarith [mul_nonneg hx yy, mul_nonneg hy xx, mul_nonneg hx hy]

theorem false_range {x y : ℝ} (hx : x=1 ∨ (0≤x ∧ x≤1/2))
    (hy : y=1 ∨ (0≤y ∧ y≤1/2)) (hf : ¬ (x=1 ∧ y=1)) :
    -1 ≤ gate x y ∧ gate x y ≤ 0 := by
  rcases hx with rfl | ⟨xl,xu⟩ <;> rcases hy with rfl | ⟨yl,yu⟩
  · exact False.elim (hf ⟨rfl,rfl⟩)
  · unfold gate
    constructor <;> nlinarith
  · unfold gate
    constructor <;> nlinarith
  · obtain ⟨h,hu⟩ := double_range xl xu yl yu
    exact ⟨by linarith,hu⟩

theorem signed_loss {x y weight : ℝ}
    (hx : x=1 ∨ (0≤x ∧ x≤1/2)) (hy : y=1 ∨ (0≤y ∧ y≤1/2))
    (hw : 0 ≤ weight) (hn : x=1 → y=1 → weight=1) :
    let truth : ℝ := if x=1 ∧ y=1 then 1 else 0
    0 ≤ truth - gate x y * weight ∧ truth - gate x y * weight ≤ (1-truth)*weight := by
  classical
  by_cases h : x=1 ∧ y=1
  · obtain ⟨rfl,rfl⟩ := h
    norm_num [gate, hn rfl rfl]
  · have hg := false_range hx hy h
    simp only [ite_eq_right h, zero_sub, sub_zero, one_mul]
    constructor
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hg.2 hw)
    · nlinarith [mul_nonneg (by linarith [hg.1] : 0 ≤ gate x y + 1) hw]

end CoupledSignedGate
