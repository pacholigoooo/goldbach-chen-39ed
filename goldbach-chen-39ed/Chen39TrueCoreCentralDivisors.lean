import Mathlib

namespace Chen39TrueCoreCentralDivisors

/-- Successive differences expand into the signed sum over subsets. -/
def differences (steps : List ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  match steps with
  | [] => f t
  | a :: rest => differences rest (fun s => f s - f (s - a)) t

theorem differences_zero (steps : List ℝ) (t : ℝ) :
    differences steps (fun _ => 0) t = 0 := by
  induction steps with
  | nil => rfl
  | cons a rest ih => simpa only [differences, sub_zero] using ih

theorem linear_vanishes (a b : ℝ) (rest : List ℝ) (t : ℝ) :
    differences (a :: b :: rest) (fun s => 1 - s) t = 0 := by
  simp only [differences]
  convert differences_zero rest t using 2
  funext s
  ring

theorem quadratic_vanishes (a b c : ℝ) (rest : List ℝ) (t : ℝ) :
    differences (a :: b :: c :: rest) (fun s => (1 - s)^2) t = 0 := by
  simp only [differences]
  convert differences_zero rest t using 2
  funext s
  ring

theorem complement (a b : ℝ) :
    1 - (1 - a) - (1 - b) = -(1-a-b) := by ring

theorem mixed_split (x y parity : ℝ) :
    (1-x)*(1-y) + parity*(1-(1-x))*(1-(1-y)) =
    (1-x)*(1-y) + parity*x*y := by ring

theorem product_detects {a b : ℝ} {p : Prop} [Decidable p]
    (ht : p → a = 1 ∧ b = 1) (hf : ¬p → a = 0 ∨ b = 0) :
    a * b = if p then 1 else 0 := by
  by_cases h : p
  · simp [h, (ht h).1, (ht h).2]
  · rcases hf h with ha | hb
    · simp [h, ha]
    · simp [h, hb]

theorem three_split_precision {e b₁ b₂ b₃ t : ℝ}
    (h₁ : 1-e ≤ b₁) (h₂ : 1-e ≤ b₂) (h₃ : 1-e ≤ b₃)
    (hs : t = b₁ + b₂ + b₃) (ht : t ≤ 1+2*e) :
    (2 : ℝ)/5 ≤ e := by linarith

theorem three_split_single_exact {e b₁ b₂ b₃ t : ℝ}
    (h₁ : 1-e ≤ b₁) (h₂ : 1-e ≤ b₂) (h₃ : 1-e ≤ b₃)
    (hs : t = b₁ + b₂ + b₃) (ht : t ≤ 1) :
    (2 : ℝ)/3 ≤ e := by linarith

end Chen39TrueCoreCentralDivisors
