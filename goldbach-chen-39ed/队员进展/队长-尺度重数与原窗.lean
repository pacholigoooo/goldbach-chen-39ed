import Mathlib

namespace Chen39ScaleWindows

def rightWindow (t n : ℕ) : Prop := t + t / 2 < n ∧ n ≤ 2 * t

def leftWindow (t n : ℕ) : Prop := t ≤ n ∧ n ≤ t + t / 2

theorem scale_interval (k t : ℕ) :
    rightWindow t (6 * k + 4) ↔ 3 * k + 2 ≤ t ∧ t ≤ 4 * k + 2 := by
  unfold rightWindow
  omega

theorem scale_multiplicity (k : ℕ) :
    (Finset.Icc (3 * k + 2) (4 * k + 2)).card = k + 1 := by
  rw [Nat.card_Icc]
  omega

theorem right_in_left (X n : ℕ) (h : rightWindow X n) :
    leftWindow (X + X / 2 + 1) n := by
  unfold rightWindow at h
  unfold leftWindow
  omega

theorem dyadic_three_right (X n : ℕ) (hX : 40 ≤ X) (hn : X ≤ n ∧ n ≤ 2 * X) :
    rightWindow ((5 * X + 7) / 8) n ∨ rightWindow ((3 * X + 3) / 4) n ∨
      rightWindow X n := by
  unfold rightWindow
  omega

theorem overlapping_scales (X n t : ℕ) (hn : rightWindow X n)
    (ht : rightWindow t n) :
    3 * X / 4 ≤ t ∧ t ≤ 4 * X / 3 := by
  unfold rightWindow at hn ht
  omega

end Chen39ScaleWindows
