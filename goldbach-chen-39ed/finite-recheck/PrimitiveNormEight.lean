import Mathlib

namespace Chen39PrimitiveNormEight

theorem real_cone_difference (r x y : ℝ) (hr : r^2 = 2) :
    (1+r)^2*(x-r*y) - (x+r*y) = (2+2*r)*(x-2*y) := by
  have h : (1+r)^2 = 3+2*r := by nlinarith
  rw [h]
  calc
    _ = (2+2*r)*(x-2*y) - 2*y*(r^2-2) := by ring
    _ = _ := by rw [hr]; ring

theorem real_cone_cut (r x y : ℝ) (hr : r^2 = 2) (hp : 0 < r) :
    x+r*y < (1+r)^2*(x-r*y) ↔ 2*y < x := by
  have hd := real_cone_difference r x y hr
  have hc : 0 < 2+2*r := by linarith
  constructor
  · intro h
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hn)
    linarith
  · intro h
    have hz := mul_pos hc (sub_pos.mpr h)
    linarith

theorem cube_plus_eight (r : ℤ) : r^3+8=(r+2)*(r^2-2*r+4) := by ring

theorem cube_mod_nine (r : ZMod 9) : r^3=0 ∨ r^3=1 ∨ r^3=-1 := by
  revert r
  decide

theorem no_cubes_gap_six_mod_nine (r s : ZMod 9) : s^3 ≠ r^3+6 := by
  revert r s
  decide

def gaussianSplits (x : Nat) : Bool := x % 4 == 1
def minusEightSplits (x : Nat) : Bool := x % 8 == 1 || x % 8 == 3
def plusEightSplits (x : Nat) : Bool := x % 8 == 1 || x % 8 == 7

theorem selected_character_splits : ∀ j : Fin 4,
    let r := 2*j.val+1
    (if r % 4 == 1 then gaussianSplits r
     else if r % 8 == 3 then minusEightSplits r else plusEightSplits r) = true := by
  decide

theorem joint_inert_root_sums :
    (([1,3,5,7] : List Nat).map (fun r =>
      (if gaussianSplits r then 0 else 1) + (if minusEightSplits r then 0 else 1))) =
      [0,1,1,2] ∧
    (([1,3,5,7] : List Nat).map (fun r =>
      (if gaussianSplits r then 0 else 1) + (if plusEightSplits r then 0 else 1))) =
      [0,2,1,1] := by decide

end Chen39PrimitiveNormEight
