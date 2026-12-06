import Mathlib

namespace Chen39TwoLinearConstants

/-! Rational, outward-rounded rectangles for the weighted two-shift integral. -/

def capUpper (lo hi : ℚ) : ℚ :=
  if 4 ≤ lo then 359/1250 else (1 + (max 0 (min 4 hi - 3))^2/4) / lo

def rectangle (a b : ℚ) (i : ℕ) : ℚ :=
  let step := (b-a)/2048
  let l := a + (i:ℚ)*step
  let h := l+step
  let lo := 62/125-h
  let hi := 62/125-l
  let vL := min (4*(7/500)) (lo/2)
  let vH := min (4*(7/500)) (hi/2)
  step*(1-l/b)/l * capUpper (vL/(7/500)) (vH/(7/500)) *
    capUpper ((lo-vL)/(19/200)) ((hi-vH)/(19/200))

def units (a b : ℚ) (i : ℕ) : ℕ := ⌈rectangle a b i * 1000000000⌉₊

def totalUnits (a b : ℚ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun s i => s + units a b i) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem shift_six_total : totalUnits (19/200) (77/200) 2048 = 71685928 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem shift_two_total : totalUnits (7/500) (1/4) 2048 = 166111930 := by decide +kernel

theorem signed_margin :
    (3/10000 : ℚ) < (359/1250)*(1098/2000-359/1250)
      - (totalUnits (19/200) (77/200) 2048 : ℚ)/1000000000/(4-1/(77/200))
      - (totalUnits (7/500) (1/4) 2048 : ℚ)/1000000000/(11-1/(1/4)) := by
  rw [shift_six_total, shift_two_total]
  norm_num

#print axioms shift_six_total
#print axioms shift_two_total
#print axioms signed_margin

end Chen39TwoLinearConstants
