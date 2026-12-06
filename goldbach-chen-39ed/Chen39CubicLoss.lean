import Mathlib

namespace Chen39CubicLoss

set_option maxRecDepth 65000
set_option maxHeartbeats 2000000

def chen (n : ℕ) : Bool :=
  decide (n.Prime ∧ (n + 2).primeFactorsList.length ≤ 2)

def hits (n : ℕ) : List ℕ :=
  ([5, 23, 53] : List ℕ).filter fun q =>
    decide (q + 2 ≤ n) && chen (n - q) && chen q && chen (q + 6)

theorem actual_hits :
    [196, 214, 166, 202, 178, 172, 184, 190].map hits =
      [[5], [23], [53], [5, 23, 53], [], [5, 23], [5, 53], [23, 53]] := by
  decide +kernel

theorem outside_panel : 137 + 41 = 178 ∧ chen 137 ∧ chen 41 ∧ chen 47 := by
  decide +kernel

noncomputable def score (z : ℝ) : ℝ := (2*z - 1) * (8*z - 1) * (12*z - 1) / 77

theorem score_nodes :
    score 1 = 1 ∧ score (1/2) = 0 ∧ score (1/4) = -(1/77) ∧
    score (1/8) = 0 ∧ score 0 = -(1/77) := by
  norm_num [score]

theorem tail_score {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/16) :
    -(1/77) ≤ score z ∧ score z ≤ 0 := by
  have h₂ : 0 ≤ 1-2*z := by linarith
  have h₈ : 0 ≤ 1-8*z := by linarith
  have h₁₂ : 0 ≤ 1-12*z := by linarith
  have hpos := mul_nonneg (mul_nonneg h₂ h₈) h₁₂
  have hlow : (1-2*z)*(1-8*z) ≤ 1*1 :=
    mul_le_mul (by linarith) (by linarith) h₈ (by norm_num)
  have hhigh : (1-2*z)*(1-8*z)*(1-12*z) ≤ 1*1*1 :=
    mul_le_mul hlow (by linarith) h₁₂ (by norm_num)
  have heq : 77 * score z = -((1-2*z)*(1-8*z)*(1-12*z)) := by
    unfold score
    ring
  constructor <;> linarith only [hpos, hhigh, heq]

def cubic (a b c d x : ℝ) : ℝ := a*x^3 + b*x^2 + c*x + d

theorem cubic_interpolation (a b c d : ℝ) :
    cubic a b c d 1 = -21 * cubic a b c d 0 + 64 * cubic a b c d (1/8)
      - 56 * cubic a b c d (1/4) + 14 * cubic a b c d (1/2) := by
  unfold cubic
  ring

theorem cubic_loss_lower_bound {a b c d ε : ℝ}
    (h₁ : cubic a b c d 1 = 1) (h₀ : -ε ≤ cubic a b c d 0)
    (h₈ : cubic a b c d (1/8) ≤ 0) (h₄ : -ε ≤ cubic a b c d (1/4))
    (h₂ : cubic a b c d (1/2) ≤ 0) : 1/77 ≤ ε := by
  linarith only [cubic_interpolation a b c d, h₁, h₀, h₈, h₄, h₂]

theorem semiprime_switch (w : ℝ) :
    score w - score (w/2) = w*(168*w^2-102*w+11)/77 := by
  unfold score
  ring

theorem two_switch_layers :
    score (1/2) - score (1/4) = 1/77 ∧
    score (1/4) - score (1/8) = -(1/77) := by
  norm_num [score]

noncomputable def rawScore (z : ℝ) : ℝ :=
  (4*z-1)*(16*z-1)*(-609+16532*z-15328*z^2)/26775

theorem raw_nodes :
    rawScore 1 = 1 ∧ rawScore (1/2) = 1 ∧ rawScore (1/4) = 0 ∧
      rawScore (1/8) = -(29/1275) ∧ rawScore (1/16) = 0 ∧
      rawScore 0 = -(29/1275) := by
  norm_num [rawScore]

theorem raw_tail {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/32) :
    -(29/1275) ≤ rawScore z ∧ rawScore z ≤ 0 := by
  have h₄ : 4*z-1 ≤ 0 := by linarith
  have h₈ : 8*z-1 ≤ 0 := by linarith
  have h₁₆ : 16*z-1 ≤ 0 := by linarith
  have hq : -609+16532*z-15328*z^2 ≤ 0 := by nlinarith [sq_nonneg z]
  have hr : -28712+155248*z-122624*z^2 ≤ 0 := by nlinarith [sq_nonneg z]
  have hneg := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos h₄ h₁₆) hq
  have hpos := mul_nonneg hz (mul_nonneg_of_nonpos_of_nonpos h₈ hr)
  have ht : 26775*(rawScore z + 29/1275) =
      z*((8*z-1)*(-28712+155248*z-122624*z^2)) := by
    unfold rawScore
    ring
  constructor
  · linarith only [hpos, ht]
  · unfold rawScore
    exact div_nonpos_of_nonpos_of_nonneg hneg (by norm_num)

def quartic (a b c d e x : ℝ) : ℝ := a*x^4 + cubic b c d e x

theorem quartic_interpolation (a b c d e : ℝ) :
    -315 * quartic a b c d e 0 + 1024 * quartic a b c d e (1/16)
      -960 * quartic a b c d e (1/8) + 280 * quartic a b c d e (1/4)
      -30 * quartic a b c d e (1/2) + quartic a b c d e 1 = 0 := by
  unfold quartic cubic
  ring

theorem quartic_loss_lower_bound {a b c d e ε : ℝ}
    (h₁ : quartic a b c d e 1 = 1) (h₂ : quartic a b c d e (1/2) = 1)
    (h₀ : -ε ≤ quartic a b c d e 0) (h₁₆ : quartic a b c d e (1/16) ≤ 0)
    (h₈ : -ε ≤ quartic a b c d e (1/8)) (h₄ : quartic a b c d e (1/4) ≤ 0) :
    29/1275 ≤ ε := by
  linarith only [quartic_interpolation a b c d e, h₁, h₂, h₀, h₁₆, h₈, h₄]

theorem finite_quartic_score :
    rawScore (1/2) + rawScore (1/4) + 3*rawScore (1/8) +
      2*rawScore (1/16) + 2*rawScore (1/32) = 302983/326400 := by
  norm_num [rawScore]

noncomputable def zeroAtLimitScore (z : ℝ) : ℝ := z^2*(4*z-1)*(23-22*z)/3

theorem zero_at_limit_nodes :
    zeroAtLimitScore 1 = 1 ∧ zeroAtLimitScore (1/2) = 1 ∧
    zeroAtLimitScore (1/4) = 0 ∧ zeroAtLimitScore (1/8) = -(27/512) ∧
    zeroAtLimitScore 0 = 0 := by
  norm_num [zeroAtLimitScore]

theorem zero_at_limit_tail {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/16) :
    -(27/512) ≤ zeroAtLimitScore z ∧ zeroAtLimitScore z ≤ 0 := by
  have hz₂ : z^2 ≤ (1/16 : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 1/16+z)]
  have h₄ : 0 ≤ 1-4*z := by linarith
  have h₂₂ : 0 ≤ 23-22*z := by linarith
  have hm : z^2*(1-4*z) ≤ (1/16 : ℝ)^2*1 :=
    mul_le_mul hz₂ (by linarith) h₄ (by norm_num)
  have hmax : z^2*(1-4*z)*(23-22*z) ≤ (1/16 : ℝ)^2*1*23 :=
    mul_le_mul hm (by linarith) h₂₂ (by norm_num)
  have hmin := mul_nonneg (mul_nonneg (sq_nonneg z) h₄) h₂₂
  have hid : 3 * zeroAtLimitScore z = -(z^2*(1-4*z)*(23-22*z)) := by
    unfold zeroAtLimitScore
    ring
  constructor <;> linarith only [hmin, hmax, hid]

theorem finite_zero_at_limit_score :
    zeroAtLimitScore (1/2) + zeroAtLimitScore (1/4) + 3*zeroAtLimitScore (1/8) +
      2*zeroAtLimitScore (1/16) + 2*zeroAtLimitScore (1/32) = 51567/65536 := by
  norm_num [zeroAtLimitScore]

#print axioms actual_hits
#print axioms outside_panel
#print axioms score_nodes
#print axioms tail_score
#print axioms cubic_interpolation
#print axioms cubic_loss_lower_bound
#print axioms semiprime_switch
#print axioms two_switch_layers
#print axioms raw_nodes
#print axioms raw_tail
#print axioms quartic_interpolation
#print axioms quartic_loss_lower_bound
#print axioms finite_quartic_score
#print axioms zero_at_limit_nodes
#print axioms zero_at_limit_tail
#print axioms finite_zero_at_limit_score

end Chen39CubicLoss
