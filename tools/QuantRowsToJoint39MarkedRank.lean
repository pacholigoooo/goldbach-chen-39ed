import QuantRowsToJoint39WideDebit

/-! The original rank budget remains small after multiplication by any
fixed power of the rank. This pays for the bounded marker multiplicity. -/

namespace QuantRowsToJoint39MarkedOverlap

open Filter ChenSquareSample.ChenMinor QuantRowsToJoint39Auxiliary QuantRowsToJoint39DebitBudget
open scoped Topology

open private ChenSquareSample.ChenMinor.rate_pos from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39DebitBudget.rank_exponential_margin
  QuantRowsToJoint39DebitBudget.two_power_le_rank_decay from QuantRowsToJoint39DebitBudget

theorem eventually_rank_debit_cost_weighted {C₁ C₂ Cw c c₀ A ε : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCw : 1 ≤ Cw) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hA : 1 ≤ A) (hε : 0 < ε) (s b' D₁ D₂ W : ℕ) :
    ∀ᶠ Q : ℕ in atTop,
      let C := A * (Q : ℝ)^s
      let δ := rankError Cw c Q
      let ζ := maskExponent (rankAlpha Q) Q b' / 4
      (Q : ℝ)^W * (originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂) ≤
        ε * (c₀ * rankAlpha Q ^ 2)^2 := by
  let P := (2 : ℝ)^42 * ((b' : ℝ) + 2)
  let E := Cw * (1 + Real.exp 6) + 18
  let K₁ := 96 * C₁ * A^6 * P^D₁ * E
  let K₂ := 1570 * C₂ * A^6 * (2 * P)^D₂
  let d := rateExponent c
  have hd : 0 < d := ChenSquareSample.ChenMinor.rate_pos hc
  have hOne := QuantRowsToJoint39DebitBudget.rank_exponential_margin (6 * s + 4 * D₁ + W) hd hc₀ (half_pos hε) K₁
  have hTwo := QuantRowsToJoint39DebitBudget.rank_exponential_margin (6 * s + 4 * D₂ + W) hd hc₀ (half_pos hε) K₂
  filter_upwards [hOne, hTwo, eventually_ge_atTop (1 : ℕ)] with Q hOne hTwo hQ
  intro C δ ζ
  let x : ℝ := Q
  let e := Real.exp (-d * x)
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hQ
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hζ : 0 < ζ := by unfold ζ maskExponent rankAlpha; positivity
  have hSum : 0 < x + (b' : ℝ) + 1 := by positivity
  have hInv : 1 / ζ ≤ P * x^4 := by
    have hLin : x + (b' : ℝ) + 1 ≤ ((b' : ℝ) + 2) * x := by
      nlinarith only [mul_nonneg (show 0 ≤ (b' : ℝ) + 1 by positivity) (sub_nonneg.mpr hx₁)]
    calc
      _ = ((2 : ℝ)^42 * (x + (b' : ℝ) + 1)) * x^3 := by
        unfold ζ maskExponent rankAlpha
        change 1 / ((1 / x^3 / ((2 : ℝ)^40 * (x + (b' : ℝ) + 1))) / 4) = _
        field_simp [hx.ne', hSum.ne']
        ring
      _ ≤ ((2 : ℝ)^42 * (((b' : ℝ) + 2) * x)) * x^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLin (by positivity)) (by positivity)
      _ = _ := by unfold P; ring
  have hInv₁ : (1 / ζ)^D₁ ≤ P^D₁ * x^(4 * D₁) := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ζ) hInv D₁
  have hInv₂ : (2 / ζ)^D₂ ≤ (2 * P)^D₂ * x^(4 * D₂) := by
    have h := mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 2)
    have he₂ : 2 / ζ ≤ (2 * P) * x^4 := by convert h using 1 <;> ring
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 2 / ζ) he₂ D₂
  have hExp : 1 / (2 : ℝ)^Q ≤ e := QuantRowsToJoint39DebitBudget.two_power_le_rank_decay c
  have hExp₂ : 1 / (2 : ℝ)^(2 * Q) ≤ e :=
    (one_div_le_one_div_of_le (by positivity : 0 < (2 : ℝ)^Q)
      (pow_le_pow_right₀ (by norm_num) (by omega : Q ≤ 2 * Q))).trans hExp
  have hDelta : δ + 18 / (2 : ℝ)^Q ≤ E * e := by
    unfold δ rankError E
    change Cw * (1 + Real.exp 6) * e + 18 / (2 : ℝ)^Q ≤ (Cw * (1 + Real.exp 6) + 18) * e
    rw [add_mul]
    exact add_le_add le_rfl ((show 18 / (2 : ℝ)^Q = 18 * (1 / (2 : ℝ)^Q) by ring).le.trans
      (mul_le_mul_of_nonneg_left hExp (by norm_num)))
  have hCw₀ : 0 ≤ Cw := zero_le_one.trans hCw
  have hδ₀ : 0 ≤ δ := by unfold δ rankError; positivity
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hx₁)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hC₃ : 1 ≤ C^3 := one_le_pow₀ hC
  have hC₆ : C^6 = A^6 * x^(6 * s) := by
    change (A * x^s)^6 = _
    rw [mul_pow, ← pow_mul, Nat.mul_comm s 6]
  have hPref₁ : (1 + 5 * C^3) * (16 * C^3) * C₁ ≤ 96 * C₁ * C^6 := calc
    _ ≤ (6 * C^3) * (16 * C^3) * C₁ := by
      gcongr
      linarith only [hC₃]
    _ = _ := by ring
  have hPref₂ : (5 * C^3) * (8 + 149 * C^3) * C₂ * 2 ≤ 1570 * C₂ * C^6 := calc
    _ ≤ (5 * C^3) * (157 * C^3) * C₂ * 2 := by
      gcongr
      linarith only [hC₃]
    _ = _ := by ring
  have ho : originalRankCost C C₁ δ ζ Q D₁ ≤ K₁ * (x^(6 * s + 4 * D₁) * e) := calc
    _ = ((1 + 5 * C^3) * (16 * C^3) * C₁) * (δ + 18 / (2 : ℝ)^Q) * (1 / ζ)^D₁ := by
      unfold originalRankCost
      rw [one_div_pow]
      ring
    _ ≤ (96 * C₁ * C^6) * (E * e) * (P^D₁ * x^(4 * D₁)) := by gcongr
    _ = _ := by rw [hC₆, pow_add]; unfold K₁; ring
  have ha : auxiliaryRankCost C C₂ ζ Q D₂ ≤ K₂ * (x^(6 * s + 4 * D₂) * e) := calc
    _ = ((5 * C^3) * (8 + 149 * C^3) * C₂ * 2) * (2 / ζ)^D₂ * (1 / (2 : ℝ)^(2 * Q)) := by
      unfold auxiliaryRankCost
      ring
    _ ≤ (1570 * C₂ * C^6) * ((2 * P)^D₂ * x^(4 * D₂)) * e := by gcongr
    _ = _ := by rw [hC₆, pow_add]; unfold K₂; ring
  have ho' : x^W * originalRankCost C C₁ δ ζ Q D₁ ≤ K₁ * (x^(6 * s + 4 * D₁ + W)*e) := by
    exact (mul_le_mul_of_nonneg_left ho (pow_nonneg hx.le _)).trans_eq (by rw [pow_add]; ring)
  have ha' : x^W * auxiliaryRankCost C C₂ ζ Q D₂ ≤ K₂ * (x^(6 * s + 4 * D₂ + W)*e) := by
    exact (mul_le_mul_of_nonneg_left ha (pow_nonneg hx.le _)).trans_eq (by rw [pow_add]; ring)
  change x^W * (_ + _) ≤ _
  rw [mul_add]
  exact (add_le_add (ho'.trans hOne) (ha'.trans hTwo)).trans_eq (by ring)

/-- In the twice-marked model the reciprocal multiplicity costs two powers
of the cutoff exponent. Both original relative debits still tend to zero
after charging precisely this factor. -/
theorem eventually_rank_debit_cost_for_marks {C₁ C₂ Cw c c₀ A ε : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCw : 1 ≤ Cw) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hA : 1 ≤ A) (hε : 0 < ε) (s b' D₁ D₂ : ℕ) :
    ∀ᶠ Q : ℕ in atTop,
      let C := A * (Q : ℝ)^s
      let δ := rankError Cw c Q
      let γ := maskExponent (rankAlpha Q) Q b'
      let ζ := γ / 4
      originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤
        ε * γ^2 * (c₀ * rankAlpha Q ^ 2)^2 := by
  let J : ℝ := (2:ℝ)^40*((b':ℝ)+2)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hOrig := eventually_rank_debit_cost_weighted hC₁ hC₂ hCw hc hc₀ hA
    (show 0 < ε/J^2 by positivity) s b' D₁ D₂ 8
  filter_upwards [hOrig,eventually_ge_atTop (1:ℕ)] with Q hOrig hQ
  intro C δ γ ζ
  let x : ℝ := Q
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hQ
  have hx := zero_lt_one.trans_le hx₁
  have hExtra : 0 < (2:ℝ)^40 * (x+(b':ℝ)+1) := by positivity
  have hWeak : x + (b':ℝ) + 1 ≤ ((b':ℝ)+2)*x := by
    nlinarith only [mul_nonneg (show 0 ≤ (b':ℝ)+1 by positivity) (sub_nonneg.mpr hx₁)]
  have hΓ : 1/J ≤ x^4*γ := by
    have he : x^4*γ = x/((2:ℝ)^40*(x+(b':ℝ)+1)) := by
      unfold γ maskExponent rankAlpha
      change x^4*(1/x^3/((2:ℝ)^40*(x+(b':ℝ)+1))) = _
      field_simp [hx.ne',hExtra.ne']
    rw [he]
    apply (div_le_div_iff₀ hJ hExtra).mpr
    dsimp only [J]
    simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hWeak
      (show 0 ≤ (2:ℝ)^40 by positivity)
  have hSquare := pow_le_pow_left₀ (show 0 ≤ 1/J by positivity) hΓ 2
  change x^8 * (originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂) ≤
    (ε/J^2) * (c₀ * rankAlpha Q ^ 2)^2 at hOrig
  apply le_of_mul_le_mul_left _ (pow_pos hx 8)
  calc
    _ ≤ _ := hOrig
    _ = (ε * (c₀ * rankAlpha Q ^ 2)^2) * (1/J)^2 := by rw [one_div_pow]; ring
    _ ≤ (ε * (c₀ * rankAlpha Q ^ 2)^2) * (x^4*γ)^2 :=
      mul_le_mul_of_nonneg_left hSquare (by positivity)
    _ = _ := by ring

#print axioms eventually_rank_debit_cost_weighted
#print axioms eventually_rank_debit_cost_for_marks

end QuantRowsToJoint39MarkedOverlap