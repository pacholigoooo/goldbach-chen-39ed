import ChenAllBandAsymptotic
import ChenAllBandFinite
import ChenAllBandLabels

namespace Chen39UniformFactorBand

open Finset Filter ChenAllBandAsymptotic ChenAllBandFinite ChenAllBandLabels
open Chen39SmallCofactorRows Chen39CofactorCommonDensity ChenPrimeBandHarmonics
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped Classical

open private Chen39SmallCofactorRows.tag_nonneg from Chen39SmallCofactorRows

noncomputable def bandCompositeWeight (S : Finset ℕ) (X : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
      (X : ℝ) ^ a ≤ ((q + 6).minFac : ℝ) ∧ ((q + 6).minFac : ℝ) ≤ (X : ℝ) ^ b),
    lambdaTwo (q + 6) * lambdaTwo (q + 8)

/-- On the genuine candidate set, every nonzero summand has one pair of
labels, including the case that the second label is a small prime. -/
theorem band_weight_le_majorant {X n w : ℕ} {a b : ℝ} (S : Finset ℕ)
    (hS : ∀ q ∈ S, Chen39SmallCofactorCandidates.CandidateData X n q w) :
    bandCompositeWeight S X a b ≤ bandTagMajorant n w (bandLower X a) (bandUpper X b) := by
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let P := primeBand (bandLower X a) (bandUpper X b) ×ˢ tags w
  let eligible (q : ℕ) := (q + 6).primeFactorsList.length = 2 ∧
    (X : ℝ) ^ a ≤ ((q + 6).minFac : ℝ) ∧ ((q + 6).minFac : ℝ) ≤ (X : ℝ) ^ b
  let F (q : ℕ) := lambdaTwo (q + 6) * lambdaTwo (q + 8)
  let H := S.filter eligible
  let Q := H.filter (fun q => F q ≠ 0)
  let label (q : ℕ) := ((q + 6).minFac, allCoFactorTag w (q + 8))
  let price (rs : ℕ × ℕ) := 4 * B ^ 2 * Real.log (rs.1 : ℝ) * tagWeight (n + 8) rs.2
  have hPrice (rs : ℕ × ℕ) : 0 ≤ price rs :=
    mul_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
      (Chen39SmallCofactorRows.tag_nonneg _ _)
  have hLabel (q : ℕ) (hq : q ∈ Q) :
      label q ∈ P ∧ (label q).1.Coprime (label q).2 ∧
      q ∈ tagRow n w (label q).1 (label q).2 ∧ F q ≤ price (label q) := by
    obtain ⟨hqH, hNZ⟩ := mem_filter.mp hq
    obtain ⟨hqS, hTwo, hBand⟩ := mem_filter.mp hqH
    rcases all_cofactor_of_candidate (hS q hqS) hTwo with hZero | ⟨hr, hs, hc, hRow, hF⟩
    · exact (hNZ (by simp [F, hZero])).elim
    · exact ⟨mem_product.mpr ⟨(prime_mem_band_iff (Nat.prime_of_mem_primesLE hr)).mpr hBand, hs⟩,
        hc, hRow, hF⟩
  have hQ : ∑ q ∈ H, F q = ∑ q ∈ Q, F q := by
    symm
    refine sum_subset (filter_subset _ _) (fun q hq hNQ => ?_)
    by_contra hNZ
    exact hNQ (mem_filter.mpr ⟨hq, hNZ⟩)
  have hFiber (rs : ℕ × ℕ) :
      (∑ q ∈ Q with label q = rs, F q) ≤ price rs * tagCount n w rs.1 rs.2 := by
    have hAt (q : ℕ) (hq : q ∈ Q.filter (fun q => label q = rs)) :
        rs.1.Coprime rs.2 ∧ q ∈ tagRow n w rs.1 rs.2 ∧ F q ≤ price rs := by
      obtain ⟨hqQ, hEq⟩ := mem_filter.mp hq
      obtain ⟨_, hC, hRow, hF⟩ := hLabel q hqQ
      exact ⟨by simpa only [hEq] using hC, by simpa only [hEq] using hRow,
        hF.trans_eq (congrArg price hEq)⟩
    by_cases hC : rs.1.Coprime rs.2
    · rw [tagCount, ite_eq_left hC]
      have hCard : (Q.filter (fun q => label q = rs)).card ≤ (tagRow n w rs.1 rs.2).card :=
        card_le_card (fun q hq => (hAt q hq).2.1)
      calc
        _ ≤ ∑ _q ∈ Q with label _q = rs, price rs := sum_le_sum fun q hq => (hAt q hq).2.2
        _ = price rs * ((Q.filter (fun q => label q = rs)).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hPrice rs)
    · have hEmpty : Q.filter (fun q => label q = rs) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun q hq => hC (hAt q hq).1
      rw [hEmpty, sum_empty, tagCount, ite_eq_right hC, mul_zero]
  change ∑ q ∈ H, F q ≤ _
  rw [hQ, ← sum_fiberwise_of_maps_to (fun q hq => (hLabel q hq).1) F]
  calc
    _ ≤ ∑ rs ∈ P, price rs * tagCount n w rs.1 rs.2 := sum_le_sum fun rs _ => hFiber rs
    _ = _ := by
      unfold bandTagMajorant
      rw [mul_sum]
      apply sum_congr rfl
      intro rs _
      dsimp only [price, B]
      ring

private theorem finite_band_common_budget {n w L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U)
    (hw₁ : 1 ≤ w) (hwB : w ≤ n + 8) :
    let V := commonDensity n w
    let B := Real.log ((n + 8 : ℕ) : ℝ)
    bandTagMajorant n w L U ≤
      (240 * Real.log 4) * (n : ℝ) * V * B ^ 3 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
        160 * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4 := by
  intro V B
  let E := (w : ℝ) ^ 4128
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hDens (r : ℕ) (hr : r ∈ primeBand L U) (s : ℕ) (hs : s ∈ tags w) :
      retained n w (r * s) ≤ 5 * V :=
    retained_le_five_commonDensity n w r s (mem_filter.mp hr).2
      ((mem_insert.mp hs).imp id Nat.prime_of_mem_primesLE)
  have hFin := finite_band_tag_majorant_of_retained_le hL hLU hw₁ hwB
    (show 0 ≤ 5 * V by positivity) (fun r hr s hs _ => hDens r hr s hs)
  have hB : 1 ≤ B := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hLog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hRem : 4 * Real.log 4 * (U : ℝ) * (w : ℝ) * (4 * (5 * V) + E) * B ^ 3 ≤
      160 * (U : ℝ) * (w : ℝ) * (V + E) * B ^ 4 := by
    calc
      _ ≤ 4 * 2 * (U : ℝ) * (w : ℝ) * (20 * (V + E)) * B ^ 4 := by
        have hLocal : 4 * (5 * V) + E ≤ 20 * (V + E) := by linarith only [hE]
        have hPow : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by decide)
        gcongr
      _ = _ := by ring
  apply hFin.trans
  refine add_le_add ?_ hRem
  apply le_of_eq
  ring

set_option maxRecDepth 2048 in
/-- Uniformly in the target, the candidate subset and both endpoints,
the genuine composite band costs its exponent width on the common scale. -/
theorem eventually_physical_uniform_factor_band {β α ε : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hξ : α ≤ min (β / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
          bandCompositeWeight S X a b ≤
            (720 * Real.log 4 * (b - a) + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  have hK : 0 < 240 * Real.log (4 : ℝ) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  filter_upwards [eventually_common_band_budget hExp hε hK (show 0 < (160 : ℝ) by norm_num),
    eventually_ge_atTop (120 : ℕ)] with X hNum hX n hn z w a b _ha hab hb S hS
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hXN : X ≤ n := by omega
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hw₁ : 1 ≤ w := Nat.le_floor (Real.one_le_rpow hx₁ hα.le)
  have hw : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hα₁ : α ≤ (1 : ℝ) := hξ.trans ((min_le_right ..).trans (by norm_num))
  have hwX : w ≤ X := Nat.cast_le.mp (hw.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ hα₁))
  let V := commonDensity n w
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  let L := bandLower X a
  let U := bandUpper X b
  by_cases hLU : L ≤ U
  · have hData (q : ℕ) (hq : q ∈ S) : Chen39SmallCofactorCandidates.CandidateData X n q w :=
      Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ (hS hq)
    have hFin := finite_band_common_budget (le_max_left _ _ : 2 ≤ L) hLU hw₁ (by omega : w ≤ n + 8)
    have hWide : 1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 1 + (b - a) * Real.log (X : ℝ) :=
      band_log_width (by omega : 0 < X) hLU
    have hU : U ≤ (n + 6).sqrt := band_upper_le_sqrt (by omega) hXN hb
    have hCalc := hNum n w U hHi hw₁ hwX hw hU a b hab
    change bandTagMajorant n w L U ≤
      (240 * Real.log 4) * (n : ℝ) * V * B ^ 3 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
        160 * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4 at hFin
    let M := (240 * Real.log 4) * (n : ℝ) * V * B ^ 3
    let T := 160 * (U : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4
    have hFactor : 0 ≤ M := by
      dsimp only [M, B]
      positivity
    have hStep : M * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) + T ≤
        M * (1 + (b - a) * Real.log (X : ℝ)) + T := by
      gcongr
    have hMid : bandTagMajorant n w L U ≤ M * (1 + (b - a) * Real.log (X : ℝ)) + T := by
      change bandTagMajorant n w L U ≤ M * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) + T at hFin
      exact le_trans hFin hStep
    calc
      bandCompositeWeight S X a b ≤ bandTagMajorant n w L U := band_weight_le_majorant S hData
      _ ≤ _ := hMid
      _ ≤ (3 * (240 * Real.log 4) * (b - a) + ε) * (X : ℝ) * V * Real.log (X : ℝ) ^ 4 := hCalc
      _ = _ := by ring
  · have hEmpty : S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
        (X : ℝ) ^ a ≤ ((q + 6).minFac : ℝ) ∧ ((q + 6).minFac : ℝ) ≤ (X : ℝ) ^ b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun q hq => hLU ?_)
      have hr : (q + 6).minFac.Prime := Nat.minFac_prime (by omega)
      have hR := (prime_mem_band_iff hr).mpr (mem_filter.mp hq).2.2
      obtain ⟨hLr, hrU⟩ := mem_Icc.mp (mem_filter.mp hR).1
      exact hLr.trans hrU
    unfold bandCompositeWeight
    rw [hEmpty, sum_empty]
    have hWidth : 0 ≤ b - a := sub_nonneg.mpr hab
    have hLog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    change 0 ≤ (720 * Real.log 4 * (b - a) + ε) * (X : ℝ) * V * Real.log (X : ℝ) ^ 4
    positivity

#print axioms band_weight_le_majorant
#print axioms eventually_physical_uniform_factor_band

end Chen39UniformFactorBand
