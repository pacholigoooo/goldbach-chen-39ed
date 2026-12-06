import Chen39SmallCofactorRows
import Chen39SmallCofactorSupport
import ChenSixDensityUpper39
import Chen39SmallCofactorCandidates

/-! Quantitative size of the small-cofactor part of the true composite
deduction, measured against X/(log X)^2. -/

namespace Chen39SmallCofactorEstimate

open Filter Finset Chen39SmallCofactorRows
open ChenSquareSample.BrunCut Chen39SymmetricSquareSieve
open scoped Classical Topology
noncomputable section

def logLog (X : ℕ) : ℝ := 1 + Real.log (Real.log (X : ℝ))

def rootEnvelope (C : ℝ) (X : ℕ) : ℝ := C * logLog X ^ 6 / Real.log (X : ℝ) ^ 6

def smallCompositeWeight (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧ (q + 6).minFac ≤ Y),
    lambdaTwo (q + 6) * lambdaTwo (q + 8)

def candidateConditions (n w q : ℕ) : Prop :=
  q ≤ n ∧ q % 6 = 5 ∧ w ^ 2 < q + 6 ∧
    (Clean w (n - q) ∧ Clean w (n - q + 2) ∧ Clean w q ∧ Clean w (q + 2)) ∧
    Squarefree (q + 6) ∧ Squarefree (q + 8)

theorem true_small_sum_le {n w Y : ℕ} (hY : Y ≤ w) (S : Finset ℕ)
    (hS : ∀ q ∈ S, candidateConditions n w q) :
    smallCompositeWeight S Y ≤ tagMajorant n w Y := by
  apply sum_le_tagMajorant
  intro q hq
  obtain ⟨hmem, hlen, hmin⟩ := mem_filter.mp hq
  obtain ⟨hn, hmod, hsize, hclean, hsf, hsf'⟩ := hS q hmem
  rcases Chen39SmallCofactorSupport.small_cofactor_pointwise hn hY hmod hsize hclean hsf hsf'
    hlen hmin with hz | ⟨r, hr, s, hs, hc, hq', hweight⟩
  · exact Or.inl (by rw [hz, mul_zero])
  · obtain ⟨hq1, hdiv, hdiv', hsurv⟩ := hq'
    exact Or.inr ⟨r, hr, s, hs, hc, mem_tagRow hq1 hdiv hdiv' hsurv, hweight⟩

private theorem scale_log {n X : ℕ} (hX : 8 ≤ X) (hn : n ≤ 2 * X) :
    Real.log ((n + 8 : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hB : n + 8 ≤ X ^ 2 := calc
    _ ≤ 3 * X := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n + 8)) (Nat.cast_le.mpr hB)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
  exact h

theorem finite_small_tag_estimate {n X w Y : ℕ} {C : ℝ} (hC : 0 < C)
    (hX : 8 ≤ X) (hT : 1 ≤ Real.log (X : ℝ)) (hn : n ≤ 2 * X)
    (hY : 0 < Y) (hYw : Y ≤ w) (hwB : w ≤ n + 8)
    (hSmall : Real.log Y ≤ Real.log X / logLog X ^ 7)
    (hRemainder : (w : ℝ) ^ 4130 * Real.log X ^ 4 ≤ (X : ℝ) ^ (2 / 3 : ℝ))
    (hDens : ∀ r ∈ Y.primesLE, ∀ s ∈ tags w, r.Coprime s →
      retained n w (r * s) ≤ rootEnvelope C X) :
    tagMajorant n w Y ≤ 1536 * C * X / (Real.log X ^ 2 * logLog X) +
      384 * (4 * C + 1) * (X : ℝ) ^ (2 / 3 : ℝ) := by
  let T := Real.log (X : ℝ)
  let F := logLog X
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  let V := rootEnvelope C X
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hFp : 0 < F := by
    dsimp [F, logLog]
    linarith only [Real.log_nonneg hT]
  have hFT : F ≤ T := by
    change 1 + Real.log T ≤ T
    linarith only [Real.log_le_sub_one_of_pos hTp]
  have hV : 0 ≤ V := by change 0 ≤ C * F ^ 6 / T ^ 6; positivity
  have hVC : V ≤ C := by
    apply (div_le_iff₀ (pow_pos hTp 6)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hFp.le hFT 6) hC.le
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hLT : L ≤ 2 * T := scale_log hX hn
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr (hY.trans_le hYw)
  have hwp : (1 : ℝ) ≤ (w : ℝ) ^ 4128 := one_le_pow₀ hw1
  have hE : 4 * V + (w : ℝ) ^ 4128 ≤ (4 * C + 1) * (w : ℝ) ^ 4128 := by
    nlinarith only [hVC, mul_le_mul_of_nonneg_left hwp hC.le]
  have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn
  have hYr : (Y : ℝ) + 1 ≤ 2 * (w : ℝ) := by
    have hy : (Y : ℝ) ≤ w := by exact_mod_cast hYw
    linarith only [hy, hw1]
  have hwr : (w : ℝ) + 2 ≤ 3 * (w : ℝ) := by linarith only [hw1]
  have hFirst : 96 * (n : ℝ) * V * L ^ 3 * Real.log Y ≤
      1536 * C * X / (T ^ 2 * F) := calc
    _ ≤ 96 * (2 * (X : ℝ)) * V * (2 * T) ^ 3 * (T / F ^ 7) := by gcongr
    _ = _ := by
      change 96 * (2 * (X : ℝ)) * (C * F ^ 6 / T ^ 6) * (2 * T) ^ 3 * (T / F ^ 7) = _
      field_simp
      ring
  have hSecond : 4 * (4 * V + (w : ℝ) ^ 4128) * ((Y : ℝ) + 1) * ((w : ℝ) + 2) * L ^ 4 ≤
      384 * (4 * C + 1) * (X : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ 4 * ((4 * C + 1) * (w : ℝ) ^ 4128) * (2 * (w : ℝ)) * (3 * (w : ℝ)) *
        (2 * T) ^ 4 := by gcongr
    _ = 384 * (4 * C + 1) * ((w : ℝ) ^ 4130 * T ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRemainder (by positivity)
  exact (finite_tag_majorant hV hY hYw hwB hDens).trans (add_le_add hFirst hSecond)

theorem eventually_row_remainder {ξ : ℝ} (hpow : ξ ≤ 1 / 8192) :
    ∀ᶠ X : ℕ in atTop,
      (↑⌊(X : ℝ) ^ ξ⌋₊ : ℝ) ^ 4130 * Real.log X ^ 4 ≤ (X : ℝ) ^ (2 / 3 : ℝ) := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : 0 < (1 / 12 : ℝ))).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hCast.eventually hlog, eventually_ge_atTop (1 : ℕ)] with X h hX
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hx0 := zero_lt_one.trans_le hx
  change ‖Real.log (X : ℝ) ^ (4 : ℝ)‖ ≤ 1 * ‖(X : ℝ) ^ (1 / 12 : ℝ)‖ at h
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at h
  calc
    _ ≤ ((X : ℝ) ^ ξ) ^ 4130 * (X : ℝ) ^ (1 / 12 : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hx0.le _)) _)
        h (pow_nonneg (Real.log_natCast_nonneg _) _) (pow_nonneg (Real.rpow_nonneg hx0.le _) _)
    _ = (X : ℝ) ^ (ξ * 4130 + 1 / 12 : ℝ) := by
      rw [Real.rpow_add hx0, Real.rpow_mul hx0.le, Real.rpow_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hpow])

/-- Any fixed constants in the explicit estimate yield a uniform little-o
after normalizing by X/(log X)^2. -/
theorem eventually_normalize (A B : ℝ) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      A * X / (Real.log X ^ 2 * logLog X) + B * (X : ℝ) ^ (2 / 3 : ℝ) ≤
        ε * X / Real.log X ^ 2 := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hc
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hAbs := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1 / 3 : ℝ))).bound
    (show 0 < ε / (2 * (B + 1)) by positivity)
  filter_upwards [hc.eventually hAbs, hlog.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop (2 * A / ε), eventually_ge_atTop (1 : ℕ)] with X h hT hF hX
  let T := Real.log (X : ℝ)
  let F := logLog X
  have hx : (0 : ℝ) < X := zero_lt_one.trans_le (Nat.one_le_cast.mpr hX)
  change 1 ≤ T at hT
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hFp : 0 < F := by
    change 0 < 1 + Real.log T
    linarith only [Real.log_nonneg hT]
  change 2 * A / ε ≤ Real.log T at hF
  have hAf : A ≤ ε / 2 * F := by
    have h' := (div_le_iff₀ hε).mp hF
    change A ≤ ε / 2 * (1 + Real.log T)
    linarith only [h', hε]
  change ‖Real.log (X : ℝ) ^ (2 : ℝ)‖ ≤ ε / (2 * (B + 1)) * ‖(X : ℝ) ^ (1 / 3 : ℝ)‖ at h
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at h
  have hR : (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hx]; norm_num
  have h1 : A * X / (T ^ 2 * F) ≤ (ε / 2) * X / T ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hTp) hFp) (sq_pos_of_pos hTp)).mpr
    have h := mul_le_mul_of_nonneg_right hAf (mul_nonneg (Nat.cast_nonneg X) (sq_nonneg T))
    linarith only [h]
  have h2 : B * (X : ℝ) ^ (2 / 3 : ℝ) ≤ (ε / 2) * X / T ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hTp)).mpr
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ B * (X : ℝ) ^ (2 / 3 : ℝ) by positivity)
    have hcoef : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hε]
    calc
      _ ≤ (B * (ε / (2 * (B + 1)))) * ((X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ)) :=
        hh.trans_eq (by ring)
      _ ≤ (ε / 2) * X := by rw [hR]; exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
  exact (add_le_add h1 h2).trans_eq (by ring)

#print axioms finite_small_tag_estimate
#print axioms eventually_row_remainder
#print axioms eventually_normalize

/-- Uniform little-o bound for the contribution from actual squarefree
    bilinear composites with small least prime factor. -/
theorem eventually_true_small_composites {ξ ε : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 8192) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ Y : ℕ, 0 < Y →
      Y ≤ ⌊(X : ℝ) ^ ξ⌋₊ → Real.log Y ≤ Real.log X / logLog X ^ 7 →
      ∀ S : Finset ℕ, (∀ q ∈ S, candidateConditions n ⌊(X : ℝ) ^ ξ⌋₊ q) →
        smallCompositeWeight S Y ≤ ε * X / Real.log X ^ 2 := by
  obtain ⟨C, hC, hprod⟩ := ChenSixDensityUpper39.retained_power_upper hξ
  have hnorm := eventually_normalize (1536 * C) (384 * (4 * C + 1))
    (by positivity) hε
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hnorm, eventually_row_remainder hξ', hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (210 : ℕ)] with X hnorm' hrem hlog' hX
  intro n hn hn' Y hY hYw hcut S hS
  let w := ⌊(X : ℝ) ^ ξ⌋₊
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hw : w ≤ X := by
    have h := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) ξ)
    have he := Real.rpow_le_rpow_of_exponent_le hx (show ξ ≤ 1 by linarith only [hξ'])
    rw [Real.rpow_one] at he
    exact_mod_cast h.trans he
  refine (true_small_sum_le hYw S hS).trans ((finite_small_tag_estimate hC
    (by omega) hlog' hn' hY hYw (by omega : w ≤ n + 8) hcut hrem ?_).trans hnorm')
  intro r hr s hs _
  apply hprod X n hX hn hn' r s (Nat.prime_of_mem_primesLE hr)
  rcases mem_insert.mp hs with hs | hs
  · exact Or.inl hs
  · exact Or.inr (Nat.prime_of_mem_primesLE hs)

#print axioms true_small_sum_le
#print axioms eventually_true_small_composites

/-- On the same physical candidates as the original-window density theorem,
    uniformly for every target in the dyadic range and every initial log cutoff. -/
theorem eventually_physical_small_composites {β ξ ε : ℝ} (hβ : 0 < β) (hξ : 0 < ξ)
    (hξ' : ξ ≤ min (β / 2) (1 / 8192)) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z Y : ℕ, 0 < Y →
      Y ≤ ⌊(X : ℝ) ^ ξ⌋₊ → Real.log Y ≤ Real.log X / logLog X ^ 7 →
        smallCompositeWeight (ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β) Y
          ≤ ε * X / Real.log X ^ 2 := by
  filter_upwards [eventually_true_small_composites hξ (hξ'.trans (min_le_right ..)) hε,
    eventually_ge_atTop (120 : ℕ)] with X h hX
  intro n hn hn' z Y hy hyw hcut
  apply h n hn hn' Y hy hyw hcut
  intro q hq
  have hq' := Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ' hq
  exact ⟨hq'.le_target, hq'.mod_six, hq'.square_cut, hq'.anchor_clean, hq'.shift_squarefree⟩

#print axioms eventually_physical_small_composites

end
end Chen39SmallCofactorEstimate
