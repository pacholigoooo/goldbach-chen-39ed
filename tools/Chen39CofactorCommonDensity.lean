import Chen39SmallCofactorRows
import Chen39SmallCofactorCandidates
import Chen39SmallCofactorEstimate
import ChenSixDensityUpper39
import ChenSixLocalDensity

/-!
# Small cofactor cost relative to the six-root Euler product

The same density occurs in all labelled rows after paying for the two
omitted local factors. Its uniform lower bound absorbs the finite sieve
remainders on the original target scale.
-/

namespace Chen39CofactorCommonDensity

open Filter Finset ChenSquareSample.RoughModel
open Chen39SmallCofactorRows QuantRowsToJoint39FourMoment
open Chen39SmallCofactorEstimate Chen39SmallCofactorCandidates
open scoped Classical Topology
noncomputable section

def commonDensity (n w : ℕ) : ℝ := density (rightRoots n) w

theorem commonDensity_bounds (n w : ℕ) : 0 ≤ commonDensity n w ∧ commonDensity n w ≤ 1 := by
  have hNonneg (p : ℕ) (hp : p ∈ w.primesLE) : 0 ≤ 1 - localMass (rightRoots n) p :=
    sub_nonneg.mpr ((rightRoots_local n p (Nat.prime_of_mem_primesLE hp)).2.trans (by norm_num))
  have hLe (p : ℕ) (_ : p ∈ w.primesLE) : 1 - localMass (rightRoots n) p ≤ 1 := by
    have hMass : 0 ≤ localMass (rightRoots n) p :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith only [hMass]
  refine ⟨prod_nonneg hNonneg, ?_⟩
  simpa only [commonDensity, density, prod_const_one] using
    (prod_le_prod₀ (s := w.primesLE) (g := fun _ => (1 : ℝ)) hNonneg hLe)

theorem retained_le_commonDensity (n w r s : ℕ) (hr : r.Prime) (hs : s = 1 ∨ s.Prime) :
    retained n w (r * s) ≤ 16 * commonDensity n w := by
  rw [retained, ChenSixDensityUpper39.retained_eq_density n w r s hr hs]
  simpa only [ChenSixDensityUpper39.roots_eq_rightRoots, commonDensity] using
    ChenSixDensityUpper39.density_roots_except_le n r s w

/-- A finite estimate with the literal six-root density at the row cutoff. -/
theorem tagMajorant_le_common_density {n w Y : ℕ} (hY : 0 < Y) (hYw : Y ≤ w)
    (hwB : w ≤ n + 8) :
    tagMajorant n w Y ≤
      1536 * (n : ℝ) * commonDensity n w * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 * Real.log Y +
      4 * (64 * commonDensity n w + (w : ℝ) ^ 4128) * ((Y : ℝ) + 1) * ((w : ℝ) + 2) *
        Real.log ((n + 8 : ℕ) : ℝ) ^ 4 := by
  have hDens (r : ℕ) (hr : r ∈ Y.primesLE) (s : ℕ) (hs : s ∈ tags w) (_ : r.Coprime s) :
      retained n w (r * s) ≤ 16 * commonDensity n w := by
    apply retained_le_commonDensity n w r s (Nat.prime_of_mem_primesLE hr)
    exact (mem_insert.mp hs).imp id Nat.prime_of_mem_primesLE
  exact (finite_tag_majorant (mul_nonneg (by norm_num) (commonDensity_bounds n w).1)
    hY hYw hwB hDens).trans_eq (by ring)

/-- A common lower constant for every target and every cutoff below X. -/
theorem commonDensity_inverse_log_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (X n w : ℕ), 2 ≤ X → w ≤ X → 1 ≤ Real.log (X : ℝ) →
      c / Real.log (X : ℝ) ^ 6 ≤ commonDensity n w := by
  obtain ⟨C, hC, hLower⟩ := ChenSixLocalDensity.six_root_density
  refine ⟨C / (3 : ℝ)^6, by positivity, ?_⟩
  intro X n w hX hw hT
  have hV := hLower (rightRoots n) w
    (fun p _ hp => by simp [rightRoots, show ¬ 7 < p by omega])
    (fun p hp => (rightRoots_local n p hp).1)
  have hwX : w + 1 ≤ X ^ 2 := calc
    _ ≤ 2 * X := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right X hX
  have hLog := Real.log_le_log (by positivity : 0 < (w : ℝ) + 1)
    (show (w : ℝ) + 1 ≤ (X : ℝ)^2 by exact_mod_cast hwX)
  rw [Real.log_pow, Nat.cast_ofNat] at hLog
  have hDen : 0 < 1 + Real.log ((w : ℝ) + 1) := by
    have h := Real.log_nonneg (show 1 ≤ (w : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) w])
    linarith only [h]
  calc
    _ = C / (3 * Real.log (X : ℝ)) ^ 6 := by rw [mul_pow, div_div]
    _ ≤ C / (1 + Real.log ((w : ℝ) + 1)) ^ 6 :=
      div_le_div_of_nonneg_left hC.le (pow_pos hDen 6)
        (pow_le_pow_left₀ hDen.le (by linarith only [hLog, hT]) 6)
    _ ≤ _ := hV

private theorem eventually_remainder_relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (n w : ℕ), w ≤ X →
      24960 * (X : ℝ) ^ (2 / 3 : ℝ) ≤ ε * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 := by
  obtain ⟨c, hc, hV⟩ := commonDensity_inverse_log_lower
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hBudget := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 3)).bound
      (show 0 < ε * c / 24960 by positivity))
  filter_upwards [hLog, hBudget, eventually_ge_atTop (2 : ℕ)] with X hT hBudget hX n w hw
  let T := Real.log (X : ℝ)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV' := hV X n w hX hw hT
  change ‖T ^ (2 : ℝ)‖ ≤ (ε * c / 24960) * ‖(X : ℝ) ^ (1 / 3 : ℝ)‖ at hBudget
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX₀.le _)] at hBudget
  have hP : (X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hX₀]; norm_num
  have hA : 24960 * (X : ℝ) ^ (2 / 3 : ℝ) ≤ ε * c * X / T^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hT₀)).mpr
    apply (mul_le_mul_of_nonneg_left hBudget (by positivity : 0 ≤ 24960 * (X : ℝ) ^ (2 / 3 : ℝ))).trans_eq
    calc
      _ = ε * c * ((X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = _ := by rw [hP]
  have hB : ε * c * X / T ^ 2 ≤ ε * (X : ℝ) * commonDensity n w * T ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hV' (show 0 ≤ ε * (X : ℝ) * T^4 by positivity)
    change ε * (X : ℝ) * T^4 * (c / T^6) ≤ _ at hmul
    calc
      _ = ε * (X : ℝ) * T^4 * (c / T^6) := by field_simp [hT₀.ne']
      _ ≤ _ := hmul.trans_eq (by ring)
  exact hA.trans hB

private theorem eventually_log_near_X :
    ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2 * X,
      Real.log ((n + 8 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * Real.log (X : ℝ) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hLog.eventually_ge_atTop (10 * Real.log 3), eventually_ge_atTop (8 : ℕ)]
    with X hLog hX n hn
  change 10 * Real.log 3 ≤ Real.log (X : ℝ) at hLog
  have hB : (↑(n + 8 : ℕ) : ℝ) ≤ 3 * (X : ℝ) :=
    by exact_mod_cast (show n + 8 ≤ 3 * X by omega)
  have hh := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < n + 8)) hB
  rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega : X ≠ 0))] at hh
  linarith only [hLog, hh]

private theorem power_floor_le_scale {X : ℕ} {ξ : ℝ} (hX : 1 ≤ X) (hξ : ξ ≤ 1) :
    ⌊(X : ℝ) ^ ξ⌋₊ ≤ X := by
  have h₁ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) ξ)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX : (1 : ℝ) ≤ X) hξ
  rw [Real.rpow_one] at h₂
  exact Nat.cast_le.mp (h₁.trans h₂)

/-- The finite labelled estimate at two genuine power cutoffs, with the common
    Euler product left in the leading term. -/
theorem tagMajorant_at_power_scale {X n : ℕ} {θ ξ : ℝ} (hX : 1 ≤ X)
    (hN : X ≤ n) (hN' : n ≤ 2 * X) (hθ : 0 ≤ θ) (hθξ : θ ≤ ξ) (hξ : ξ ≤ 1)
    (hLog : Real.log ((n + 8 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * Real.log (X : ℝ)) :
    let w := ⌊(X : ℝ) ^ ξ⌋₊
    let Y := ⌊(X : ℝ) ^ θ⌋₊
    (w : ℝ)^4130 * Real.log (X : ℝ)^4 ≤ (X : ℝ)^(2 / 3 : ℝ) →
      tagMajorant n w Y ≤
        4096 * θ * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 +
          24960 * (X : ℝ) ^ (2 / 3 : ℝ) := by
  intro w Y hRemainder
  let T := Real.log (X : ℝ)
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  let V := commonDensity n w
  have hV := commonDensity_bounds n w
  have hV₀ : 0 ≤ V := hV.1
  have hV₁ : V ≤ 1 := hV.2
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hT₀ : 0 ≤ T := Real.log_natCast_nonneg _
  have hL₀ : 0 ≤ L := Real.log_natCast_nonneg _
  have hL₂ : L ≤ 2 * T := by linarith only [hLog, hT₀]
  have hwX : w ≤ X := power_floor_le_scale hX hξ
  have hYw : Y ≤ w := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX₁ hθξ)
  have hY₁ : 1 ≤ Y := Nat.le_floor (Real.one_le_rpow hX₁ hθ)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY₁
  have hw₁ : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr (hY₁.trans hYw)
  have hYFloor : (Y : ℝ) ≤ (X : ℝ)^θ := Nat.floor_le (Real.rpow_nonneg hX₀.le _)
  have hLogY : Real.log (Y : ℝ) ≤ θ * T := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hY₀) hYFloor
    simpa only [Real.log_rpow hX₀] using h
  have hMain : 1536 * (n : ℝ) * V * L^3 * Real.log Y ≤ 4096 * θ * (X : ℝ) * V * T^4 := by
    have hn : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN'
    calc
      _ ≤ 1536 * (2 * (X : ℝ)) * V * ((11 / 10 : ℝ) * T)^3 * (θ * T) := by gcongr
      _ = (3072 * ((11 / 10 : ℝ)^3)) * θ * (X : ℝ) * V * T^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hW : (1 : ℝ) ≤ (w : ℝ)^4128 := one_le_pow₀ hw₁
  have hE : 64 * V + (w : ℝ)^4128 ≤ 65 * (w : ℝ)^4128 := by linarith only [hV₁, hW]
  have hYrw : (Y : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hYw
  have hYr : (Y : ℝ) + 1 ≤ 2 * (w : ℝ) := by linarith only [hYrw, hw₁]
  have hWr : (w : ℝ) + 2 ≤ 3 * (w : ℝ) := by linarith only [hw₁]
  have hErr :
      4 * (64 * V + (w : ℝ)^4128) * ((Y : ℝ) + 1) * ((w : ℝ) + 2) * L^4 ≤
        24960 * (X : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ 4 * (65 * (w : ℝ)^4128) * (2 * (w : ℝ)) * (3 * (w : ℝ)) * (2 * T)^4 := by gcongr
      _ = 24960 * ((w : ℝ)^4130 * T^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRemainder (by norm_num)
  exact (tagMajorant_le_common_density hY₀ hYw (by omega : w ≤ n + 8)).trans (add_le_add hMain hErr)

theorem smallCompositeWeight_le_common_density {n w Y : ℕ} (hY : 0 < Y) (hYw : Y ≤ w)
    (hwB : w ≤ n + 8) (S : Finset ℕ) (hS : ∀ q ∈ S, candidateConditions n w q) :
    smallCompositeWeight S Y ≤
      1536 * (n : ℝ) * commonDensity n w * Real.log ((n + 8 : ℕ) : ℝ)^3 * Real.log Y +
        4 * (64 * commonDensity n w + (w : ℝ)^4128) * ((Y : ℝ) + 1) * ((w : ℝ) + 2) *
          Real.log ((n + 8 : ℕ) : ℝ)^4 :=
  (true_small_sum_le hYw S hS).trans (tagMajorant_le_common_density hY hYw hwB)

/-- The lower bound for the same Euler product absorbs the entire row error.
    The scale threshold is uniform in both cutoff exponents and the target. -/
theorem eventually_tagMajorant_common_density {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (ξ θ : ℝ), 0 ≤ θ → θ ≤ ξ → ξ ≤ 1 / 8192 →
      ∀ n, X ≤ n → n ≤ 2 * X →
        let w := ⌊(X : ℝ)^ξ⌋₊
        let Y := ⌊(X : ℝ)^θ⌋₊
        tagMajorant n w Y ≤ (4096 * θ + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 := by
  have hMax := @eventually_row_remainder (1 / 8192 : ℝ) le_rfl
  filter_upwards [hMax, eventually_remainder_relative hε, eventually_log_near_X,
    eventually_ge_atTop (1 : ℕ)] with X hMax hRel hLog hX
  intro ξ θ hθ hθξ hξ n hN hN' w Y
  have hξ' : ξ ≤ 1 := by linarith only [hξ]
  have hW := power_floor_le_scale hX hξ'
  let wMax := ⌊(X : ℝ) ^ (1 / 8192 : ℝ)⌋₊
  have hWmax : w ≤ wMax := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hξ)
  have hRem : (w : ℝ)^4130 * Real.log (X : ℝ)^4 ≤ (X : ℝ)^(2 / 3 : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hWmax) 4130)
      (pow_nonneg (Real.log_natCast_nonneg _) _)).trans hMax
  calc
    _ ≤ 4096 * θ * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 +
        24960 * (X : ℝ)^(2 / 3 : ℝ) :=
      tagMajorant_at_power_scale hX hN hN' hθ hθξ hξ' (hLog n hN') hRem
    _ ≤ 4096 * θ * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 +
        ε * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 :=
      add_le_add le_rfl (hRel n w hW)
    _ = _ := by ring

theorem eventually_smallCompositeWeight_common_density {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (ξ θ : ℝ), 0 ≤ θ → θ ≤ ξ → ξ ≤ 1 / 8192 →
      ∀ n, X ≤ n → n ≤ 2 * X →
        let w := ⌊(X : ℝ)^ξ⌋₊
        let Y := ⌊(X : ℝ)^θ⌋₊
        ∀ S : Finset ℕ, (∀ q ∈ S, candidateConditions n w q) →
          smallCompositeWeight S Y ≤
            (4096 * θ + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 := by
  filter_upwards [eventually_tagMajorant_common_density hε, eventually_ge_atTop (1 : ℕ)]
    with X hUpper hX
  intro ξ θ hθ hθξ hξ n hN hN' w Y S hS
  have hYw : Y ≤ w := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hθξ)
  exact (true_small_sum_le hYw S hS).trans (hUpper ξ θ hθ hθξ hξ n hN hN')

/-- A strictly positive power cutoff can have any prescribed relative cost. -/
theorem eventually_smallCompositeWeight_epsilon {ξ ε : ℝ} (hξ : 0 < ξ)
    (hξ' : ξ ≤ 1 / 8192) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ξ ∧
      ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
        let w := ⌊(X : ℝ)^ξ⌋₊
        let Y := ⌊(X : ℝ)^θ⌋₊
        ∀ S : Finset ℕ, (∀ q ∈ S, candidateConditions n w q) →
          smallCompositeWeight S Y ≤ ε * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 := by
  let θ := min ξ (ε / 8192)
  have hθ : 0 < θ := lt_min hξ (by positivity)
  have hθξ : θ ≤ ξ := min_le_left ..
  have hθe : θ ≤ ε / 8192 := min_le_right ..
  refine ⟨θ, hθ, hθξ, ?_⟩
  filter_upwards [eventually_smallCompositeWeight_common_density (half_pos hε)] with X hUpper
  intro n hN hN' w Y S hS
  apply (hUpper ξ θ hθ.le hθξ hξ' n hN hN' S hS).trans
  have hCoef : 4096 * θ + ε / 2 ≤ ε := by linarith only [hθe]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (Nat.cast_nonneg X))
      (commonDensity_bounds n w).1) (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem candidateConditions_of_data {X n q w : ℕ} (h : CandidateData X n q w) :
    candidateConditions n w q :=
  ⟨h.le_target, h.mod_six, h.square_cut, h.anchor_clean, h.shift_squarefree.1, h.shift_squarefree.2⟩

/-- On the original target window, use the existing physical squarefree
    candidates themselves, or any subset chosen from them. -/
theorem eventually_physical_smallCompositeWeight_epsilon {β ξ ε : ℝ} (hβ : 0 < β)
    (hξ : 0 < ξ) (hξ' : ξ ≤ min (β / 2) (1 / 8192)) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ ξ ∧
      ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
        let w := ⌊(X : ℝ)^ξ⌋₊
        let Y := ⌊(X : ℝ)^θ⌋₊
        ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
          smallCompositeWeight S Y ≤ ε * (X : ℝ) * commonDensity n w * Real.log (X : ℝ)^4 := by
  obtain ⟨θ, hθ, hθξ, hUpper⟩ := eventually_smallCompositeWeight_epsilon hξ
    (hξ'.trans (min_le_right ..)) hε
  refine ⟨θ, hθ, hθξ, ?_⟩
  filter_upwards [hUpper, eventually_ge_atTop (120 : ℕ)] with X hUpper hX
  intro n hn z w Y S hS
  have hI := mem_Icc.mp (mem_filter.mp hn).1
  exact hUpper n (by omega) hI.2 S
    (fun q hq => candidateConditions_of_data (mem_candidate hX hβ hξ' (hS hq)))

#print axioms retained_le_commonDensity
#print axioms tagMajorant_le_common_density
#print axioms commonDensity_inverse_log_lower
#print axioms tagMajorant_at_power_scale
#print axioms smallCompositeWeight_le_common_density
#print axioms eventually_smallCompositeWeight_common_density
#print axioms eventually_physical_smallCompositeWeight_epsilon

end
end Chen39CofactorCommonDensity
