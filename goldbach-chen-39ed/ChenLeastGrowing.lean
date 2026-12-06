import ChenLeastSparse
import ChenGapSixUpper

/-!
The exclusion modulus for the least genuine right endpoint has logarithm
bounded by O(q / log q). This gives an almost-linear count on a growing
range of prescribed endpoints.
-/

namespace ChenLeastGrowing

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenLeastRightEndpoint
open ChenLeastSparse ChenGapSixUpper
open scoped Classical Topology

/-- The logarithmic cost of killing all earlier genuine right endpoints. -/
theorem sparse_modulus_cost :
    ∃ H : ℝ, 0 < H ∧ ∀ q : ℕ, q % 6 = 5 →
      Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ H * q := by
  obtain ⟨K, hK, hpairs⟩ := gap_six_capacity
  let A := Real.log 6 + 1 + K
  have hSix : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hA : 0 < A := by dsimp [A]; linarith
  have hEvent : ∀ᶠ q : ℕ in atTop, q % 6 = 5 →
      Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ A * q := by
    filter_upwards [hpairs, eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1)] with q hPair hLog hq
    have hq₀ : 0 < q := by omega
    have hx : (0 : ℝ) < q := Nat.cast_pos.mpr hq₀
    have hL : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
    have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos hq₀)
    have hSub : smallerEndpoints q ⊆ primePairs q := by
      intro s hs
      obtain ⟨hsq, h₁, h₂⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hsq, h₁.1, h₂.1⟩
    have hNum := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub) :
      ((smallerEndpoints q).card : ℝ) ≤ ((primePairs q).card : ℝ)) (sq_nonneg (Real.log (q : ℝ)))
    have hSize : (sparseModulus q : ℝ) ≤ 6 * (q : ℝ) ^ (1 + (smallerEndpoints q).card) := by
      exact_mod_cast sparseModulus_le q hq
    have hCost := Real.log_le_log hD hSize
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx.ne'), Real.log_pow, Nat.cast_add, Nat.cast_one] at hCost
    have hPlus := mul_le_mul_of_nonneg_right hCost hL
    have hNlog : Real.log (q : ℝ) ≤ scaleLog q :=
      (Real.log_le_log hx (by exact_mod_cast (show q ≤ 3 * q by omega))).trans (scale_log_ge_block_log q)
    have hSq : Real.log (q : ℝ) ^ 2 ≤ q := by
      simpa only [Real.rpow_one, one_mul] using (pow_le_pow_left₀ hL hNlog 2).trans hLog
    have hSingle := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one)) hSix
    dsimp only [A]
    linarith only [hPlus, hSingle, hSq, hNum, hPair]
  obtain ⟨T, hT⟩ := eventually_atTop.mp hEvent
  let F : ℕ → ℝ := fun q => max 0 (Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ))
  let H := max A (∑ t ∈ range T, F t)
  have hH : 0 < H := hA.trans_le (le_max_left _ _)
  refine ⟨H, hH, ?_⟩
  intro q hq
  by_cases hLarge : T ≤ q
  · exact (hT q hLarge hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg q))
  have hOne : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  calc
    _ ≤ F q := le_max_right _ _
    _ ≤ ∑ t ∈ range T, F t := single_le_sum (s := range T) (f := F)
      (fun i _ => le_max_left _ _) (mem_range.mpr (lt_of_not_ge hLarge) : q ∈ range T)
    _ ≤ H := le_max_right _ _
    _ ≤ H * q := le_mul_of_one_le_right hH.le hOne

private theorem fits_modulus {H b : ℝ} (hH : 0 < H) (hb : 0 < b)
    (hcost : ∀ q : ℕ, q % 6 = 5 → Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) ≤ H * q) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q % 6 = 5 →
      (q : ℝ) ≤ (b / (2 * H)) * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) →
      (sparseModulus q : ℝ) ≤ (X : ℝ) ^ b := by
  have hLogAt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hHalfAt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hLogAt
  filter_upwards [eventually_ge_atTop (2 : ℕ), hHalfAt.eventually_ge_atTop (H / b)]
    with X hX hBase q hq hRange
  let L := Real.log (X : ℝ)
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hQL : 1 ≤ Real.log (q : ℝ) := by
    have hfour : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
    have hTwo := Real.log_two_gt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hfour
    linarith
  have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  have hDLog : 0 ≤ Real.log (sparseModulus q : ℝ) := Real.log_natCast_nonneg _
  have hTotal := hcost q hq
  have hUpper : Real.log (sparseModulus q : ℝ) ≤ b * L := by
    by_cases hLow : (q : ℝ) ≤ L ^ (1 / 2 : ℝ)
    · have hC : H ≤ b * L ^ (1 / 2 : ℝ) := by
        rw [mul_comm b]
        exact (div_le_iff₀ hb).mp hBase
      have hSquare : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
        rw [← Real.rpow_add hL]; norm_num
      calc
        _ ≤ Real.log (sparseModulus q : ℝ) * Real.log (q : ℝ) := le_mul_of_one_le_right hDLog hQL
        _ ≤ H * (q : ℝ) := hTotal
        _ ≤ (b * L ^ (1 / 2 : ℝ)) * (L ^ (1 / 2 : ℝ)) :=
          mul_le_mul hC hLow (Nat.cast_nonneg _) (by positivity)
        _ = b * L := by rw [mul_assoc, hSquare]
    · have hLower := Real.log_le_log (Real.rpow_pos_of_pos hL (1 / 2)) (le_of_not_ge hLow)
      rw [Real.log_rpow hL] at hLower
      have h₁ := mul_le_mul_of_nonneg_left hRange hH.le
      have h₂ := mul_le_mul_of_nonneg_left hLower (mul_nonneg hb.le hL.le)
      have hEq : H * (b / (2 * H) * L * Real.log L) = b * L * ((1 / 2 : ℝ) * Real.log L) := by
        field_simp [hH.ne']
      change H * (q : ℝ) ≤ H * (b / (2 * H) * L * Real.log L) at h₁
      rw [hEq] at h₁
      exact le_of_mul_le_mul_right (hTotal.trans (h₁.trans h₂)) (zero_lt_one.trans_le hQL)
  apply (Real.log_le_log_iff hD (Real.rpow_pos_of_pos hx b)).mp
  simpa only [Real.log_rpow hx] using hUpper

/-- For any fixed positive loss in the exponent, a uniform supply of targets
has the prescribed least right endpoint up to order log X times log log X. -/
theorem least_right_almost_linear (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ c * Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) →
      q % 6 = 5 → IsChen q → IsChen (q + 6) →
      (X : ℝ) ^ (1 - ε) ≤ ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, ht, _, hC, T, hCount⟩ := least_right_sparse
  obtain ⟨H, hH, hcost⟩ := sparse_modulus_cost
  let b := min θ (ε / 4)
  have hb : 0 < b := lt_min ht (by positivity)
  have hGap : 0 < ε - 2 * b := by linarith only [min_le_right θ (ε / 4), hε]
  refine ⟨b / (2 * H), div_pos hb (by positivity), eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max T 2), fits_modulus hH hb hcost,
    eventually_scale_log_pow_le 2 hGap hC] with X hX hFit hLog
  intro q hRange hq hP hS
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx₁
  have hd := hFit q hq hRange
  have hθRange := hd.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (min_le_left θ (ε / 4)))
  have hD : (0 : ℝ) < sparseModulus q := Nat.cast_pos.mpr (sparseModulus_pos (by omega))
  refine le_trans ?_ (hCount X ((le_max_left T 2).trans hX) q hθRange hq hP hS)
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (scale_log_pos X)))).mpr
  have hSq : (sparseModulus q : ℝ) ^ 2 ≤ (X : ℝ) ^ (b * 2) := by
    simpa using (pow_le_pow_left₀ hD.le hd 2).trans_eq (Real.rpow_mul_natCast hx.le b 2).symm
  calc
    _ ≤ (X : ℝ) ^ (1 - ε) * ((X : ℝ) ^ (b * 2) * (C * (X : ℝ) ^ (ε - 2 * b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSq hLog (sq_nonneg _) (by positivity)) (by positivity)
    _ = C * ((X : ℝ) ^ (1 - ε) * (X : ℝ) ^ (b * 2) * (X : ℝ) ^ (ε - 2 * b)) := by ring
    _ = C * X := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; ring_nf; simp

end ChenLeastGrowing
