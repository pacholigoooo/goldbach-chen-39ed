import Chen39CofactorCommonDensity
import ChenPrimeBandHarmonics

namespace ChenAllBandFinite

open Finset Chen39SmallCofactorRows Chen39CofactorCommonDensity ChenPrimeBandHarmonics
open scoped Classical

open private Chen39SmallCofactorRows.tag_nonneg Chen39SmallCofactorRows.tag_pos
  Chen39SmallCofactorRows.tag_harmonic Chen39SmallCofactorRows.log_mono_nat
  from Chen39SmallCofactorRows

noncomputable def bandTagMajorant (n w L U : ℕ) : ℝ :=
  4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 *
    ∑ rs ∈ primeBand L U ×ˢ tags w,
      (Real.log (rs.1 : ℝ) * tagWeight (n + 8) rs.2) * tagCount n w rs.1 rs.2

private theorem tags_log_sum_le {w B : ℕ} (hw : 1 ≤ w) (hwB : w ≤ B) :
    (∑ s ∈ tags w, tagWeight B s) ≤ (w : ℝ) * Real.log (B : ℝ) := by
  have hSub : tags w ⊆ Icc 1 w := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact mem_Icc.mpr ⟨le_rfl, hw⟩
    obtain ⟨hsw, hsPrime⟩ := Nat.mem_primesLE.mp hs
    exact mem_Icc.mpr ⟨hsPrime.one_lt.le, hsw⟩
  have hCard : (tags w).card ≤ w := by
    have h := card_le_card hSub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  calc
    _ ≤ ∑ _s ∈ tags w, Real.log (B : ℝ) := sum_le_sum fun s hs => by
      rcases mem_insert.mp hs with rfl | hs
      · simp [tagWeight]
      obtain ⟨hsw, hsPrime⟩ := Nat.mem_primesLE.mp hs
      rw [tagWeight, ite_eq_right hsPrime.ne_one]
      exact Chen39SmallCofactorRows.log_mono_nat hsPrime.pos (hsw.trans hwB)
    _ = ((tags w).card : ℝ) * Real.log (B : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (Real.log_natCast_nonneg _)

/-- A uniform bound on the retained densities of the labelled rows suffices.
The ordinary log sum pays the error from each label. -/
theorem finite_band_tag_majorant_of_retained_le {n w L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U)
    (hw : 1 ≤ w) (hwB : w ≤ n + 8) {V : ℝ} (hV : 0 ≤ V)
    (hDens : ∀ r ∈ primeBand L U, ∀ s ∈ tags w, r.Coprime s → retained n w (r * s) ≤ V) :
    bandTagMajorant n w L U ≤
      (48 * Real.log 4) * (n : ℝ) * V * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 *
        (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      4 * Real.log 4 * (U : ℝ) * (w : ℝ) * (4 * V + (w : ℝ) ^ 4128) *
        Real.log ((n + 8 : ℕ) : ℝ) ^ 3 := by
  let B := n + 8
  let T := Real.log (B : ℝ)
  let M := 4 * (n : ℝ) * V
  let E := 4 * V + (w : ℝ) ^ 4128
  let P := primeBand L U
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hT : 0 ≤ T := Real.log_natCast_nonneg _
  have hRow (r s : ℕ) (hr : r ∈ P) (hs : s ∈ tags w) :
      tagCount n w r s ≤ M / ((r : ℝ) * s) + E := by
    by_cases hc : r.Coprime s
    · have hrPrime := (mem_filter.mp hr).2
      rw [tagCount, ite_eq_left hc]
      exact tagged_row_upper hV hrPrime.pos (Chen39SmallCofactorRows.tag_pos hs) hc (hDens r hr s hs hc)
    · rw [tagCount, ite_eq_right hc]
      exact add_nonneg (div_nonneg hM (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hE
  have hTerm (rs : ℕ × ℕ) (hrs : rs ∈ P ×ˢ tags w) :
      (Real.log (rs.1 : ℝ) * tagWeight B rs.2) * tagCount n w rs.1 rs.2 ≤
        M * ((Real.log (rs.1 : ℝ) / (rs.1 : ℝ)) * (tagWeight B rs.2 / (rs.2 : ℝ))) +
          E * (Real.log (rs.1 : ℝ) * tagWeight B rs.2) := by
    obtain ⟨hr, hs⟩ := mem_product.mp hrs
    apply (mul_le_mul_of_nonneg_left (hRow _ _ hr hs)
      (mul_nonneg (Real.log_natCast_nonneg _) (Chen39SmallCofactorRows.tag_nonneg _ _))).trans_eq
    ring
  have hWidth : 0 ≤ 1 + Real.log (U : ℝ) - Real.log (L : ℝ) := by
    have h := Chen39SmallCofactorRows.log_mono_nat (by omega : 0 < L) hLU
    linarith only [h]
  have hRPlain : (∑ r ∈ P, Real.log (r : ℝ)) ≤ Real.log 4 * (U : ℝ) := by
    have hSub : P ⊆ U.primesLE := by
      change primeBand L U ⊆ U.primesLE
      rw [primeBand_eq_filter_primesLE]
      exact filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun r _ _ => Real.log_natCast_nonneg r)).trans
      (sum_log_primesLE_le U)
  have hHarmonic := mul_le_mul (sum_log_div_primeBand_le hL hLU)
    (Chen39SmallCofactorRows.tag_harmonic (show 0 < w by omega) hwB)
    (sum_nonneg (fun s _ => div_nonneg (Chen39SmallCofactorRows.tag_nonneg B s) (Nat.cast_nonneg _)))
    (mul_nonneg (Real.log_nonneg (by norm_num)) hWidth)
  have hPlain := mul_le_mul hRPlain (tags_log_sum_le hw hwB)
    (sum_nonneg (fun s _ => Chen39SmallCofactorRows.tag_nonneg B s)) (by positivity)
  unfold bandTagMajorant
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hTerm) (show 0 ≤ 4 * T ^ 2 by positivity)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_product, sum_product]
  simp_rw [← mul_sum, ← sum_mul]
  have hSum := add_le_add (mul_le_mul_of_nonneg_left hHarmonic hM) (mul_le_mul_of_nonneg_left hPlain hE)
  refine (mul_le_mul_of_nonneg_left hSum (show 0 ≤ 4 * T ^ 2 by positivity)).trans_eq ?_
  change 4 * T ^ 2 * (M * ((Real.log 4 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ))) * (3 * T)) +
      E * ((Real.log 4 * (U : ℝ)) * ((w : ℝ) * T))) =
    (48 * Real.log 4) * (n : ℝ) * V * T ^ 3 * (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      4 * Real.log 4 * (U : ℝ) * (w : ℝ) * E * T ^ 3
  dsimp only [M]
  ring

/-- The same target density bounds all retained products, with a fixed factor for the omissions. -/
theorem finite_band_tag_majorant_sharp {n w L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U)
    (hw : 1 ≤ w) (hwB : w ≤ n + 8) :
    bandTagMajorant n w L U ≤
      (768 * Real.log 4) * (n : ℝ) * commonDensity n w * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 *
        (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      4 * Real.log 4 * (U : ℝ) * (w : ℝ) * (64 * commonDensity n w + (w : ℝ) ^ 4128) *
        Real.log ((n + 8 : ℕ) : ℝ) ^ 3 := by
  have hDens (r : ℕ) (hr : r ∈ primeBand L U) (s : ℕ) (hs : s ∈ tags w) (_ : r.Coprime s) :
      retained n w (r * s) ≤ 16 * commonDensity n w :=
    retained_le_commonDensity n w r s (mem_filter.mp hr).2 ((mem_insert.mp hs).imp id Nat.prime_of_mem_primesLE)
  have hV : 0 ≤ 16 * commonDensity n w := mul_nonneg (by norm_num) (commonDensity_bounds n w).1
  refine (finite_band_tag_majorant_of_retained_le hL hLU hw hwB hV hDens).trans_eq ?_
  ring

theorem finite_band_tag_majorant {n w L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U)
    (hw : 1 ≤ w) (hwB : w ≤ n + 8) :
    bandTagMajorant n w L U ≤
      (768 * Real.log 4) * (n : ℝ) * commonDensity n w * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 *
        (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      256 * (U : ℝ) * (w : ℝ) * (commonDensity n w + (w : ℝ) ^ 4128) *
        Real.log ((n + 8 : ℕ) : ℝ) ^ 4 := by
  let T := Real.log ((n + 8 : ℕ) : ℝ)
  let V := commonDensity n w
  let E := (w : ℝ) ^ 4128
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hE : 0 ≤ E := pow_nonneg (Nat.cast_nonneg _) _
  have hT : 0 ≤ T := Real.log_natCast_nonneg _
  have hLog : Real.log 4 ≤ T := by
    have h := Chen39SmallCofactorRows.log_mono_nat (by decide : 0 < (4 : ℕ)) (by omega : 4 ≤ n + 8)
    simpa only [Nat.cast_ofNat] using h
  have hErr : 4 * Real.log 4 * (U : ℝ) * (w : ℝ) * (64 * V + E) * T ^ 3 ≤
      256 * (U : ℝ) * (w : ℝ) * (V + E) * T ^ 4 := by
    have hE' : 64 * V + E ≤ 64 * (V + E) := by linarith only [hE]
    calc
      _ ≤ 4 * T * (U : ℝ) * (w : ℝ) * (64 * (V + E)) * T ^ 3 := by gcongr
      _ = _ := by ring
  exact (finite_band_tag_majorant_sharp hL hLU hw hwB).trans (add_le_add le_rfl hErr)

#print axioms finite_band_tag_majorant_of_retained_le
#print axioms finite_band_tag_majorant_sharp
#print axioms finite_band_tag_majorant

end ChenAllBandFinite
