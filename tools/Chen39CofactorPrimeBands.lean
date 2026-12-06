import Chen39CofactorChenSquarefree
import ChenSixUpper39
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-! A prime-factor interval is removed on the same genuine one-sided
    Chen candidates, at their actual target-dependent six-root density. -/

namespace Chen39CofactorPrimeBands

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open Chen39CofactorChenCore Chen39CofactorChenSquarefree ChenSixUpper39
open scoped Classical Topology

open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

noncomputable def hitsBand (S P : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ∃ r ∈ P, r ∣ q + 6

noncomputable def factorBand (X : ℕ) (a b : ℝ) : Finset ℕ :=
  (powerFloor X b).primesLE \ (powerFloor X a).primesLE

theorem full_squarefree_subset_sifted {X T Z w B : ℕ} (hZ : w ≤ Z)
    (hB : 2 * scale X ≤ B) :
    fullSquarefreeChen X T Z w ⊆ sifted (rightRoots T) w 0 B := by
  intro q hq
  obtain ⟨hRight, hqT, _, _, hp₀, hp₂⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hR := right_clean_of_cofactor hZ hRight
  have hqB := (mem_Ioc.mp (cofactor_right_block X Z hRight)).2.trans hB
  apply (mem_sifted_rightRoots_iff hqT).mpr
  refine ⟨hqB, ?_⟩
  intro p hp h7
  obtain ⟨h₀,h₂,h₆,h₈⟩ := hR p hp h7
  exact ⟨h₀, h₂, h₆, h₈, hp₀ p hp, hp₂ p hp⟩

set_option maxHeartbeats 800000 in
/-- Marking one prime factor costs its reciprocal in the actual six-root
    density. The whole band pays one explicit rounding term per mark. -/
theorem hits_band_upper {T B w : ℕ} {S P : Finset ℕ}
    (hS : S ⊆ sifted (rightRoots T) w 0 B)
    (hP : ∀ r ∈ P, r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B) :
    ((hitsBand S P).card : ℝ) ≤
      8 * (B : ℝ) * density (rightRoots T) w * (∑ r ∈ P, 1 / (r : ℝ)) +
        (P.card : ℝ) * (((w ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2) := by
  let V := density (rightRoots T) w
  let G := (((w ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2)
  let A := fun r : ℕ => S.filter (fun q => r ∣ q + 6)
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hOne (r : ℕ) (hr : r ∈ P) : ((A r).card : ℝ) ≤ 8 * (B : ℝ) * V * (1 / (r : ℝ)) + G := by
    obtain ⟨hPrime, hw, h7, hB⟩ := hP r hr
    have hCoprime : r.Coprime (primorial w) := hPrime.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hw) (hPrime.dvd_primorial_iff.mp h))
    have hSub : A r ⊆ (sifted (rightRoots T) w 0 B).filter (fun q => q ≡ r - 6 [MOD r]) := by
      intro q hq
      obtain ⟨hq, hd⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hS hq, ?_⟩
      have he : q + 6 ≡ r [MOD r] := (Nat.modEq_zero_iff_dvd.mpr hd).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl r)).symm
      apply Nat.ModEq.add_right_cancel' 6
      rwa [Nat.sub_add_cancel (show 6 ≤ r by omega)]
    have hDiv : ((B / r : ℕ) : ℝ) + 1 ≤ 2 * ((B : ℝ) / (r : ℝ)) := by
      have ha := Nat.cast_div_le (α := ℝ) (m := B) (n := r)
      have hb : (1 : ℝ) ≤ (B : ℝ) / (r : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hPrime.pos)).mpr (Nat.cast_le.mpr hB)
      linarith only [ha, hb]
    calc
      _ ≤ _ := Nat.cast_le.mpr (card_le_card hSub)
      _ ≤ _ := sifted_progression_coprime_six (rightRoots T) w B (r - 6) r hCoprime (rightRoots_local T)
      _ ≤ (4 * (2 * ((B : ℝ) / (r : ℝ)))) * V + G :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDiv (by norm_num : (0 : ℝ) ≤ 4)) hV) (le_refl G)
      _ = _ := by ring
  have hSet : hitsBand S P = P.biUnion A := by
    ext q
    simp only [hitsBand, A, mem_filter, mem_biUnion]
    tauto
  calc
    _ ≤ ∑ r ∈ P, ((A r).card : ℝ) := by
      rw [hSet]
      exact_mod_cast card_biUnion_le (s := P) (t := A)
    _ ≤ ∑ r ∈ P, (8 * (B : ℝ) * V * (1 / (r : ℝ)) + G) := sum_le_sum hOne
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, V, G]

/-- The first Mertens estimate suffices for arbitrarily thin fixed
    exponent intervals, so no unidentified band constant is needed. -/
theorem eventually_factor_band_reciprocal {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r ∈ factorBand X a b, 1 / (r : ℝ)) ≤ (b - a) / a + ε := by
  obtain ⟨C,hC,hErr⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (2 * C / (a * ε))
  filter_upwards [hLog,eventually_ge_atTop (3 : ℕ)] with X hLog hX
  let lo := powerFloor X a
  let hi := powerFloor X b
  let L := Real.log (X : ℝ)
  let P := factorBand X a b
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hαLog : 0 < a * L := mul_pos ha hL
  have hRpow (e : ℝ) (he : 0 ≤ e) : 1 ≤ (X : ℝ)^e := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hX₁ he
  have hSub : lo.primesLE ⊆ hi.primesLE := by
    intro p hp
    obtain ⟨hle,hPr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX₁ hab)),hPr⟩
  have heLow := (abs_le.mp (hErr ((X : ℝ)^a) (hRpow a ha.le))).1
  have heHigh := (abs_le.mp (hErr ((X : ℝ)^b) (hRpow b (ha.le.trans hab)))).2
  rw [Real.log_rpow hX₀] at heLow heHigh
  have hLogSum : (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ (b - a) * L + 2 * C := by
    have h := sum_sdiff hSub (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))
    change (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ p ∈ lo.primesLE, Real.log (p : ℝ) / (p : ℝ)) =
        (∑ p ∈ hi.primesLE, Real.log (p : ℝ) / (p : ℝ)) at h
    change -C ≤ (∑ p ∈ lo.primesLE, Real.log (p : ℝ) / (p : ℝ)) - a*L at heLow
    change (∑ p ∈ hi.primesLE, Real.log (p : ℝ) / (p : ℝ)) - b*L ≤ C at heHigh
    linarith only [h, heLow, heHigh]
  have hEvery (r : ℕ) (hr : r ∈ P) : a * L * (1 / (r : ℝ)) ≤ Real.log (r : ℝ) / (r : ℝ) := by
    obtain ⟨hr, hLower⟩ := mem_sdiff.mp hr
    have hPrime := Nat.prime_of_mem_primesLE hr
    have hFloor : lo < r := by
      by_contra! hh
      exact hLower (Nat.mem_primesLE.mpr ⟨hh,hPrime⟩)
    have hr' : (X : ℝ)^a ≤ r := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hFloor)
    have hMono := Real.log_le_log (Real.rpow_pos_of_pos hX₀ _) hr'
    rw [Real.log_rpow hX₀] at hMono
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hMono (Nat.cast_nonneg _)
  have h := (sum_le_sum hEvery).trans hLogSum
  rw [← mul_sum] at h
  change (∑ p ∈ P, 1 / (p : ℝ)) ≤ (b - a) / a + ε
  apply le_of_mul_le_mul_left _ hαLog
  have hE : 2 * C ≤ L * (a * ε) := (div_le_iff₀ (mul_pos ha hε)).mp hLog
  nlinarith only [h, hE, show a * L * ((b - a) / a + ε) = (b - a) * L + L * (a * ε) by
    field_simp [ha.ne']]

#print axioms hits_band_upper
#print axioms eventually_factor_band_reciprocal

end Chen39CofactorPrimeBands
