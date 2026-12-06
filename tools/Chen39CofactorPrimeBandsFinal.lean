import Chen39CofactorPrimeBands

/-! Removing a thin factor band preserves the true left Chen endpoint and
    the same prime right cofactor. -/
namespace Chen39CofactorPrimeBands

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary QuantRowsToJoint39Assembly
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorPrimeSieve
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

noncomputable def survivors (X T Z w : ℕ) (a b : ℝ) : Finset ℕ :=
  (fullSquarefreeChen X T Z w).filter fun q => ¬ ∃ r ∈ factorBand X a b, r ∣ q + 6

theorem survivors_subset (X T Z w : ℕ) (a b : ℝ) :
    survivors X T Z w a b ⊆ fullSquarefreeChen X T Z w := filter_subset ..

private theorem factor_band_upper {X r : ℕ} {a b : ℝ} (hr : r ∈ factorBand X a b) :
    r.Prime ∧ r ≤ powerFloor X b :=
  let h := Nat.mem_primesLE.mp (mem_sdiff.mp hr).1
  ⟨h.2, h.1⟩

private theorem factor_band_lower {X r : ℕ} {a b : ℝ} (hr : r ∈ factorBand X a b) :
    powerFloor X a < r := by
  by_contra! h
  exact (mem_sdiff.mp hr).2 (Nat.mem_primesLE.mpr ⟨h, (factor_band_upper hr).1⟩)

private theorem factor_band_card (X : ℕ) (a b : ℝ) :
    (factorBand X a b).card ≤ powerFloor X b := by
  calc
    _ ≤ (Icc 1 (powerFloor X b)).card := by
      apply card_le_card
      intro r hr
      obtain ⟨hp,h⟩ := factor_band_upper hr
      exact mem_Icc.mpr ⟨hp.one_lt.le,h⟩
    _ = _ := by simp

private theorem cofactor_large {X T Z w q : ℕ} {d : ℝ}
    (hX : 1 ≤ X) (hd' : d ≤ 1 / 24) (hGrow : (2 : ℝ) < (X : ℝ) ^ (3 * d))
    (hq : q ∈ survivors X T Z w (1 / 3 - d) (1 / 3 + d)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ q + 6 ∧ (X : ℝ) ^ (1 / 3 + d) < (r : ℝ) := by
  let a : ℝ := 1 / 3 - d
  let b : ℝ := 1 / 3 + d
  let t := q + 6
  have hA : 0 ≤ a := by dsimp [a]; linarith only [hd']
  have hXr : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hXr
  obtain ⟨hS,hBand⟩ := mem_filter.mp hq
  have hRight := (mem_filter.mp (mem_filter.mp hS).1).1
  obtain ⟨_, _, _, _, hΩ, _, u, hu, _, _, _, hqU⟩ := mem_filter.mp hRight
  have hU := (mem_Ioc.mp hu).1
  have hLowerNat : X ≤ 2 * t := by dsimp [t]; omega
  have hLower : (X : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hLowerNat
  have hOne : 1 ≤ powerFloor X a := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hXr hA)
  by_contra hNo
  have hSmall : ∀ r ∈ t.primeFactorsList, r ≤ powerFloor X a := by
    intro r hr
    have hP := Nat.prime_of_mem_primeFactorsList hr
    have hD := Nat.dvd_of_mem_primeFactorsList hr
    have hB : (r : ℝ) ≤ (X : ℝ)^b := le_of_not_gt fun h => hNo ⟨r,hP,hD,h⟩
    by_contra! hR
    apply hBand
    refine ⟨r, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hB,hP⟩, ?_⟩, hD⟩
    exact fun hm => (not_le_of_gt hR) (Nat.mem_primesLE.mp hm).1
  have ht : t ≠ 0 := by dsimp [t]; omega
  have hProduct : t ≤ (powerFloor X a) ^ t.primeFactorsList.length :=
    (Nat.prod_primeFactorsList ht).symm.le.trans (List.prod_le_pow_length _ _ hSmall)
  have hPow : (t : ℝ) ≤ ((powerFloor X a : ℕ) : ℝ)^3 := by
    exact_mod_cast hProduct.trans (pow_le_pow_right' hOne hΩ)
  have ht' : (t : ℝ) ≤ (X : ℝ)^(3 * a) := calc
    _ ≤ ((powerFloor X a : ℕ) : ℝ)^3 := hPow
    _ ≤ ((X : ℝ)^a)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3
    _ = _ := by
      rw [mul_comm 3 a]
      simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast (Nat.cast_nonneg X) a 3).symm
  have hExp : 3 * a + 3 * d = 1 := by dsimp [a]; ring
  have hStrict : 2 * (X : ℝ)^(3 * a) < (X : ℝ) := calc
    _ < (X : ℝ)^(3 * a) * (X : ℝ)^(3 * d) := by
      rw [mul_comm (2 : ℝ)]
      exact mul_lt_mul_of_pos_left hGrow (Real.rpow_pos_of_pos hXpos _)
    _ = _ := by rw [← Real.rpow_add hXpos, hExp, Real.rpow_one]
  linarith only [hLower, ht', hStrict]

private theorem factor_band_roundoff {X w : ℕ} {a b : ℝ} (hX : 1 ≤ X)
    (hb : b ≤ 3 / 8) (hw : w ≤ powerFloor X (1 / 500000)) :
    ((factorBand X a b).card : ℝ) * (((w ^ (8 * (256 + 2)) : ℕ) : ℝ)^2) ≤ (X : ℝ)^(1 / 2 : ℝ) := by
  have hXr : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hXr
  have hCard : ((factorBand X a b).card : ℝ) ≤ (X : ℝ)^b :=
    (Nat.cast_le.mpr (factor_band_card X a b)).trans (Nat.floor_le (by positivity))
  have hwR : (w : ℝ) ≤ (X : ℝ)^(1 / 500000 : ℝ) :=
    (Nat.cast_le.mpr hw).trans (Nat.floor_le (by positivity))
  have hPow : (((w ^ (8 * (256 + 2)) : ℕ) : ℝ)^2) ≤ (X : ℝ)^(4128 / 500000 : ℝ) := calc
    _ = (w : ℝ)^4128 := by rw [Nat.cast_pow, ← pow_mul]
    _ ≤ ((X : ℝ)^(1 / 500000 : ℝ))^4128 := pow_le_pow_left₀ (Nat.cast_nonneg w) hwR 4128
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      norm_num
  calc
    _ ≤ (X : ℝ)^b * (X : ℝ)^(4128 / 500000 : ℝ) :=
      mul_le_mul hCard hPow (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
    _ ≤ _ := by
      rw [← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hXr (by linarith only [hb])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
set_option exponentiation.threshold 4128 in
/-- The same targets and the same witnesses admit a fixed positive gain
    beyond the cube-root exponent for a prime factor of the right shift. -/
theorem large_factor_cofactor_chens_of_richert_supply
    (hRichert : RichertSupply (1 / 500000)) :
    ∃ (Q : ℕ) (c ρ d : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < d ∧ d ≤ 1 / 24 ∧
      ∀ᶠ X : ℕ in atTop,
        let B := 3 * scale X
        let w := smallCut B Q
        let Z := powerFloor X (1 / 500000)
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let S := survivors X T Z w (1 / 3 - d) (1 / 3 + d)
            c * (X : ℝ) * density (rightRoots T) w ≤ (S.card : ℝ) ∧
            ((fullSquarefreeChen X T Z w).card : ℝ) / 2 ≤ (S.card : ℝ) ∧
            ∀ q ∈ S, ∃ r : ℕ, r.Prime ∧ r ∣ q + 6 ∧ (X : ℝ)^(1 / 3 + d) < (r : ℝ) := by
  obtain ⟨Q,c,ρ,hα,hc,hρ,hρ',hMain⟩ :=
    squarefree_cofactor_chens_of_richert_supply (by norm_num) (by norm_num) hRichert
  obtain ⟨A,hA,hD⟩ := eventually_density_log
  let d : ℝ := min (1 / 24) (c / 1024)
  let a : ℝ := 1 / 3 - d
  let b : ℝ := 1 / 3 + d
  have hd : 0 < d := lt_min (by norm_num) (div_pos hc (by norm_num))
  have hd' : d ≤ 1 / 24 := min_le_left ..
  have hdc : d ≤ c / 1024 := min_le_right ..
  have ha' : (7 : ℝ) / 24 ≤ a := by dsimp [a]; linarith only [hd']
  have ha : 0 < a := by linarith only [ha']
  have hab : a ≤ b := by dsimp [a,b]; linarith only [hd]
  have hb : b ≤ 3 / 8 := by dsimp [b]; linarith only [hd']
  have hRec := eventually_factor_band_reciprocal ha hab (div_pos hc (by norm_num : (0 : ℝ) < 128))
  have hGrow := ((tendsto_rpow_atTop (mul_pos (by norm_num : (0 : ℝ) < 3) hd)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 2
  have hCut := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  have hAbs := Chen39CofactorChenSquarefree.eventually_absorb
    (α := 1 / 2) (by norm_num) hA (div_pos hc (by norm_num : (0 : ℝ) < 2))
  refine ⟨Q,c/2,ρ,d,hα,by positivity,hρ,hρ',hd,hd',?_⟩
  filter_upwards [hMain, Chen39CofactorChenTransfer.scale_tends.eventually hD, hRec, hGrow, hCut, hAbs,
    eventually_ge_atTop (480 : ℕ)] with X hMain hD hRec hGrow hCut hAbs hX B w Z
  obtain ⟨hW₁,hW₂,E,hE,hMain⟩ := hMain
  refine ⟨hW₁,hW₂,E,hE,?_⟩
  intro T hT hGood
  let S := fullSquarefreeChen X T Z w
  let P := factorBand X a b
  let V := density (rightRoots T) w
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hXB : X ≤ B := by dsimp only [B, scale]; omega
  have hB : B ≤ 2 * X := by dsimp only [B, scale]; omega
  have hZ : Z ≤ X := by
    unfold Z powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1 : ℝ) / 500000 ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hWB := hW₂.trans (hZ.trans hXB)
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hSupport : S ⊆ sifted (rightRoots T) w 0 B :=
    full_squarefree_subset_sifted hW₂ (by dsimp only [B]; omega)
  have hPrimes (r : ℕ) (hr : r ∈ P) : r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B := by
    obtain ⟨hP,hU⟩ := factor_band_upper hr
    have hLow := factor_band_lower hr
    have hwA : w ≤ powerFloor X a := hW₂.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith only [ha'] : (1 : ℝ)/500000 ≤ a)))
    have hEight : 8 ≤ powerFloor X a := Nat.le_floor (by exact_mod_cast hCut)
    have hBound : powerFloor X b ≤ X := by
      unfold powerFloor
      simpa only [Nat.floor_natCast] using Nat.floor_mono
        ((Real.rpow_le_rpow_of_exponent_le hX₁ (hb.trans (by norm_num))).trans_eq (Real.rpow_one _))
    exact ⟨hP, hwA.trans_lt hLow, by omega, hU.trans (hBound.trans hXB)⟩
  have hSRec : (∑ r ∈ P, 1 / (r : ℝ)) ≤ c / 64 := by
    have hA' : (b-a)/a ≤ 8*d := (div_le_iff₀ ha).mpr (by
      have he : b-a=2*d := by dsimp [a,b]; ring
      rw [he]
      have hQuarter : (1 : ℝ) / 4 ≤ a := by linarith only [ha']
      have h := mul_le_mul_of_nonneg_left hQuarter (show 0 ≤ 8*d by positivity)
      linarith only [h])
    have hRec' : (∑ r ∈ P, 1 / (r : ℝ)) ≤ (b-a)/a+c/128 := hRec
    linarith only [hA',hRec',hdc]
  have hMainLoss : 8 * (B : ℝ) * V * (∑ r ∈ P, 1 / (r : ℝ)) ≤ (c/4) * (X : ℝ) * V := calc
    _ ≤ 8 * (B : ℝ) * V * (c/64) := mul_le_mul_of_nonneg_left hSRec (by positivity)
    _ = (c/8) * (B : ℝ) * V := by ring
    _ ≤ (c/8) * (2 * (X : ℝ)) * V := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by positivity)) hV
    _ = _ := by ring
  have hUnit : (X : ℝ)^(1 / 2 : ℝ) ≤ (64 / (1/2:ℝ) + 12) * (X : ℝ)^(1 - 1/2 : ℝ) := by
    norm_num
    linarith only [Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ)]
  have hAux : (X : ℝ)^(1 / 2 : ℝ) ≤ (c/4) * (X : ℝ) * (A / Real.log (B : ℝ)^6) := by
    have h := hUnit.trans hAbs
    simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using h
  have hRound : (P.card : ℝ) * (((w ^ (8 * (256 + 2)) : ℕ) : ℝ)^2) ≤ (c/4) * (X : ℝ) * V :=
    (factor_band_roundoff (a := a) ((by decide : 1 ≤ 480).trans hX) hb hW₂).trans
      (hAux.trans (mul_le_mul_of_nonneg_left (hD T w hWB) (by positivity)))
  have hLoss : ((hitsBand S P).card : ℝ) ≤ (c/2) * (X : ℝ) * V := calc
    _ ≤ _ := hits_band_upper hSupport hPrimes
    _ ≤ _ := add_le_add hMainLoss hRound
    _ = _ := by ring
  have hPart : ((hitsBand S P).card : ℝ) +
      ((survivors X T Z w a b).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => ∃ r ∈ P, r ∣ q + 6)
  have hC : c * (X : ℝ) * V ≤ (S.card : ℝ) := (hMain T hT hGood).1
  refine ⟨?_,?_,fun q hq => cofactor_large ((by decide : 1 ≤ 480).trans hX) hd' hGrow hq⟩
  · linarith only [hLoss,hPart,hC]
  · linarith only [hLoss,hPart,hC]

#print axioms survivors_subset
#print axioms large_factor_cofactor_chens_of_richert_supply

end Chen39CofactorPrimeBands
