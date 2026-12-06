import ChenAllBandAsymptotic
import ChenAllBandLabels
import Chen39MiddleCofactor
import Chen39UniformFactorBand

/-!
# Composite factor bands on the hard 39ed residues

The candidate filter keeps the same squarefree right weight. On its nonzero
support the second label is five, and the six-root product changes only at
the first label.
-/

namespace Chen39ForcedFiveBand

open Finset Filter Chen39SmallCofactorRows Chen39CofactorCommonDensity
open Chen39SmallCofactorCandidates Chen39CofactorLowerTail ChenAllBandLabels
open ChenPrimeBandHarmonics ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open ChenHighBandAsymptotic ChenSquareTailLittleO
open Chen39SymmetricSquareSieve (lambdaTwo)
open QuantRowsToJoint39FourMoment (rightRoots rightRoots_local)
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg from Chen39SymmetricSquareSieve
open private ChenHighBandAsymptotic.sqrt_bound ChenHighBandAsymptotic.log_high_cut_ge
  from ChenHighBandAsymptotic
open private ChenHighBandFinite.sum_union_le_of_nonneg from ChenHighBandFinite
open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity

/-- The prime factor five is already accounted for by the wheel. -/
theorem retained_mul_five_eq (n w r : ℕ) : retained n w (r * 5) = retained n w r := by
  unfold retained
  rw [prod_filter, prod_filter]
  apply prod_congr rfl
  intro p hp
  have hpPrime := Nat.prime_of_mem_primesLE hp
  by_cases h5 : p ∣ 5
  · have hp5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5).resolve_left hpPrime.ne_one
    subst p
    simp [rightRoots, localMass]
  · simp [hpPrime.dvd_mul, h5]

theorem retained_mul_five_le (n w r : ℕ) (hr : r.Prime) :
    retained n w (r * 5) ≤ (11 / 5 : ℝ) * commonDensity n w := by
  rw [retained_mul_five_eq]
  change puncturedDensity (rightRoots n) w r ≤ (11 / 5 : ℝ) * density (rightRoots n) w
  exact puncturedDensity_prime_le hr (fun p hp => by simp [rightRoots, not_lt_of_ge hp]) (rightRoots_local n)

/-- The actual other shift has forced small label five on positive support. -/
theorem right_label_eq_five {X n q w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (h : CandidateData X n q w) (hNoFive : ¬5 ∣ q + 6) (hWeight : lambdaTwo (q + 8) ≠ 0) :
    allCoFactorTag w (q + 8) = 5 := by
  have h5P : 5 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  obtain ⟨hp, hp₂, hq, hq₂⟩ := h.anchor_clean
  have hFive : 5 ∣ q + 8 := ChenForcedFiveLambdaTwo.forced_five_of_clean_neighbours
    (Nat.sub_add_cancel h.le_target) hn (hp 5 h5P) (hp₂ 5 h5P) (hq 5 h5P) (hq₂ 5 h5P) hNoFive
  have hPositive := lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) hWeight.symm
  have hSize : w ^ 2 < q + 8 := h.square_cut.trans (by omega)
  obtain ⟨hs, _, hClean, _⟩ := mem_allCoFactorTag h.le_target hSize h.shift_squarefree.2 hPositive
  let s := allCoFactorTag w (q + 8)
  change s ∈ tags w at hs
  have hDiv : 5 ∣ s := Classical.byContradiction (fun hNot => hClean 5 h5P hNot hFive)
  rcases mem_insert.mp hs with hOne | hPrime
  · simp [hOne] at hDiv
  · exact (((Nat.dvd_prime (Nat.prime_of_mem_primesLE hPrime)).mp hDiv).resolve_left (by decide)).symm

noncomputable def hardCompositeBandWeight (S : Finset ℕ) (L U : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => ¬5 ∣ q + 6 ∧ (q + 6).primeFactorsList.length = 2 ∧
      L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U), rightWeight q

/-- The natural interval cutoffs give the existing power-band weight after deleting the factor-five branch. -/
theorem hardCompositeBandWeight_power_eq (S : Finset ℕ) (X : ℕ) (a b : ℝ) :
    hardCompositeBandWeight S (ChenAllBandAsymptotic.bandLower X a) (ChenAllBandAsymptotic.bandUpper X b) =
      Chen39UniformFactorBand.bandCompositeWeight (S.filter fun q => ¬5 ∣ q + 6) X a b := by
  unfold hardCompositeBandWeight Chen39UniformFactorBand.bandCompositeWeight
  apply sum_congr _ (fun _ _ => rfl)
  ext q
  simp only [mem_filter]
  have hr := Nat.minFac_prime (by omega : q + 6 ≠ 1)
  constructor
  · rintro ⟨hqS, hFive, hTwo, hLo, hHi⟩
    have hP : (q + 6).minFac ∈ ChenPrimeBandHarmonics.primeBand
        (ChenAllBandAsymptotic.bandLower X a) (ChenAllBandAsymptotic.bandUpper X b) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo, hHi⟩, hr⟩
    exact ⟨⟨hqS, hFive⟩, hTwo, (ChenAllBandAsymptotic.prime_mem_band_iff hr).mp hP⟩
  · rintro ⟨⟨hqS, hFive⟩, hTwo, hLo, hHi⟩
    have hP := (ChenAllBandAsymptotic.prime_mem_band_iff (X := X) (a := a) (b := b) hr).mpr ⟨hLo, hHi⟩
    exact ⟨hqS, hFive, hTwo, mem_Icc.mp (mem_filter.mp hP).1⟩

noncomputable def fiveBandMajorant (n w L U : ℕ) : ℝ :=
  (4 * Real.log 5 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2) *
    ∑ r ∈ ChenPrimeBandHarmonics.primeBand L U, Real.log (r : ℝ) * tagCount n w r 5

theorem hard_band_weight_le_majorant {X n w L U : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (S : Finset ℕ) (hS : ∀ q ∈ S, CandidateData X n q w) :
    hardCompositeBandWeight S L U ≤ fiveBandMajorant n w L U := by
  let H := S.filter (fun q => ¬5 ∣ q + 6 ∧ (q + 6).primeFactorsList.length = 2 ∧
    L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U)
  let Q := H.filter fun q => rightWeight q ≠ 0
  let P := ChenPrimeBandHarmonics.primeBand L U
  let r (q : ℕ) := (q + 6).minFac
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let C := 4 * Real.log 5 * B ^ 2
  let price (a : ℕ) := C * Real.log (a : ℝ)
  have hC : 0 ≤ C := by dsimp only [C, B]; positivity
  have hPrice (a : ℕ) : 0 ≤ price a := mul_nonneg hC (Real.log_natCast_nonneg _)
  have hLabel (q : ℕ) (hq : q ∈ Q) : r q ∈ P ∧ (r q).Coprime 5 ∧ q ∈ tagRow n w (r q) 5 ∧
      rightWeight q ≤ price (r q) := by
    obtain ⟨hqH, hNZ⟩ := mem_filter.mp hq
    obtain ⟨hqS, hNoFive, hTwo, hLow, hHigh⟩ := mem_filter.mp hqH
    have h := hS q hqS
    have hRight : lambdaTwo (q + 8) ≠ 0 := right_ne_zero_of_mul hNZ
    have hTag := right_label_eq_five hn hw h hNoFive hRight
    rcases all_cofactor_of_candidate h hTwo with hZero | ⟨hr, _, hCop, hRow, hBound⟩
    · exact (hRight hZero).elim
    · change (r q).Coprime (allCoFactorTag w (q + 8)) at hCop
      change q ∈ tagRow n w (r q) (allCoFactorTag w (q + 8)) at hRow
      rw [hTag] at hCop hRow hBound
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hLow, hHigh⟩, Nat.prime_of_mem_primesLE hr⟩, hCop, hRow, ?_⟩
      rw [tagWeight, ite_eq_right (by decide : (5 : ℕ) ≠ 1), Nat.cast_ofNat] at hBound
      exact hBound.trans_eq (by dsimp only [price, C, B, r]; ring)
  have hQ : ∑ q ∈ H, rightWeight q = ∑ q ∈ Q, rightWeight q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hNot
    by_contra hNZ
    exact hNot (mem_filter.mpr ⟨hq, hNZ⟩)
  have hFiber (a : ℕ) : (∑ q ∈ Q with r q = a, rightWeight q) ≤ price a * tagCount n w a 5 := by
    have hAt (q : ℕ) (hq : q ∈ Q.filter (fun q => r q = a)) :
        a.Coprime 5 ∧ q ∈ tagRow n w a 5 ∧ rightWeight q ≤ price a := by
      obtain ⟨hqQ, hEq⟩ := mem_filter.mp hq
      simpa only [hEq] using (hLabel q hqQ).2
    by_cases hCop : a.Coprime 5
    · rw [tagCount, ite_eq_left hCop]
      have hCard : (Q.filter (fun q => r q = a)).card ≤ (tagRow n w a 5).card :=
        card_le_card (fun q hq => (hAt q hq).2.1)
      calc
        _ ≤ ∑ _q ∈ Q with r _q = a, price a := sum_le_sum fun q hq => (hAt q hq).2.2
        _ = price a * ((Q.filter (fun q => r q = a)).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (hPrice a)
    · have hEmpty : Q.filter (fun q => r q = a) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun q hq => hCop (hAt q hq).1
      rw [hEmpty, sum_empty, tagCount, ite_eq_right hCop, mul_zero]
  change (∑ q ∈ H, rightWeight q) ≤ _
  rw [hQ, ← sum_fiberwise_of_maps_to (fun q hq => (hLabel q hq).1) rightWeight]
  calc
    _ ≤ ∑ a ∈ P, price a * tagCount n w a 5 := sum_le_sum fun a _ => hFiber a
    _ = _ := by
      unfold fiveBandMajorant
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      exact mul_assoc ..

theorem five_band_majorant_le {n w L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U) :
    let V := commonDensity n w
    let B := Real.log ((n + 8 : ℕ) : ℝ)
    fiveBandMajorant n w L U ≤
      (176 / 25 * Real.log 5 * Real.log 4) * (n : ℝ) * V * B ^ 2 *
        (1 + Real.log (U : ℝ) - Real.log (L : ℝ)) +
      (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + (w : ℝ) ^ 4128) * B ^ 2 := by
  intro V B
  let P := ChenPrimeBandHarmonics.primeBand L U
  let Vcap : ℝ := (11 / 5) * V
  let E := 4 * Vcap + (w : ℝ) ^ 4128
  let M := 4 * (n : ℝ) * Vcap / 5
  let C := 4 * Real.log 5 * B ^ 2
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hVcap : 0 ≤ Vcap := mul_nonneg (by norm_num) hV
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC : 0 ≤ C := by dsimp only [C, B]; positivity
  have hEach (r : ℕ) (hr : r ∈ P) :
      Real.log (r : ℝ) * tagCount n w r 5 ≤
        M * (Real.log (r : ℝ) / (r : ℝ)) + E * Real.log (r : ℝ) := by
    by_cases hCop : r.Coprime 5
    · have hrP := (mem_filter.mp hr).2
      rw [tagCount, ite_eq_left hCop]
      have hRow := tagged_row_upper hVcap hrP.pos (by decide : 0 < (5 : ℕ)) hCop
        (retained_mul_five_le n w r hrP)
      refine (mul_le_mul_of_nonneg_left hRow (Real.log_natCast_nonneg r)).trans_eq ?_
      rw [Nat.cast_ofNat]
      dsimp only [M, E]
      ring
    · rw [tagCount, ite_eq_right hCop, mul_zero]
      positivity
  have hP : P ⊆ U.primesLE := by
    change ChenPrimeBandHarmonics.primeBand L U ⊆ U.primesLE
    rw [primeBand_eq_filter_primesLE]
    exact filter_subset _ _
  have hLogs : (∑ r ∈ P, Real.log (r : ℝ)) ≤ Real.log 4 * (U : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hP (fun r _ _ => Real.log_natCast_nonneg r)).trans (sum_log_primesLE_le U)
  change C * (∑ r ∈ P, Real.log (r : ℝ) * tagCount n w r 5) ≤ _
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hEach) hC).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (sum_log_div_primeBand_le hL hLU) hM)
    (mul_le_mul_of_nonneg_left hLogs hE)) hC).trans_eq ?_
  dsimp only [C, M, E, Vcap]
  ring

private theorem rounding_mul_log_le {n w U : ℕ} {ℓ B V E : ℝ} (hℓ : 0 ≤ ℓ) (hℓB : ℓ ≤ B)
    (hB : 1 ≤ B) (hV : 0 ≤ V) (hE : 0 ≤ E) (hw₁ : 1 ≤ w) (hUpper : U ≤ (n + 6).sqrt) :
    (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2 * ℓ ≤
      (36 * Real.log 5 * Real.log 4) * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) := by
  have hU : (U : ℝ) ≤ ((n + 6).sqrt : ℝ) := Nat.cast_le.mpr hUpper
  have hVE : (44 / 5 : ℝ) * V + E ≤ 9 * (V + E) := by linarith only [hV, hE]
  have hS : ((n + 6).sqrt : ℝ) ≤ ((n + 6).sqrt : ℝ) * (w : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hw₁)
  have hPB : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by decide)
  calc
    _ ≤ (4 * Real.log 5 * Real.log 4) * ((n + 6).sqrt : ℝ) * (9 * (V + E)) * B ^ 2 * B := by gcongr
    _ = (36 * Real.log 5 * Real.log 4) * (((n + 6).sqrt : ℝ) * (V + E) * B ^ 3) := by ring
    _ ≤ _ := by gcongr

set_option maxRecDepth 2048 in
/-- Bands of subpower logarithmic width cost arbitrarily little on the hard-residue scale. -/
theorem eventually_fiveBand_subpower_le {α ε : ℝ} (hα : 0 < α) (hExp : 4129 * α < 1 / 2)
    (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ L U : ℕ, 2 ≤ L → L ≤ U → U ≤ (n + 6).sqrt →
        1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 2 + Real.log (X : ℝ) / logLogFactor X ^ 7 →
          fiveBandMajorant n w L U ≤ ε * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  obtain ⟨C, hC, hDensity⟩ := ChenSixDensityUpper39.density_power_upper hα
  let K := 36 * Real.log 5 * Real.log 4
  have hK : 0 < K := by dsimp only [K]; positivity
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hLL := Real.tendsto_log_atTop.comp hLog
  filter_upwards [high_budget_uniform_little_o hExp hC hK ε hε,
    eventually_ge_atTop (210 : ℕ), hLog.eventually_ge_atTop 1, hLL.eventually_ge_atTop 1]
    with X hBudget hX hℓ₁ hLogLog n hNX hn w L U hL hLU hUpper hWidth
  let ℓ := Real.log (X : ℝ)
  let G := logLogFactor X
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let V := commonDensity n w
  let E := (w : ℝ) ^ 4128
  let W := 1 + Real.log (U : ℝ) - Real.log (L : ℝ)
  let H := W / B
  change 1 ≤ ℓ at hℓ₁
  change 1 ≤ Real.log ℓ at hLogLog
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hG : 0 < G := by dsimp only [G, logLogFactor]; linarith only [hLogLog]
  have hℓB : ℓ ≤ B := Real.log_le_log (by positivity) (by exact_mod_cast (show X ≤ n + 8 by omega))
  have hB : 0 < B := hℓ.trans_le hℓB
  have hB₁ : 1 ≤ B := hℓ₁.trans hℓB
  have hX₁ : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hw₁ : 1 ≤ w := Nat.le_floor (Real.one_le_rpow hX₁ hα.le)
  have hw : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hV : 0 ≤ V ∧ V ≤ 1 := commonDensity_bounds n w
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hW : 0 ≤ W := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < L)) (Nat.cast_le.mpr hLU)
    dsimp only [W]
    linarith only [h]
  have hD : V ≤ C * G ^ 6 / ℓ ^ 6 := by
    have hSame : density (ChenSixDensityUpper39.rootsExcept n 0 0) w = V := by
      unfold V commonDensity density
      apply prod_congr rfl
      intro p hp
      have hR : ChenSixDensityUpper39.rootsExcept n 0 0 p = rightRoots n p := by
        simp only [ChenSixDensityUpper39.rootsExcept, (Nat.prime_of_mem_primesLE hp).ne_zero, or_self, ite_false,
          ChenSixDensityUpper39.roots_eq_rightRoots]
      unfold localMass
      rw [hR]
    rw [← hSame]
    exact hDensity X n hX hNX hn 0 0
  have hH : H ≤ 4 * Real.log 4 * (1 / G ^ 7 + 2 / ℓ) := by
    have hNorm : 1 ≤ 4 * Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith only [Real.log_two_gt_d9]
    calc
      _ ≤ (2 + ℓ / G ^ 7) / B := div_le_div_of_nonneg_right hWidth hB.le
      _ ≤ (2 + ℓ / G ^ 7) / ℓ := div_le_div_of_nonneg_left (by positivity) hℓ hℓB
      _ = 1 / G ^ 7 + 2 / ℓ := by field_simp [hℓ.ne', hG.ne']; ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hNorm
  have hPaid := hBudget n w hn hw₁ hw V H hV.1 hV.2 hD (div_nonneg hW hB.le) hH
  have hLead : (176 / 25 * Real.log 5 * Real.log 4) * (n : ℝ) * V * B ^ 2 * W * ℓ ≤
      K * ((n : ℝ) * V * B ^ 4 * H) := by
    have hCoeff : 176 / 25 * Real.log 5 * Real.log 4 ≤ K := by
      dsimp only [K]
      gcongr
      norm_num
    have hNVB : 0 ≤ (n : ℝ) * V * B ^ 2 * W :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hV.1) (sq_nonneg _)) hW
    calc
      _ = (176 / 25 * Real.log 5 * Real.log 4) * ((n : ℝ) * V * B ^ 2 * W) * ℓ := by ring
      _ ≤ K * ((n : ℝ) * V * B ^ 2 * W) * B := mul_le_mul
        (mul_le_mul_of_nonneg_right hCoeff hNVB) hℓB hℓ.le (mul_nonneg hK.le hNVB)
      _ = _ := by dsimp only [H]; field_simp [hB.ne']
  have hErr : (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2 * ℓ ≤
      K * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) :=
    rounding_mul_log_le hℓ.le hℓB hB₁ hV.1 hE hw₁ hUpper
  have hFin := five_band_majorant_le (n := n) (w := w) hL hLU
  apply le_of_mul_le_mul_right _ hℓ
  calc
    fiveBandMajorant n w L U * ℓ ≤
        ((176 / 25 * Real.log 5 * Real.log 4) * (n : ℝ) * V * B ^ 2 * W +
          (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2) * ℓ :=
      mul_le_mul_of_nonneg_right hFin hℓ.le
    _ = (176 / 25 * Real.log 5 * Real.log 4) * (n : ℝ) * V * B ^ 2 * W * ℓ +
        (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2 * ℓ := add_mul ..
    _ ≤ K * ((n : ℝ) * V * B ^ 4 * H) +
        K * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) := add_le_add hLead hErr
    _ = K * ((n : ℝ) * V * B ^ 4 * H + ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) :=
      (mul_add ..).symm
    _ ≤ ε * (X : ℝ) / ℓ ^ 2 := hPaid
    _ = (ε * (X : ℝ) / ℓ ^ 3) * ℓ := by field_simp [hℓ.ne']

private theorem minFac_le_sqrt_of_candidate {X n q w : ℕ} (h : CandidateData X n q w)
    (hTwo : (q + 6).primeFactorsList.length = 2) : (q + 6).minFac ≤ (n + 6).sqrt := by
  obtain ⟨v, _, hProd, hOrder, _⟩ := minFac_complement_above_cutoff (by omega : 1 < q + 6) h.square_cut hTwo
  apply Nat.le_sqrt.mpr
  calc
    _ ≤ (q + 6).minFac * v := Nat.mul_le_mul_left _ hOrder
    _ = q + 6 := hProd.symm
    _ ≤ n + 6 := Nat.add_le_add_right h.le_target _

/-- The original physical end weight, after the factor-five deletion,
is negligible uniformly on the hard targets. -/
theorem eventually_physical_hard_endWeight_le {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCutoff : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        let Y := subpowerCut X
        Chen39MiddleCofactor.endWeight (S.filter fun q => ¬5 ∣ q + 6) Y (highCut X Y) ≤
          ε * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hFloor := ((tendsto_rpow_atTop hα).comp hCast).eventually_ge_atTop (5 : ℝ)
  filter_upwards [eventually_fiveBand_subpower_le hα hExp (half_pos hε),
    eventually_subpower_cut hα, hFloor, eventually_ge_atTop (120 : ℕ)]
    with X hBand hY hFloorX hX n hn hn5 z S hSub Y
  obtain ⟨hNX, hnX⟩ := mem_Icc.mp (mem_filter.mp hn).1
  let w := ⌊(X : ℝ) ^ α⌋₊
  let A := (n + 6).sqrt
  let H := highCut X Y
  let ℓ := Real.log (X : ℝ)
  let G := logLogFactor X
  let cap := (ε / 2) * (X : ℝ) / ℓ ^ 3
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY₀ : 0 < Y := hY.1
  have hYLog : Real.log (Y : ℝ) ≤ ℓ / G ^ 7 := hY.2.2
  have hw₅ : 5 ≤ w := Nat.le_floor hFloorX
  have hA : 0 < A := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ n + 6)
  have hData (q : ℕ) (hq : q ∈ S) : CandidateData X n q w := mem_candidate hX hβ hCutoff (hSub hq)
  have hW (q : ℕ) : 0 ≤ rightWeight q :=
    mul_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)
  have hBnd (L U : ℕ) (hL : 2 ≤ L) (hUpper : U ≤ A)
      (hWidth : 1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 2 + ℓ / G ^ 7) :
      hardCompositeBandWeight S L U ≤ cap := by
    by_cases hLU : L ≤ U
    · exact (hard_band_weight_le_majorant hn5 hw₅ S hData).trans
        (hBand n (by omega) hnX L U hL hLU hUpper hWidth)
    · have hEmpty : S.filter (fun q => ¬5 ∣ q + 6 ∧ (q + 6).primeFactorsList.length = 2 ∧
          L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨_, _, _, hLo, hHi⟩ := mem_filter.mp hq
        exact hLU (hLo.trans hHi)
      rw [hardCompositeBandWeight, hEmpty, sum_empty]
      dsimp only [cap, ℓ]
      positivity
  have hLoWidth : 1 + Real.log ((min Y A : ℕ) : ℝ) - Real.log 2 ≤ 2 + ℓ / G ^ 7 := by
    have hPos : 0 < min Y A := lt_min hY₀ hA
    have hLe := Real.log_le_log (Nat.cast_pos.mpr hPos) (Nat.cast_le.mpr (min_le_left Y A))
    linarith only [hLe, hYLog, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hLow := hBnd 2 (min Y A) le_rfl (min_le_right ..) hLoWidth
  have hHiWidth : 1 + Real.log (A : ℝ) - Real.log ((max 2 H : ℕ) : ℝ) ≤ 2 + ℓ / G ^ 7 := by
    have hTop := Real.log_le_log (Nat.cast_pos.mpr hA) (ChenHighBandAsymptotic.sqrt_bound (by omega) hnX)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx] at hTop
    have hBase := ChenHighBandAsymptotic.log_high_cut_ge (by omega : 0 < X) hY₀
    have hH₀ : 0 < H := Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hx _) (Nat.cast_pos.mpr hY₀))
    have hBottom := Real.log_le_log (Nat.cast_pos.mpr hH₀) (Nat.cast_le.mpr (le_max_right 2 H))
    change Real.log (A : ℝ) ≤ Real.log 2 + 1 / 2 * ℓ at hTop
    change 1 / 2 * ℓ - Real.log (Y : ℝ) ≤ Real.log (H : ℝ) at hBase
    linarith only [hTop, hBase, hBottom, hYLog, Real.log_two_lt_d9]
  have hHigh := hBnd (max 2 H) A (le_max_left ..) le_rfl hHiWidth
  let S₀ := S.filter fun q => ¬5 ∣ q + 6
  let T₀ := S₀.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ (q + 6).minFac ≤ Y
  let T₁ := S₀.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ H ≤ (q + 6).minFac
  have hT₀ : (∑ q ∈ T₀, rightWeight q) ≤ hardCompositeBandWeight S 2 (min Y A) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hW q)
    intro q hq
    obtain ⟨hq₀, hTwo, hLo⟩ := mem_filter.mp hq
    obtain ⟨hqS, hFive⟩ := mem_filter.mp hq₀
    have hr := Nat.minFac_prime (by omega : q + 6 ≠ 1)
    exact mem_filter.mpr ⟨hqS, hFive, hTwo, hr.two_le, le_min hLo (minFac_le_sqrt_of_candidate (hData q hqS) hTwo)⟩
  have hT₁ : (∑ q ∈ T₁, rightWeight q) ≤ hardCompositeBandWeight S (max 2 H) A := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hW q)
    intro q hq
    obtain ⟨hq₀, hTwo, hHi⟩ := mem_filter.mp hq
    obtain ⟨hqS, hFive⟩ := mem_filter.mp hq₀
    have hr := Nat.minFac_prime (by omega : q + 6 ≠ 1)
    exact mem_filter.mpr ⟨hqS, hFive, hTwo, max_le hr.two_le hHi, minFac_le_sqrt_of_candidate (hData q hqS) hTwo⟩
  have hUnion : S₀.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
      ((q + 6).minFac ≤ Y ∨ H ≤ (q + 6).minFac)) = T₀ ∪ T₁ := by
    ext q
    simp only [T₀, T₁, mem_filter, mem_union]
    tauto
  change Chen39MiddleCofactor.endWeight S₀ Y H ≤ _
  rw [Chen39MiddleCofactor.endWeight, hUnion]
  calc
    _ ≤ (∑ q ∈ T₀, rightWeight q) + ∑ q ∈ T₁, rightWeight q :=
      ChenHighBandFinite.sum_union_le_of_nonneg hW
    _ ≤ cap + cap := add_le_add (hT₀.trans hLow) (hT₁.trans hHigh)
    _ = _ := by dsimp only [cap, ℓ]; ring

set_option maxRecDepth 2048 in
/-- Relative hard-residue budget with a uniform threshold in the band endpoints. -/
theorem eventually_fiveBand_width_le {α ε : ℝ} (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n w L U : ℕ, X ≤ n → n ≤ 2 * X →
      1 ≤ w → w ≤ X → (w : ℝ) ≤ (X : ℝ) ^ α → 2 ≤ L → L ≤ U → U ≤ (n + 6).sqrt →
      ∀ a b : ℝ, a ≤ b →
        1 + Real.log (U : ℝ) - Real.log (L : ℝ) ≤ 1 + (b - a) * Real.log (X : ℝ) →
        fiveBandMajorant n w L U ≤
          ((528 / 25 * Real.log 5 * Real.log 4) * (b - a) + ε) *
            (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 3 := by
  let K := 36 * Real.log 5 * Real.log 4
  let K₁ := 176 / 25 * Real.log 5 * Real.log 4
  have hK : 0 < K := by dsimp only [K]; positivity
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hNoise := Chen39HighCommonDensity.eventually_high_common_budget (θ := 0)
    (by norm_num) hExp (show 0 < 40 * (ε / 2) / K by positivity)
  filter_upwards [hNoise, eventually_ge_atTop (3 : ℕ), hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (6 * K₁ / ε), Chen39CofactorCommonDensity.eventually_log_near_X]
    with X hNoiseX hX hLog₀ hLogε hNear n w L U hNX hn hw₁ hwX hw hL hLU hUpper a b hab hWidth
  let x : ℝ := X
  let ℓ := Real.log x
  let V := commonDensity n w
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let E := (w : ℝ) ^ 4128
  let W := 1 + Real.log (U : ℝ) - Real.log (L : ℝ)
  change 1 ≤ ℓ at hLog₀
  change 6 * K₁ / ε ≤ ℓ at hLogε
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLog₀
  have hℓB : ℓ ≤ B := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < X))
    (Nat.cast_le.mpr (by omega : X ≤ n + 8))
  have hB₁ := hLog₀.trans hℓB
  have hB₂ : B ^ 2 ≤ (3 / 2 : ℝ) * ℓ ^ 2 := by
    calc
      _ ≤ ((11 / 10 : ℝ) * ℓ) ^ 2 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (hNear n hn) _
      _ = (11 / 10 : ℝ) ^ 2 * ℓ ^ 2 := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hnR : (n : ℝ) ≤ 2 * x := by change (n : ℝ) ≤ 2 * (X : ℝ); exact_mod_cast hn
  have hCoef : 3 * K₁ * (1 + (b - a) * ℓ) ≤ (3 * K₁ * (b - a) + ε / 2) * ℓ := by
    have hBound := (div_le_iff₀ hε).mp hLogε
    linarith only [hBound]
  have hMain : K₁ * (n : ℝ) * V * B ^ 2 * W ≤
      (3 * K₁ * (b - a) + ε / 2) * x * V * ℓ ^ 3 := by
    have hW : 0 ≤ W := by
      have hMono := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < L)) (Nat.cast_le.mpr hLU)
      dsimp only [W]
      linarith only [hMono]
    have hWidth' : W ≤ 1 + (b - a) * ℓ := hWidth
    calc
      _ ≤ K₁ * (2 * x) * V * ((3 / 2 : ℝ) * ℓ ^ 2) * (1 + (b - a) * ℓ) := by gcongr
      _ = (3 * K₁ * (1 + (b - a) * ℓ)) * (x * V * ℓ ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCoef (by positivity)).trans_eq (by ring)
  have hRaw : 40 * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) ≤
      (40 * (ε / 2) / K) * x * V * ℓ ^ 4 := by
    have h := hNoiseX n w hn hw₁ hwX hw 0 le_rfl (by
      change (0 : ℝ) ≤ 8 * 0 + 16 / ℓ
      positivity)
    simpa only [zero_mul, mul_zero, zero_add] using h
  have hScale : K * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) ≤ ε / 2 * x * V * ℓ ^ 4 := by
    calc
      _ = (K / 40) * (40 * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4)) := by ring
      _ ≤ (K / 40) * ((40 * (ε / 2) / K) * x * V * ℓ ^ 4) :=
        mul_le_mul_of_nonneg_left hRaw (by positivity)
      _ = _ := by field_simp [hK.ne']
  have hTail : (4 * Real.log 5 * Real.log 4) * (U : ℝ) * ((44 / 5) * V + E) * B ^ 2 ≤
      ε / 2 * x * V * ℓ ^ 3 := by
    apply le_of_mul_le_mul_right _ hℓ
    refine (rounding_mul_log_le hℓ.le hℓB hB₁ hV hE hw₁ hUpper).trans (hScale.trans_eq ?_)
    ring
  refine (five_band_majorant_le hL hLU).trans ((add_le_add hMain hTail).trans_eq ?_)
  change _ = ((528 / 25 * Real.log 5 * Real.log 4) * (b - a) + ε) * x * V * ℓ ^ 3
  dsimp only [K₁]
  ring

/-- Every closed power band in the ordered factor range, on the same physical subset. -/
theorem eventually_physical_hard_power_band_le {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hCutoff : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
          hardCompositeBandWeight S (ChenAllBandAsymptotic.bandLower X a) (ChenAllBandAsymptotic.bandUpper X b) ≤
            ((528 / 25 * Real.log 5 * Real.log 4) * (b - a) + ε) *
              (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 3 := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hFloor := ((tendsto_rpow_atTop hα).comp hCast).eventually_ge_atTop (5 : ℝ)
  filter_upwards [eventually_fiveBand_width_le hExp hε, hFloor, eventually_ge_atTop (120 : ℕ)]
    with X hNum hFloorX hX n hn hn5 z w a b _ha hab hb S hSub
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  let L := ChenAllBandAsymptotic.bandLower X a
  let U := ChenAllBandAsymptotic.bandUpper X b
  have hXN : X ≤ n := by omega
  have hw₅ : 5 ≤ w := Nat.le_floor hFloorX
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hw : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hα₁ : α ≤ 1 := hCutoff.trans ((min_le_right ..).trans (by norm_num))
  have hwX : w ≤ X := Nat.cast_le.mp (hw.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ hα₁))
  change hardCompositeBandWeight S L U ≤ _
  by_cases hLU : L ≤ U
  · have hL : 2 ≤ L := le_max_left ..
    have hU : U ≤ (n + 6).sqrt := ChenAllBandAsymptotic.band_upper_le_sqrt (by omega) hXN hb
    have hWidth := ChenAllBandAsymptotic.band_log_width (by omega : 0 < X) hLU
    exact (hard_band_weight_le_majorant hn5 hw₅ S (fun q hq => mem_candidate hX hβ hCutoff (hSub hq))).trans
      (hNum n w L U hXN hHi (by omega) hwX hw hL hLU hU a b hab hWidth)
  · have hEmpty : S.filter (fun q => ¬5 ∣ q + 6 ∧ (q + 6).primeFactorsList.length = 2 ∧
        L ≤ (q + 6).minFac ∧ (q + 6).minFac ≤ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_, _, _, hA, hB⟩ := mem_filter.mp hq
      exact hLU (hA.trans hB)
    rw [hardCompositeBandWeight, hEmpty, sum_empty]
    have hV : 0 ≤ commonDensity n w := (commonDensity_bounds n w).1
    have hWidth : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity

#print axioms retained_mul_five_eq
#print axioms retained_mul_five_le
#print axioms right_label_eq_five
#print axioms hardCompositeBandWeight_power_eq
#print axioms hard_band_weight_le_majorant
#print axioms five_band_majorant_le
#print axioms eventually_fiveBand_subpower_le
#print axioms eventually_physical_hard_endWeight_le
#print axioms eventually_fiveBand_width_le
#print axioms eventually_physical_hard_power_band_le

end Chen39ForcedFiveBand
