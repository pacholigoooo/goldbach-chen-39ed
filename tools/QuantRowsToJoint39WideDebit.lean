import QuantRowsToJoint39WideWheel

/-! These are the physical debit estimates of the original quantitative
six-root count with its local right cleanliness abstracted to the wider wheel.
The rank choices, masks, Euler densities and Fourier estimates are the
original ones. -/

namespace QuantRowsToJoint39WideWheel

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates
open ChenAllResidueRows QuantRowsToJoint39FourMoment
open QuantRowsToJoint39Auxiliary QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open scoped Classical BigOperators Topology

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private QuantRowsToJoint39Auxiliary.geometric_rank_payment from QuantRowsToJoint39Auxiliary
open private QuantRowsToJoint39DebitBudget.weighted_old_debit
  QuantRowsToJoint39DebitBudget.sum_selector_clean
  QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots from QuantRowsToJoint39DebitBudget

theorem relative_four_wide_moment (m : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut X 131072 →
        A ⊆ sifted (rightRoots T) y 0 X →
        (∀ q ∈ A, 0 < q ∧ q ≤ T ∧ wideWheel q) →
        (∑ q ∈ A, rightDivisorMoment m q) ≤
          C * (X : ℝ) * density (rightRoots T) z * comparisonRatio X y ^ D := by
  obtain ⟨C, D, hC, hMoment⟩ := relative_four_right_moment m
  refine ⟨C, D, hC, hMoment.mono ?_⟩
  intro X hX T A y z hyz hz hA hWheel
  apply hX (rightRoots T) A y z hyz hz (rightRoots_local T) hA
  intro q hq
  obtain ⟨hqPos, hqT, hqRow⟩ := hWheel q hq
  refine ⟨hqPos, fun p hp => ?_⟩
  by_cases h7 : 7 < p
  · obtain ⟨h₀, h₂, h₆, h₈, _, _⟩ := ((mem_sifted_rightRoots_iff hqT).mp (hA hq)).2 p hp h7
    exact ⟨h₀, h₂, h₆, fun h => h₈ (h.trans (ChenAllResidueRows.strip_dvd (q + 8)))⟩
  · exact clean_right_at_small_prime (Nat.prime_of_mem_primesLE hp) (by omega) hqRow

/-- Use the same physical block and scale as the doubled Chen weight. In an
    auxiliary last-occupied-block application, y is the bottom of that block
    and z is the full small cutoff of the original Chen weight. -/
theorem physical_wide_slice_moment (m : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut (3 * N) 131072 →
        (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ wideWheel q ∧
          ∀ p ∈ y.primesLE, 7 < p →
            ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8 ∧
              ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2) →
        (∑ q ∈ A, rightDivisorMoment m q) ≤
          C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) z * comparisonRatio (3 * N) y ^ D := by
  obtain ⟨C, D, hC, hMoment⟩ := relative_four_wide_moment m
  have hScale : Tendsto (fun N : ℕ => 3 * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    omega
  refine ⟨C, D, hC, (hScale.eventually hMoment).mono ?_⟩
  intro N hN T A y z hyz hz hA
  have hSift : A ⊆ sifted (rightRoots T) y 0 (3 * N) := by
    intro q hq
    obtain ⟨hBlock, hQT, _, hRough⟩ := hA q hq
    have hqUpper := (mem_Ioc.mp hBlock).2
    exact (mem_sifted_rightRoots_iff hQT).mpr ⟨by omega, hRough⟩
  exact hN T A y z hyz hz hSift fun q hq => by
    obtain ⟨hBlock, hQT, hWheel, _⟩ := hA q hq
    exact ⟨(Nat.zero_le N).trans_lt (mem_Ioc.mp hBlock).1, hQT, hWheel⟩

theorem relative_upper_debit_wide (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (Y z H b : ℕ) (ζ M L : ℝ) (mLeft u : ℕ → ℝ),
      2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut (3 * N) 131072 → D + 1 ≤ 2 * b →
      (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ wideWheel q ∧
        Clean z (T - q) ∧ Clean z (T - q + 2)) →
      0 < ζ → ζ ≤ 1 → ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      0 ≤ M → 0 ≤ L →
      (∀ q ∈ A, 0 ≤ mLeft (T - q) ∧ mLeft (T - q) ≤ M ∧ |u q| ≤ L * divisorMoment m q) →
      (∑ q ∈ A, mLeft (T - q) * |u q| * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q)) ≤
        M * L * (C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) z) *
          (2 * (2 / ζ)^D / (2 : ℝ)^(2 * H)) := by
  obtain ⟨C, D, hC, hm⟩ := physical_wide_slice_moment (m + 2)
  refine ⟨C, D, hC, ?_⟩
  filter_upwards [hm] with N hN T A Y z H b ζ M L mLeft u hY hYz hz hb hA hζ hζ₁ hscale hM hL hu
  let B := 3 * N
  let V := C * (B : ℝ) * density (rightRoots T) z
  let coeff' (j : Index Y) := 1 / (2 : ℝ)^rank H b j
  let incl (j : Index Y) (q : ℕ) :=
    if RightClean (bottom j) q then rightDivisorMoment (m + 2) q else 0
  have hc (j : Index Y) : 0 ≤ coeff' j := by unfold coeff'; positivity
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    (QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2))
  have hrow (j : Index Y) :
      (∑ q ∈ A, incl j q) ≤ V * (((2 : ℝ)^(j.val + 1)) / ζ)^D := by
    have hjz := (bottom_le hY j).trans hYz
    unfold incl
    rw [← sum_filter]
    have hSlice := hN T (A.filter (RightClean (bottom j))) (bottom j) z hjz hz (by
      intro q hq
      obtain ⟨hqA, hRight⟩ := mem_filter.mp hq
      obtain ⟨hBlock, hqT, hWheel, hLeft, hLeft'⟩ := hA q hqA
      refine ⟨hBlock, hqT, hWheel, fun p hp h7 => ?_⟩
      obtain ⟨ha, hc, hd, he⟩ := hRight p hp h7
      exact ⟨ha, hc, hd, he, clean_mono hjz hLeft p hp, clean_mono hjz hLeft' p hp⟩)
    have hRatio : comparisonRatio B (bottom j) ≤ ((2 : ℝ)^(j.val + 1)) / ζ :=
      ChenSquareSample.RoughModel.edge_log_ratio hζ hζ₁ (by omega) hscale (j.val + 1)
    have hRatio₀ : 0 ≤ comparisonRatio B (bottom j) := by
      unfold comparisonRatio
      have ha := Real.log_nonneg (show 1 ≤ (B : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
      have hbb := Real.log_nonneg (show 1 ≤ (bottom j : ℝ) + 1 by
        linarith only [Nat.cast_nonneg (α := ℝ) (bottom j)])
      exact div_nonneg (by linarith only [ha]) (by linarith only [hbb])
    exact hSlice.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio₀ hRatio D) hV)
  have hpt (q : ℕ) (hq : q ∈ A) :
      mLeft (T - q) * |u q| * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q) ≤
        M * L * ∑ j : Index Y, coeff' j * incl j q := by
    obtain ⟨hLeft, hLeftM, hErr⟩ := hu q hq
    have hgap := sub_nonneg.mpr (selector_bounds hY H b q).2
    have hq₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA q hq).1).1
    have hpay := weighted_gap_by_slices hY hq₀ H b m
    calc
      _ ≤ (M * (L * divisorMoment m q)) * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hLeftM hErr (abs_nonneg _) hM) hgap
      _ = M * L * (divisorMoment m q * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpay (mul_nonneg hM hL)
  apply (sum_le_sum hpt).trans
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  rw [mul_assoc (M * L) V]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hL)
  have he (j : Index Y) :
      coeff' j * (V * (((2 : ℝ)^(j.val + 1)) / ζ)^D) =
        V * (coeff' j * (((2 : ℝ)^(j.val + 1)) / ζ)^D) := by ring
  apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hc j))).trans
  simp_rw [he]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (QuantRowsToJoint39Auxiliary.geometric_rank_payment H b D hb hζ) hV

/-- Apply the debit bound to the actual error and main weight of the
    original Chen block. The main weight itself supplies the left-hand clean
    conditions on its support. -/
theorem relative_upper_debit_wide_actual :
    ∃ (C₀ : ℝ) (D : ℕ), 0 < C₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (Q b₀ Y H b : ℕ) (η τ C δ ζ : ℝ),
      let B := 3 * N
      let z := smallCut B Q
      let m := fun t => modelScalar B Q η τ * roughWeight (2 * N) z t
      let u := onBlock N (fun t => blockRaw B Q b₀ η τ t - blockCore B Q b₀ η τ t)
      2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut B 131072 → D + 1 ≤ 2 * b →
      (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ wideWheel q) →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      0 ≤ C → δ ≤ 1 → 0 ≤ modelScalar B Q η τ → CoreBounds N B Q b₀ η τ C δ →
      (∑ q ∈ A, m (T - q) * |u q| * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q)) ≤
        ((5 * C^3) * Real.log B) * ((8 + 149 * C^3) * Real.log B) *
          (C₀ * (B : ℝ) * density (rightRoots T) z) *
          (2 * (2 / ζ)^D / (2 : ℝ)^(2 * H)) := by
  obtain ⟨C₀, D, hC₀, hpay⟩ := relative_upper_debit_wide 4
  refine ⟨C₀, D, hC₀, ?_⟩
  filter_upwards [hpay, eventually_ge_atTop (1 : ℕ)] with N hpay hN T A Q b₀ Y H b η τ C δ ζ
    B z m u hY hYz hz hb hA hζ hζ₁ hlog hC hδ hScalar core
  let A' := A.filter (fun q => Clean z (T - q) ∧ Clean z (T - q + 2))
  let F (q : ℕ) := m (T - q) * |u q| * (QuantRowsToJoint39Auxiliary.upper Y H b q - exactSelector Y q)
  have hsum : (∑ q ∈ A', F q) = ∑ q ∈ A, F q := by
    apply sum_subset (filter_subset ..)
    intro q hq hq'
    have hno : ¬ (Clean z (T - q) ∧ Clean z (T - q + 2)) :=
      fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
    have hm0 : m (T - q) = 0 := by
      unfold m
      rw [rough_on_block, onBlock]
      split_ifs
      · rw [ind, ite_eq_right hno, mul_zero]
      · rw [mul_zero]
    simp only [F, hm0, zero_mul]
  change (∑ q ∈ A, F q) ≤ _
  rw [← hsum]
  have hL : 0 ≤ Real.log B := Real.log_natCast_nonneg _
  have hModel : modelScalar B Q η τ ≤ (5 * C^3) * Real.log B :=
    by linarith only [core.scalar, hL]
  refine hpay T A' Y z H b ζ _ _ m u hY hYz hz hb ?_ hζ hζ₁ hlog (by positivity) (by positivity) ?_
  · intro q hq
    obtain ⟨hqA, hp, hp2⟩ := mem_filter.mp hq
    obtain ⟨hqI, hqT, hWheel⟩ := hA q hqA
    exact ⟨hqI, hqT, hWheel, hp, hp2⟩
  · intro q hq
    have hqI := (hA q (mem_filter.mp hq).1).1
    have hW := rough_weight_bounds (2 * N) z (T - q)
    refine ⟨mul_nonneg hScalar hW.1, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hW.2 hScalar).trans (by simpa only [mul_one] using hModel)
    · exact QuantRowsToJoint39RawBound.block_error_divisor_bound rfl hN (hY.trans hYz) hC hδ hScalar core hqI

def widePhysicalLine (N T : ℕ) (A : Finset ℕ) : Prop :=
  ∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ wideWheel q

theorem canonical_original_debit_wide :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K Y : ℕ) (η τ c₀ C δ ζ : ℝ) (A : Finset ℕ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      let V := density (rightRoots T) w
      RankedBlock N Q b W K η τ c₀ C δ → widePhysicalLine N T A →
      0 ≤ c₀ → 0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ w → D + 3 ≤ b →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      leftDebit N Q b T Y η C δ A + rightDebit N Q b T Y η τ C δ A ≤
        originalRankCost C C₁ δ ζ Q D * (B : ℝ) * L^2 * V +
          (1 + 5 * C^3) * L^2 * ((B / z : ℕ) : ℝ) := by
  obtain ⟨C₁, D, hC₁, hOld⟩ := QuantRowsToJoint39DebitBudget.weighted_old_debit
  refine ⟨C₁, D, hC₁, ?_⟩
  filter_upwards [hOld] with N hOld
  intro T Q b W K Y η τ c₀ C δ ζ A B w z L V hb hA hc₀ hC hδ hY hYw hD hζ hζ₁ hlog
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let v := canonicalDebit N Q b η C δ
  let Aν := A.filter (fun q => ν q ≠ 0 ∧ RightClean Y q)
  let Am := A.filter (fun q => m (T - q) ≠ 0 ∧ RightClean Y q)
  let P := Aν.image (fun q => T - q)
  have hL₀ : 0 ≤ L := Real.log_natCast_nonneg _
  have hLeftEq : leftDebit N Q b T Y η C δ A = ∑ p ∈ P, v p * ν (T - p) := by
    unfold leftDebit
    change (∑ q ∈ A, v (T - q) * ν q * exactSelector Y q) = _
    rw [QuantRowsToJoint39DebitBudget.sum_selector_clean A Y (fun q => v (T - q)) ν]
    unfold P
    rw [sum_image]
    · apply sum_congr rfl
      intro q hq
      have hqT := (hA q (mem_filter.mp hq).1).1
      rw [Nat.sub_sub_self hqT]
    · intro q hq q' hq' he
      have hqT := (hA q (mem_filter.mp hq).1).1
      have hqT' := (hA q' (mem_filter.mp hq').1).1
      change T - q = T - q' at he
      omega
  have hRightEq : rightDebit N Q b T Y η τ C δ A = ∑ q ∈ Am, v q * m (T - q) := by
    unfold rightDebit
    calc
      _ = ∑ q ∈ A, v q * m (T - q) * exactSelector Y q := by
        apply sum_congr rfl
        intro q _
        rw [mul_comm (m (T - q))]
      _ = _ := QuantRowsToJoint39DebitBudget.sum_selector_clean A Y v (fun q => m (T - q))
  have hP : P ⊆ Ioc N (2 * N) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (hA q (mem_filter.mp hq).1).2.2.1
  have hAm : Am ⊆ Ioc N (2 * N) := fun q hq => (hA q (mem_filter.mp hq).1).2.1
  have hLeftSift (y : ℕ) (_ : y ≤ w) : slice P y ⊆ sifted (leftRoots T) (min y Y) 0 B := by
    intro p hp
    obtain ⟨hpP, hp₀, hp₂⟩ := mem_filter.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpP
    obtain ⟨hqA, hν, hRight⟩ := mem_filter.mp hq
    obtain ⟨hqT, _, hpI, _⟩ := hA q hqA
    obtain ⟨_, _, _, hq₀, hq₂⟩ := canonical_genuine_support hν
    apply QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots hqT ((mem_Ioc.mp hpI).2.trans (by unfold B; omega))
    intro ℓ hℓ h7
    have htY : min y Y ≤ Y := min_le_right ..
    have htW : min y Y ≤ w := htY.trans hYw
    have hℓY : ℓ ∈ Y.primesLE :=
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hℓ).1.trans htY, Nat.prime_of_mem_primesLE hℓ⟩
    obtain ⟨_, _, hq₆, hq₈⟩ := hRight ℓ hℓY h7
    exact ⟨clean_mono htW hq₀ ℓ hℓ, clean_mono htW hq₂ ℓ hℓ, hq₆, hq₈,
      clean_mono (min_le_left ..) hp₀ ℓ hℓ, clean_mono (min_le_left ..) hp₂ ℓ hℓ⟩
  have hRightSift (y : ℕ) (_ : y ≤ w) : slice Am y ⊆ sifted (rightRoots T) (min y Y) 0 B := by
    intro q hq
    obtain ⟨hqAm, hq₀, hq₂⟩ := mem_filter.mp hq
    obtain ⟨hqA, hm, hRight⟩ := mem_filter.mp hqAm
    obtain ⟨hqT, hqI, _, _⟩ := hA q hqA
    obtain ⟨_, hp₀, hp₂⟩ := canonical_model_support hm
    apply (mem_sifted_rightRoots_iff hqT).mpr
    refine ⟨(mem_Ioc.mp hqI).2.trans (by unfold B; omega), ?_⟩
    intro ℓ hℓ h7
    have htY : min y Y ≤ Y := min_le_right ..
    have htW : min y Y ≤ w := htY.trans hYw
    have hℓY : ℓ ∈ Y.primesLE :=
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hℓ).1.trans htY, Nat.prime_of_mem_primesLE hℓ⟩
    obtain ⟨_, _, hq₆, hq₈⟩ := hRight ℓ hℓY h7
    exact ⟨clean_mono (min_le_left ..) hq₀ ℓ hℓ, clean_mono (min_le_left ..) hq₂ ℓ hℓ, hq₆, hq₈,
      clean_mono htW hp₀ ℓ hℓ, clean_mono htW hp₂ ℓ hℓ⟩
  have hl := hOld Q b W K Y η τ c₀ C δ ζ L (leftRoots T) P (fun p => ν (T - p))
    hb hC hδ hY hYw hD hζ hζ₁ hlog (leftRoots_local T) hP hLeftSift
    (fun _ _ => (canonical_genuine_bounds ..).2) hL₀
  have hr := hOld Q b W K Y η τ c₀ C δ ζ (5 * C^3 * L) (rightRoots T) Am (fun q => m (T - q))
    hb hC hδ hY hYw hD hζ hζ₁ hlog (rightRoots_local T) hAm hRightSift
    (fun _ _ => (canonical_model_bounds hb hc₀ _).2) (by positivity)
  rw [leftRoots_density] at hl
  rw [hLeftEq, hRightEq]
  exact (add_le_add hl hr).trans_eq (by dsimp only [originalRankCost, B, w, z, L, V]; ring)

theorem canonical_finite_debit_wide :
    ∃ (C₁ C₂ : ℝ) (D₁ D₂ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K Y H b' : ℕ) (η τ c₀ C δ ζ : ℝ) (A : Finset ℕ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      let V := density (rightRoots T) w
      RankedBlock N Q b W K η τ c₀ C δ → widePhysicalLine N T A →
      0 ≤ c₀ → 0 ≤ C → 0 ≤ δ → δ ≤ 1 → 2 ≤ Y → Y ≤ w →
      D₁ + 3 ≤ b → D₂ + 1 ≤ 2 * b' →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      jointDebit N Q b T Y H b' η τ C δ A ≤
        (originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ H D₂) *
          (B : ℝ) * L ^ 2 * V + (1 + 5 * C^3) * L ^ 2 * ((B / z : ℕ) : ℝ) := by
  obtain ⟨C₁, D₁, hC₁, hOld⟩ := canonical_original_debit_wide
  obtain ⟨C₂, D₂, hC₂, hUpper⟩ := relative_upper_debit_wide_actual
  refine ⟨C₁, C₂, D₁, D₂, hC₁, hC₂, ?_⟩
  filter_upwards [hOld, hUpper] with N hOld hUpper
  intro T Q b W K Y H b' η τ c₀ C δ ζ A B w z L V hb hA hc₀ hC hδ hδ' hY hYw hD₁ hD₂ hζ hζ₁ hlog
  have hScalar : 0 ≤ modelScalar B Q η τ :=
    (mul_nonneg (mul_nonneg hc₀ (sq_nonneg _)) (Real.log_natCast_nonneg _)).trans hb.positive_model
  have h₁ := hOld T Q b W K Y η τ c₀ C δ ζ A hb hA hc₀ hC hδ hY hYw hD₁ hζ hζ₁ hlog
  have h₂ := hUpper T A Q b Y H b' η τ C δ ζ hY hYw hb.small.cutoffB hD₂
    (fun q hq => ⟨(hA q hq).2.1, (hA q hq).1, (hA q hq).2.2.2⟩)
    hζ hζ₁ hlog hC hδ' hScalar hb.core
  change upperDebit N Q b T Y H b' η τ A ≤ _ at h₂
  unfold jointDebit
  exact (add_le_add h₁ h₂).trans_eq (by dsimp only [originalRankCost, auxiliaryRankCost, B, w, z, L, V]; ring)

#print axioms relative_four_wide_moment
#print axioms canonical_finite_debit_wide

end QuantRowsToJoint39WideWheel