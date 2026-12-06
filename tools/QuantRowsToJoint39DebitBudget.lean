import QuantRowsToJoint39ExplicitFourier
import QuantRowsToJoint39Debit
import ChenSixLocalDensity

/-!
# The three canonical debits on a physical six-root line

Reflection changes the coordinate of the left debit without changing any
local density. Both original square terms are included in the budget.
-/

namespace QuantRowsToJoint39DebitBudget

open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39ExplicitFourier
open QuantRowsToJoint39Auxiliary
open scoped Classical Topology

open private ChenSquareSample.RoughModel.primes_eq ChenSquareSample.ChenMinor.squares_total
  ChenSquareSample.ChenMinor.errorWeight_nonneg ChenSquareSample.ChenMinor.ind_nonneg
  ChenSquareSample.ChenMinor.rate_pos ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff from QuantRowsToJoint39FourMoment
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

private def reflectAt (T p : ℕ) : ZMod p ≃ ZMod p where
  toFun x := (T : ZMod p) - x
  invFun x := (T : ZMod p) - x
  left_inv := fun _ => sub_sub_cancel _ _
  right_inv := fun _ => sub_sub_cancel _ _

noncomputable def leftRoots (T p : ℕ) : Finset (ZMod p) :=
  (rightRoots T p).map (reflectAt T p).toEmbedding

theorem leftRoots_local (T p : ℕ) (hp : p.Prime) :
    (leftRoots T p).card ≤ 6 ∧ localMass (leftRoots T) p ≤ 4 / 5 := by
  simpa only [leftRoots, localMass, card_map] using rightRoots_local T p hp

theorem leftRoots_density (T w : ℕ) : density (leftRoots T) w = density (rightRoots T) w := by
  simp only [density, localMass, leftRoots, card_map]

private theorem mem_sifted_leftRoots {T q X t : ℕ} (hq : q ≤ T) (hp : T - q ≤ X)
    (h : ∀ ℓ ∈ t.primesLE, 7 < ℓ →
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ q + 8 ∧
        ¬ ℓ ∣ T - q ∧ ¬ ℓ ∣ T - q + 2) :
    T - q ∈ sifted (leftRoots T) t 0 X := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hp⟩, ?_⟩
  intro ℓ hℓ
  rw [ChenSquareSample.RoughModel.primes_eq] at hℓ
  rw [leftRoots, mem_map_equiv]
  change (T : ZMod ℓ) - ((T - q : ℕ) : ZMod ℓ) ∉ rightRoots T ℓ
  rw [Nat.cast_sub hq, sub_sub_cancel]
  by_cases h7 : 7 < ℓ
  · simpa only [rightRoots, ite_eq_left h7] using
      (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff hq).mpr (h ℓ hℓ h7)
  · simp [rightRoots, h7]

theorem canonical_model_bounds {N Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (h : RankedBlock N Q b W K η τ c₀ C δ) (hc₀ : 0 ≤ c₀) (n : ℕ) :
    0 ≤ canonicalModel N Q η τ n ∧ canonicalModel N Q η τ n ≤
      (5 * C^3) * Real.log ((3 * N : ℕ) : ℝ) := by
  have hL := Real.log_natCast_nonneg (3 * N)
  have hScalar : 0 ≤ modelScalar (3 * N) Q η τ :=
    (mul_nonneg (mul_nonneg hc₀ (sq_nonneg _)) hL).trans h.positive_model
  have hUpper : modelScalar (3 * N) Q η τ ≤ (5 * C^3) * Real.log ((3 * N : ℕ) : ℝ) :=
    by linarith only [h.core.scalar, hL]
  have hw := rough_weight_bounds (2 * N) (smallCut (3 * N) Q) n
  refine ⟨mul_nonneg hScalar hw.1, (mul_le_mul_of_nonneg_left hw.2 hScalar).trans ?_⟩
  simpa only [mul_one] using hUpper

theorem canonical_model_support {N Q n : ℕ} {η τ : ℝ} (h : canonicalModel N Q η τ n ≠ 0) :
    n ∈ Ioc N (2 * N) ∧ Clean (smallCut (3 * N) Q) n ∧ Clean (smallCut (3 * N) Q) (n + 2) := by
  unfold canonicalModel at h
  rw [rough_on_block, onBlock] at h
  by_cases hn : n ∈ Ioc N (2 * N)
  · refine ⟨hn, ?_⟩
    by_contra hno
    exact h (by rw [ite_eq_left hn, ind, ite_eq_right hno, mul_zero])
  · exact (h (by rw [ite_eq_right hn, mul_zero])).elim

theorem canonical_debit_nonneg {N Q b n : ℕ} {η C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    0 ≤ canonicalDebit N Q b η C δ n := by
  unfold canonicalDebit onBlock
  split_ifs
  · unfold debit squares
    have hL := Real.log_natCast_nonneg (3 * N)
    exact add_nonneg (mul_nonneg (by positivity)
      (ChenSquareSample.ChenMinor.errorWeight_nonneg hδ ..))
      (mul_nonneg hL (ChenSquareSample.ChenMinor.ind_nonneg _))
  · exact le_rfl

/-- A physical line may impose any further restrictions on its right endpoints. -/
def physicalLine (N T : ℕ) (A : Finset ℕ) : Prop :=
  ∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ rightWheel q

noncomputable def leftDebit (N Q b T Y : ℕ) (η C δ : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ q ∈ A, canonicalDebit N Q b η C δ (T - q) * canonicalGenuine N Q q * exactSelector Y q

noncomputable def rightDebit (N Q b T Y : ℕ) (η τ C δ : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ q ∈ A, canonicalModel N Q η τ (T - q) * canonicalDebit N Q b η C δ q * exactSelector Y q

noncomputable def upperDebit (N Q b T Y H b' : ℕ) (η τ : ℝ) (A : Finset ℕ) : ℝ :=
  ∑ q ∈ A, canonicalModel N Q η τ (T - q) * |canonicalU N Q b η τ q| *
    (QuantRowsToJoint39Auxiliary.upper Y H b' q - exactSelector Y q)

private theorem weighted_old_debit :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q b W K Y : ℕ) (η τ c₀ C δ ζ M : ℝ)
        (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (g : ℕ → ℝ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      RankedBlock N Q b W K η τ c₀ C δ →
      0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ w → D + 3 ≤ b →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
      A ⊆ Ioc N (2 * N) →
      (∀ y ≤ w, slice A y ⊆ sifted R (min y Y) 0 B) →
      (∀ n ∈ A, g n ≤ M) → 0 ≤ M →
      (∑ n ∈ A, canonicalDebit N Q b η C δ n * g n) ≤
        M * ((16 * C^3 * L) * (C₁ * (B : ℝ) * density R w *
          ((δ + 18 / (2 : ℝ)^Q) / ζ^D)) + L * ((B / z : ℕ) : ℝ)) := by
  obtain ⟨C₁, D, hC₁, hM⟩ := QuantRowsToJoint39Debit.relative_debit_six 2
  refine ⟨C₁, D, hC₁, ?_⟩
  filter_upwards [ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually hM,
    eventually_ge_atTop (2 : ℕ)] with N hM hN Q b W K Y η τ c₀ C δ ζ M R A g
    B w z L hb hC hδ hY hYw hD hζ hζ₁ hlog hLocal hA hSlice hg hM₀
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hz : 0 < z := Nat.cast_pos.mp ((Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < B by unfold B; omega)) _).trans_le hb.sieve.z_min)
  have hnB (n : ℕ) (hn : n ∈ A) : n + 2 ≤ B := by
    have := (mem_Ioc.mp (hA hn)).2
    unfold B
    omega
  have hSquare := ChenSquareSample.ChenMinor.squares_total hz hnB hL
  have hMoment := hM R w Y b Q A ζ δ hY hYw hb.small.cutoffB hD hLocal
    (fun n hn => (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA hn)).1) hSlice hζ hζ₁ hlog hδ
  have hsum :
      (∑ n ∈ A, canonicalDebit N Q b η C δ n) =
        (16 * C^3 * L) * (∑ n ∈ A, errorWeight w b Q δ n) + ∑ n ∈ A, squares B z n := by
    calc
      _ = ∑ n ∈ A, ((16 * C^3 * L) * errorWeight w b Q δ n + squares B z n) := by
        apply sum_congr rfl
        intro n hn
        simp only [canonicalDebit, onBlock, ite_eq_left (hA hn), debit, B, w, z, L]
      _ = _ := by rw [sum_add_distrib, ← mul_sum]
  calc
    _ ≤ ∑ n ∈ A, M * canonicalDebit N Q b η C δ n := by
      apply sum_le_sum
      intro n hn
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg n hn) (canonical_debit_nonneg hC hδ)
    _ = M * ((16 * C^3 * L) * (∑ n ∈ A, errorWeight w b Q δ n) + ∑ n ∈ A, squares B z n) := by
      rw [← mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hMoment (by positivity)) hSquare) hM₀

private theorem sum_selector_clean (A : Finset ℕ) (Y : ℕ) (v g : ℕ → ℝ) :
    (∑ q ∈ A, v q * g q * exactSelector Y q) =
      ∑ q ∈ A.filter (fun q => g q ≠ 0 ∧ RightClean Y q), v q * g q := by
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hf : RightClean Y q <;> by_cases hg : g q = 0
  all_goals simp [exactSelector, hf, hg]

noncomputable def originalRankCost (C C₁ δ ζ : ℝ) (Q D : ℕ) : ℝ :=
  (1 + 5 * C^3) * (16 * C^3) * C₁ * ((δ + 18 / (2 : ℝ)^Q) / ζ^D)

noncomputable def auxiliaryRankCost (C C₂ ζ : ℝ) (H D : ℕ) : ℝ :=
  (5 * C^3) * (8 + 149 * C^3) * C₂ * (2 * (2 / ζ)^D / (2 : ℝ)^(2 * H))

/-- Both directions of the original debit have the same six-root density.
    The two square tails cost at most their exact unsifted bounds. -/
theorem canonical_original_debit_budget :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K Y : ℕ) (η τ c₀ C δ ζ : ℝ) (A : Finset ℕ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      let V := density (rightRoots T) w
      RankedBlock N Q b W K η τ c₀ C δ → physicalLine N T A →
      0 ≤ c₀ → 0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ w → D + 3 ≤ b →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      leftDebit N Q b T Y η C δ A + rightDebit N Q b T Y η τ C δ A ≤
        originalRankCost C C₁ δ ζ Q D * (B : ℝ) * L^2 * V +
          (1 + 5 * C^3) * L^2 * ((B / z : ℕ) : ℝ) := by
  obtain ⟨C₁, D, hC₁, hOld⟩ := weighted_old_debit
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
    rw [sum_selector_clean A Y (fun q => v (T - q)) ν]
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
      _ = _ := sum_selector_clean A Y v (fun q => m (T - q))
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
    apply mem_sifted_leftRoots hqT ((mem_Ioc.mp hpI).2.trans (by unfold B; omega))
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

noncomputable def jointDebit (N Q b T Y H b' : ℕ) (η τ C δ : ℝ) (A : Finset ℕ) : ℝ :=
  leftDebit N Q b T Y η C δ A + rightDebit N Q b T Y η τ C δ A +
    upperDebit N Q b T Y H b' η τ A

/-- The absolute residual in the auxiliary term is the actual block residual.
    The inequality combines the two old debits and the four-form moment. -/
theorem canonical_finite_debit_budget :
    ∃ (C₁ C₂ : ℝ) (D₁ D₂ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K Y H b' : ℕ) (η τ c₀ C δ ζ : ℝ) (A : Finset ℕ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      let V := density (rightRoots T) w
      RankedBlock N Q b W K η τ c₀ C δ → physicalLine N T A →
      0 ≤ c₀ → 0 ≤ C → 0 ≤ δ → δ ≤ 1 → 2 ≤ Y → Y ≤ w →
      D₁ + 3 ≤ b → D₂ + 1 ≤ 2 * b' →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      jointDebit N Q b T Y H b' η τ C δ A ≤
        (originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ H D₂) *
          (B : ℝ) * L ^ 2 * V + (1 + 5 * C^3) * L ^ 2 * ((B / z : ℕ) : ℝ) := by
  obtain ⟨C₁, D₁, hC₁, hOld⟩ := canonical_original_debit_budget
  obtain ⟨C₂, D₂, hC₂, hUpper⟩ := relative_upper_debit_actual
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

/-- The official square tail is O(B/z) on either reflected line. The same
    six-root density as in the main term absorbs it at any fixed tolerance. -/
theorem eventually_square_density_six {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ T w z : ℕ, w ≤ B → (B : ℝ) ^ (1 / 16 : ℝ) ≤ z →
      ((B / z : ℕ) : ℝ) ≤ ε * (B : ℝ) * density (rightRoots T) w := by
  obtain ⟨c, hc, hLow⟩ := ChenSixLocalDensity.six_root_density
  have hLogs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hBudget := ChenPrescribedProgressions.log_power_le 6 (by norm_num : (0 : ℝ) < 1 / 16)
    (show 0 < ε * c / 3^6 by positivity)
  filter_upwards [hLogs, hBudget, eventually_ge_atTop (2 : ℕ)] with B hLB hBudget hB T w z hw hz
  change 1 ≤ Real.log (B : ℝ) at hLB
  have hLowV := hLow (rightRoots T) w
    (fun p _ hp => by simp [rightRoots, show ¬ 7 < p by omega])
    (fun p hp => (rightRoots_local T p hp).1)
  have hw₂ : w + 1 ≤ B^2 := calc
    _ ≤ 2 * B := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right B hB
  have hLog := Real.log_le_log (by positivity : 0 < (w : ℝ) + 1)
    (show (w : ℝ) + 1 ≤ (B : ℝ)^2 by exact_mod_cast hw₂)
  rw [Real.log_pow, Nat.cast_ofNat] at hLog
  have hCov : 0 < 1 + Real.log ((w : ℝ) + 1) := by
    have h := Real.log_nonneg (show 1 ≤ (w : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) w])
    linarith only [h]
  have hB₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz₀ : 0 < (z : ℝ) := (Real.rpow_pos_of_pos hB₀ _).trans_le hz
  have hPow : (1 + Real.log ((w : ℝ) + 1))^6 ≤ ε * c * (z : ℝ) := calc
    _ ≤ (3 * Real.log (B : ℝ))^6 :=
      pow_le_pow_left₀ hCov.le (by linarith only [hLog, hLB]) _
    _ ≤ 3^6 * ((ε * c / 3^6) * (B : ℝ)^(1 / 16 : ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hBudget (by norm_num)
    _ = ε * c * (B : ℝ)^(1 / 16 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
  have hCost : (1 : ℝ) ≤ ε * (z : ℝ) * density (rightRoots T) w := calc
    _ ≤ (ε * c * (z : ℝ)) / (1 + Real.log ((w : ℝ) + 1))^6 :=
      (one_le_div (pow_pos hCov _)).mpr hPow
    _ = ε * (z : ℝ) * (c / (1 + Real.log ((w : ℝ) + 1))^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLowV (by positivity)
  apply (Nat.cast_div_le (α := ℝ) (m := B) (n := z)).trans
  apply (div_le_iff₀ hz₀).mpr
  calc
    (B : ℝ) = (B : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCost hB₀.le).trans_eq (by ring)

private theorem rank_exponential_margin (D : ℕ) {d c₀ ε : ℝ}
    (hd : 0 < d) (hc₀ : 0 < c₀) (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ Q : ℕ in atTop,
      K * ((Q : ℝ)^D * Real.exp (-d * (Q : ℝ))) ≤ ε * (c₀ * rankAlpha Q ^ 2)^2 := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D + 12 : ℕ) : ℝ) d hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlimK := hlim.const_mul K
  rw [mul_zero] at hlimK
  have hSmall := hlimK.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε * c₀^2 by positivity))
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with Q hSmall hQ
  have hx : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  change K * ((Q : ℝ)^((D + 12 : ℕ) : ℝ) * Real.exp (-d * (Q : ℝ))) < ε * c₀^2 at hSmall
  rw [Real.rpow_natCast] at hSmall
  apply le_of_mul_le_mul_right _ (pow_pos hx 12)
  calc
    _ = K * ((Q : ℝ)^(D + 12) * Real.exp (-d * (Q : ℝ))) := by rw [pow_add]; ring
    _ ≤ ε * c₀^2 := hSmall.le
    _ = _ := by
      unfold rankAlpha
      field_simp [hx.ne']

private theorem two_power_le_rank_decay {Q : ℕ} (c : ℝ) :
    1 / (2 : ℝ)^Q ≤ Real.exp (-rateExponent c * (Q : ℝ)) := by
  rw [show (2 : ℝ)^Q = Real.exp ((Q : ℝ) * Real.log 2) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)], one_div, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right
    (show rateExponent c ≤ Real.log 2 from (min_le_right ..).trans (min_le_right ..))
    (Nat.cast_nonneg (α := ℝ) Q)
  linarith only [h]

/-- Taking the auxiliary initial rank H equal to Q gives a polynomial
    inverse cutoff and exponential decay in both rank coefficients. -/
theorem eventually_rank_debit_cost {C₁ C₂ Cw c c₀ A ε : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hCw : 1 ≤ Cw) (hc : 0 < c) (hc₀ : 0 < c₀)
    (hA : 1 ≤ A) (hε : 0 < ε) (s b' D₁ D₂ : ℕ) :
    ∀ᶠ Q : ℕ in atTop,
      let C := A * (Q : ℝ)^s
      let δ := rankError Cw c Q
      let ζ := maskExponent (rankAlpha Q) Q b' / 4
      originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤
        ε * (c₀ * rankAlpha Q ^ 2)^2 := by
  let P := (2 : ℝ)^42 * ((b' : ℝ) + 2)
  let E := Cw * (1 + Real.exp 6) + 18
  let K₁ := 96 * C₁ * A^6 * P^D₁ * E
  let K₂ := 1570 * C₂ * A^6 * (2 * P)^D₂
  let d := rateExponent c
  have hd : 0 < d := ChenSquareSample.ChenMinor.rate_pos hc
  have hOne := rank_exponential_margin (6 * s + 4 * D₁) hd hc₀ (half_pos hε) K₁
  have hTwo := rank_exponential_margin (6 * s + 4 * D₂) hd hc₀ (half_pos hε) K₂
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
  have hExp : 1 / (2 : ℝ)^Q ≤ e := two_power_le_rank_decay c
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
  exact (add_le_add (ho.trans hOne) (ha.trans hTwo)).trans_eq (by ring)

#print axioms leftRoots_density
#print axioms canonical_model_support
#print axioms weighted_old_debit
#print axioms canonical_original_debit_budget
#print axioms canonical_finite_debit_budget
#print axioms eventually_square_density_six
#print axioms eventually_rank_debit_cost

end QuantRowsToJoint39DebitBudget
