import QuantRowsToJoint39Assembly
import QuantRowsToJoint39DebitBudget

/-!
# A one-sided progression test with the canonical left sieve

The upper sieve has a finite arithmetic-progression expansion after
reflection on a physical row. Its excess over the exact rough indicator
is already paid by the canonical pointwise debit.
-/

namespace Chen39LeftUpperAP

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open scoped Classical

open private ChenSquareSample.RoughModel.tau_pos from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

noncomputable def leftUpper (w b Q p : ℕ) : ℝ :=
  upper w b Q p * upper w b Q (p + 2)

noncomputable def leftUpperBlock (N w b Q : ℕ) (m₀ : ℝ) : ℕ → ℝ :=
  onBlock N (fun p => m₀ * leftUpper w b Q p)

noncomputable def leftClean (w p : ℕ) : ℝ := ind (Clean w p ∧ Clean w (p + 2))

private theorem upper_nonneg_here {w : ℕ} (hw : 2 ≤ w) (b Q p : ℕ) :
    0 ≤ upper w b Q p := by
  exact (show (0 : ℝ) ≤ (if ∀ s ∈ w.primesLE, ¬ s ∣ p then 1 else 0) by split_ifs <;> norm_num).trans
    (lower_upper hw b Q p).2

private theorem upper_le_envelope_here (w b Q p : ℕ) :
    upper w b Q p ≤ envelope w b Q p := by
  unfold envelope
  exact (le_abs_self _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))

theorem left_clean_le_upper {w : ℕ} (hw : 2 ≤ w) (b Q p : ℕ) :
    leftClean w p ≤ leftUpper w b Q p := by
  by_cases h : Clean w p ∧ Clean w (p + 2)
  · unfold leftClean ind leftUpper upper
    rw [ite_eq_left h, weight_clean hw h.1, weight_clean hw h.2, mul_one]
  · unfold leftClean ind leftUpper
    rw [ite_eq_right h]
    exact mul_nonneg (upper_nonneg_here hw b Q p) (upper_nonneg_here hw b Q (p + 2))

private theorem left_upper_gap_le_weight {w p : ℕ} (hw : 2 ≤ w) (hp : 0 < p)
    (b Q : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    leftUpper w b Q p - leftClean w p ≤ errorWeight w b Q δ p := by
  by_cases h : Clean w p ∧ Clean w (p + 2)
  · have hU : leftUpper w b Q p = 1 := by
      unfold leftUpper upper
      rw [weight_clean hw h.1, weight_clean hw h.2, mul_one]
    unfold leftClean ind errorWeight tolerance
    rw [hU, ite_eq_left h, ite_eq_left h, sub_self]
    have hE (n : ℕ) : 0 ≤ envelope w b Q n :=
      (upper_nonneg_here hw b Q n).trans (upper_le_envelope_here w b Q n)
    unfold pairEnvelope
    exact mul_nonneg (mul_nonneg hδ (mul_nonneg (hE p) (hE (p + 2))))
      (by unfold divisorMoment; positivity)
  · unfold leftClean ind errorWeight tolerance
    rw [ite_eq_right h, ite_eq_right h, sub_zero, one_mul]
    have hE : 0 ≤ pairEnvelope w b Q p := by
      unfold pairEnvelope
      exact mul_nonneg ((upper_nonneg_here hw b Q p).trans (upper_le_envelope_here w b Q p))
        ((upper_nonneg_here hw b Q (p + 2)).trans (upper_le_envelope_here w b Q (p + 2)))
    have hD : 1 ≤ divisorMoment 2 p := by
      unfold divisorMoment
      exact one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hp)))
        (one_le_pow₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))))
    apply le_trans _ (le_mul_of_one_le_right hE hD)
    unfold leftUpper pairEnvelope
    exact mul_le_mul (upper_le_envelope_here w b Q p) (upper_le_envelope_here w b Q (p + 2))
      (upper_nonneg_here hw b Q (p + 2))
      ((upper_nonneg_here hw b Q p).trans (upper_le_envelope_here w b Q p))

/-- Replacing the exact two-form left mask by its upper sieve costs at
    most one additional copy of the canonical pointwise debit. -/
theorem upper_gap_paid {N Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (hBlock : RankedBlock N Q b W K η τ c₀ C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (p : ℕ) :
    let B := 3 * N
    let w := smallCut B Q
    let m₀ := modelScalar B Q η τ
    leftUpperBlock N w b Q m₀ p - canonicalModel N Q η τ p ≤
      canonicalDebit N Q b η C δ p := by
  intro B w m₀
  have hL : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
  by_cases hp : p ∈ Ioc N (2 * N)
  · have hw : 2 ≤ w := by
      have h := (le_max_right W 3).trans hBlock.small.lower
      change 3 ≤ w at h
      omega
    have hp₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp hp).1
    have hGap := left_upper_gap_le_weight hw hp₀ b Q hδ
    have hGap₀ := sub_nonneg.mpr (left_clean_le_upper hw b Q p)
    have hM : m₀ ≤ 16 * C ^ 3 * Real.log (B : ℝ) := by
      have h := hBlock.core.scalar
      change Real.log (B : ℝ) + m₀ ≤ 5 * C^3 * Real.log (B : ℝ) at h
      have hProd : 0 ≤ C ^ 3 * Real.log (B : ℝ) := by positivity
      linarith only [h, hL, hProd]
    have hSqr : 0 ≤ squares B (roughCut B η) p := by
      unfold squares
      exact mul_nonneg hL (by unfold ind; split_ifs <;> norm_num)
    unfold leftUpperBlock canonicalModel canonicalDebit
    rw [rough_on_block]
    simp only [onBlock, ite_eq_left hp]
    change m₀ * leftUpper w b Q p - m₀ * leftClean w p ≤
      16 * C ^ 3 * Real.log (B : ℝ) * errorWeight w b Q δ p + squares B (roughCut B η) p
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_right hM hGap₀).trans
      ((mul_le_mul_of_nonneg_left hGap (by positivity)).trans (le_add_of_nonneg_right hSqr))
  · unfold leftUpperBlock canonicalModel canonicalDebit
    rw [rough_on_block]
    simp [onBlock, hp]

theorem canonical_left_upper_lower {N Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (hBlock : RankedBlock N Q b W K η τ c₀ C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (p : ℕ) :
    let B := 3 * N
    let w := smallCut B Q
    let m₀ := modelScalar B Q η τ
    leftUpperBlock N w b Q m₀ p + canonicalU N Q b η τ p -
      2 * canonicalDebit N Q b η C δ p ≤ canonicalGenuine N Q p := by
  intro B w m₀
  linarith only [canonical_lower hBlock p, upper_gap_paid hBlock hC hδ p]

/-- The pair of divisibility conditions on the reflected left summand is
    a pair of ordinary residue conditions on the right summand. -/
noncomputable def dualProgression (A : Finset ℕ) (T d e : ℕ) : Finset ℕ :=
  A.filter (fun q => q ≡ T [MOD d] ∧ q ≡ T + 2 [MOD e])

noncomputable def apTest (A : Finset ℕ) (w b Q T : ℕ) (R : ℕ → ℝ) : ℝ :=
  ∑ d ∈ moduli w b Q, ∑ e ∈ moduli w b Q,
    (coefficients true w b Q d * coefficients true w b Q e) *
      ∑ q ∈ dualProgression A T d e, R q

theorem ap_test_exact {A : Finset ℕ} {T w : ℕ} (hw : 2 ≤ w)
    (hA : ∀ q ∈ A, q ≤ T) (b Q : ℕ) (R : ℕ → ℝ) :
    apTest A w b Q T R = ∑ q ∈ A, leftUpper w b Q (T - q) * R q := by
  have hUpper (n : ℕ) : upper w b Q n = polySum (moduli w b Q) (coefficients true w b Q) n :=
    poly_value hw b Q n true
  unfold apTest
  simp only [dualProgression, sum_filter, mul_sum]
  simp_rw [sum_comm (s := moduli w b Q) (t := A)]
  apply sum_congr rfl
  intro q hq
  simp only [leftUpper, hUpper, polySum, sum_filter, mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  have hd := Nat.modEq_iff_dvd' (n := d) (hA q hq)
  have he := Nat.modEq_iff_dvd' (n := e) (show q ≤ T + 2 by have := hA q hq; omega)
  rw [show T + 2 - q = T - q + 2 by have := hA q hq; omega] at he
  by_cases hD : d ∣ T - q <;> by_cases hE : e ∣ T - q + 2 <;> simp [hd, he, hD, hE]

theorem dual_progression_empty_or_single (A : Finset ℕ) (T d e : ℕ) :
    dualProgression A T d e = ∅ ∨
      ∃ a, dualProgression A T d e = A.filter (fun q => q ≡ a [MOD d.lcm e]) ∧ d.gcd e ∣ 2 := by
  by_cases h : (dualProgression A T d e).Nonempty
  · obtain ⟨a, ha⟩ := h
    obtain ⟨_, hd, he⟩ := mem_filter.mp ha
    have hG := (hd.of_dvd (Nat.gcd_dvd_left d e)).symm.trans (he.of_dvd (Nat.gcd_dvd_right d e))
    have hTwo := (Nat.modEq_iff_dvd' (show T ≤ T + 2 by omega)).mp hG
    refine Or.inr ⟨a, ?_, by simpa only [Nat.add_sub_cancel_left] using hTwo⟩
    ext q
    rw [dualProgression, mem_filter, mem_filter, Nat.modEq_and_modEq_iff_modEq_lcm.symm]
    exact and_congr_right fun _ => ⟨fun h => ⟨h.1.trans hd.symm, h.2.trans he.symm⟩,
      fun h => ⟨h.1.trans hd, h.2.trans he⟩⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

theorem dual_progression_modulus_bound {w b Q d e : ℕ}
    (hd : d ∈ moduli w b Q) (he : e ∈ moduli w b Q) :
    d.lcm e ≤ (level w b Q)^2 := by
  obtain ⟨hd₀, hdU⟩ := mem_Icc.mp (mem_filter.mp hd).1
  obtain ⟨he₀, heU⟩ := mem_Icc.mp (mem_filter.mp he).1
  have h := Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d)
  rw [pow_two]
  exact (Nat.le_of_dvd (Nat.mul_pos hd₀ he₀) h).trans (Nat.mul_le_mul hdU heU)

#print axioms canonical_left_upper_lower
#print axioms ap_test_exact
#print axioms dual_progression_empty_or_single
#print axioms dual_progression_modulus_bound

end Chen39LeftUpperAP
