import Chen39SwitchedPrimeBands
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuous weighted Mertens on the one-dimensional marked exponent band. -/

namespace Chen39P2MarkedPrimeLimit

open Chen39SwitchedPrimeBands Filter Finset MeasureTheory Set
open scoped Interval Topology

private theorem band_sum_add {X : ℕ} {a b c : ℝ}
    (hX : 1 ≤ (X : ℝ)) (hab : a ≤ b) (hbc : b ≤ c) (g : ℕ → ℝ) :
    (∑ p ∈ band X a c, g p) = (∑ p ∈ band X a b, g p) + ∑ p ∈ band X b c, g p := by
  classical
  have hAB := Real.rpow_le_rpow_of_exponent_le hX hab
  have hBC := Real.rpow_le_rpow_of_exponent_le hX hbc
  have hunion : band X a c = band X a b ∪ band X b c := by
    ext p
    simp only [Finset.mem_union, mem_band]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      by_cases h : (p : ℝ) ≤ (X : ℝ) ^ b
      · exact Or.inl ⟨hp, hlo, h⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h, hhi⟩
    · rintro (⟨hp, hlo, hhi⟩ | ⟨hp, hlo, hhi⟩)
      · exact ⟨hp, hlo, hhi.trans hBC⟩
      · exact ⟨hp, hAB.trans_lt hlo, hhi⟩
  have hdisj : Disjoint (band X a b) (band X b c) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    exact (mem_band.mp hq).2.1.not_ge (mem_band.mp hp).2.2
  rw [hunion, Finset.sum_union hdisj]

private theorem log_coordinate_mem {X p : ℕ} {a b : ℝ} (hX : 1 < (X : ℝ))
    (hp : p ∈ band X a b) : Real.log (p : ℝ) / Real.log X ∈ Set.Icc a b := by
  obtain ⟨hPrime, hlo, hhi⟩ := mem_band.mp hp
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX
  have hLo := Real.log_lt_log (Real.rpow_pos_of_pos hX₀ a) hlo
  have hHi := Real.log_le_log (Nat.cast_pos.mpr hPrime.pos) hhi
  rw [Real.log_rpow hX₀] at hLo hHi
  exact ⟨((lt_div_iff₀ hlog).mpr hLo).le, (div_le_iff₀ hlog).mpr hHi⟩

private theorem constant_density_integral {c u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ x in u..v, c / x) = c * Real.log (v / u) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
  rw [integral_inv_of_pos hu (hu.trans_le huv), ← div_eq_mul_inv]

set_option maxHeartbeats 1500000 in
/-- Continuous weights on the exponent interval can be paid by their
integral against the prime reciprocal limiting density `1 / h`. -/
theorem eventually_weighted_reciprocal_le {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ band X a b, f (Real.log (p : ℝ) / Real.log X) / (p : ℝ)) ≤
        (∫ h in a..b, f h / h) + ε := by
  let L := Real.log (b / a)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div ha).mpr hab)
  let η := ε / (4 * (L + 1))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hOsc⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN₀ : 0 < (N : ℝ) := (div_nonneg (sub_nonneg.mpr hab) hδ.le).trans_lt hN
  let step := (b - a) / (N : ℝ)
  have hstep₀ : 0 ≤ step := div_nonneg (sub_nonneg.mpr hab) hN₀.le
  have hstep : step < δ := by
    apply (div_lt_iff₀ hN₀).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hN
  let t (i : ℕ) : ℝ := a + (i : ℝ) * step
  have ht₀ : t 0 = a := by simp [t]
  have htN : t N = b := by
    dsimp [t, step]
    field_simp [hN₀.ne']
    ring
  have ht : Monotone t := fun _ _ h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hstep₀)
  have ht_pos (i : ℕ) : 0 < t i := ha.trans_le (ht₀ ▸ ht (Nat.zero_le i))
  have ht_bound (i : ℕ) (hi : i ≤ N) : t i ∈ Set.Icc a b :=
    ⟨ht₀ ▸ ht (Nat.zero_le i), htN ▸ ht hi⟩
  have ht_succ (i : ℕ) : t (i + 1) = t i + step := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have hCell (i : ℕ) (hi : i < N) {x : ℝ} (hx : x ∈ Set.Icc (t i) (t (i + 1))) :
      |f x - f (t i)| < η := by
    have hx' : x ∈ Set.Icc a b :=
      ⟨(ht_bound i hi.le).1.trans hx.1, hx.2.trans (ht_bound (i + 1) hi).2⟩
    have hdist : dist x (t i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith only [hx.2, ht_succ i, hstep]
    simpa only [Real.dist_eq] using hOsc x hx' (t i) (ht_bound i hi.le) hdist
  let g (x : ℝ) := (f x + 2 * η) / x
  have hg : ContinuousOn g (Set.Icc a b) :=
    (hf.add continuousOn_const).div continuousOn_id (fun _ hx => (ha.trans_le hx.1).ne')
  have hInt {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      IntervalIntegrable g volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hg.mono (Set.Icc_subset_Icc hu hv)
  have hSplitInt (k : ℕ) (hk : k ≤ N) :
      (∑ i ∈ range k, ∫ h in t i..t (i + 1), g h) = ∫ h in a..t k, g h := by
    induction k with
    | zero => simp [ht₀]
    | succ k ih =>
      have hk' : k ≤ N := (Nat.le_succ k).trans hk
      rw [sum_range_succ, ih hk']
      exact intervalIntegral.integral_add_adjacent_intervals
        (hInt le_rfl (ht_bound k hk').2 (ht_bound k hk').1)
        (hInt (ht_bound k hk').1 (ht_bound (k + 1) hk).2 (ht (Nat.le_succ k)))
  have hCellInt (i : ℕ) (hi : i < N) :
      (f (t i) + η) * Real.log (t (i + 1) / t i) ≤ ∫ h in t i..t (i + 1), g h := by
    have hmono : t i ≤ t (i + 1) := ht (Nat.le_succ i)
    have hConst : IntervalIntegrable (fun x : ℝ => (f (t i) + η) / x) volume (t i) (t (i + 1)) := by
      apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.div continuousOn_id
      intro x hx
      rw [uIcc_of_le hmono] at hx
      exact ((ht_pos i).trans_le hx.1).ne'
    rw [← constant_density_integral (ht_pos i) hmono]
    apply intervalIntegral.integral_mono_on hmono hConst
      (hInt (ht_bound i hi.le).1 (ht_bound (i + 1) hi).2 hmono)
    intro x hx
    exact div_le_div_of_nonneg_right (by linarith [(abs_lt.mp (hCell i hi hx)).1])
      ((ht_pos i).trans_le hx.1).le
  let bound := ∑ i ∈ range N, (f (t i) + η) * Real.log (t (i + 1) / t i)
  have hBound : bound ≤ (∫ h in a..b, f h / h) + ε / 2 := by
    have hMain : bound ≤ ∫ h in a..b, g h := by
      simpa only [htN] using (Finset.sum_le_sum (fun i hi => hCellInt i (mem_range.mp hi))).trans_eq
        (hSplitInt N le_rfl)
    have hF : IntervalIntegrable (fun x => f x / x) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact hf.div continuousOn_id (fun _ hx => (ha.trans_le hx.1).ne')
    have hG : IntervalIntegrable (fun x : ℝ => (2 * η) / x) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact continuousOn_const.div continuousOn_id (fun _ hx => (ha.trans_le hx.1).ne')
    have hLoss : 2 * η * L ≤ ε / 2 := calc
      _ ≤ 2 * η * (L + 1) := by gcongr; linarith
      _ = _ := by dsimp [η]; field_simp [show L + 1 ≠ 0 by linarith]; ring
    have hRewrite : (∫ h in a..b, g h) = (∫ h in a..b, f h / h) + 2 * η * L := by
      simp only [g, add_div, intervalIntegral.integral_add hF hG, constant_density_integral ha hab, L]
    rw [hRewrite] at hMain
    linarith only [hMain, hLoss]
  let model (X : ℕ) := ∑ i ∈ range N, (f (t i) + η) * ∑ p ∈ band X (t i) (t (i + 1)), 1 / (p : ℝ)
  have hModel : Tendsto model atTop (𝓝 bound) := by
    apply tendsto_finsetSum
    intro i _
    exact tendsto_const_nhds.mul (reciprocal_limit (ht_pos i) (ht (Nat.le_succ i)))
  have hModelUpper : ∀ᶠ X : ℕ in atTop, model X < bound + ε / 2 :=
    hModel.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  filter_upwards [hModelUpper, eventually_ge_atTop (2 : ℕ)] with X hX hXnat
  have hXreal : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  let weight (p : ℕ) := f (Real.log (p : ℝ) / Real.log X) / (p : ℝ)
  have hSplitSum (k : ℕ) :
      (∑ p ∈ band X a (t k), weight p) =
        ∑ i ∈ range k, ∑ p ∈ band X (t i) (t (i + 1)), weight p := by
    induction k with
    | zero => simp [ht₀, band]
    | succ k ih =>
      rw [sum_range_succ, ← ih]
      exact band_sum_add hXreal.le (ht₀ ▸ ht (Nat.zero_le k)) (ht (Nat.le_succ k)) weight
  have hComp : (∑ p ∈ band X a b, weight p) ≤ model X := by
    rw [← htN, hSplitSum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := (abs_lt.mp (hCell i (mem_range.mp hi) (log_coordinate_mem hXreal hp))).2
    linarith only [h]
  linarith only [hX, hBound, hComp]

/-- Literal lower-closed, upper-open prime band used in the marked sieve. -/
noncomputable def markedBand (X : ℕ) (a b : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈(X : ℝ) ^ a⌉₊ ⌈(X : ℝ) ^ b⌉₊).filter Nat.Prime

theorem mem_markedBand {X p : ℕ} {a b : ℝ} :
    p ∈ markedBand X a b ↔ p.Prime ∧ (X : ℝ) ^ a ≤ p ∧ (p : ℝ) < (X : ℝ) ^ b := by
  simp only [markedBand, mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

theorem marked_log_coordinate_mem {X p : ℕ} {a b : ℝ} (hX : 1 < (X : ℝ))
    (hp : p ∈ markedBand X a b) : Real.log (p : ℝ) / Real.log X ∈ Set.Icc a b := by
  obtain ⟨hPrime, hlo, hhi⟩ := mem_markedBand.mp hp
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans hX
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos hX
  have hLo := Real.log_le_log (Real.rpow_pos_of_pos hX₀ a) hlo
  have hHi := Real.log_lt_log (Nat.cast_pos.mpr hPrime.pos) hhi
  rw [Real.log_rpow hX₀] at hLo hHi
  exact ⟨(le_div_iff₀ hlog).mpr hLo, ((div_lt_iff₀ hlog).mpr hHi).le⟩

set_option maxHeartbeats 1500000 in
/-- The literal marked band and its density `1 / (p - 1)` have the same
limiting upper integral. The endpoint and denominator corrections vanish. -/
theorem eventually_weighted_marked_reciprocal_le {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hf₀ : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ markedBand X a b, f (Real.log (p : ℝ) / Real.log X) / ((p : ℝ) - 1)) ≤
        (∫ h in a..b, f h / h) + ε := by
  classical
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  let K := max 0 C
  have hK₀ : 0 ≤ K := le_max_left _ _
  have hK (x : ℝ) (hx : x ∈ Set.Icc a b) : f x ≤ K :=
    (hC (Set.mem_image_of_mem f hx)).trans (le_max_right _ _)
  let Z (X : ℕ) : ℕ := ⌈(X : ℝ) ^ a⌉₊
  let reciprocalCut (X : ℕ) : ℝ := 1 / (Z X : ℝ)
  let I := ∫ h in a..b, f h / h
  have hZ : Tendsto Z atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hRec : Tendsto reciprocalCut atTop (𝓝 0) := by
    unfold reciprocalCut
    simp only [one_div]
    change Tendsto ((fun x : ℝ => x⁻¹) ∘ ((fun n : ℕ => (n : ℝ)) ∘ Z)) atTop (𝓝 0)
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hZ)
  let model (X : ℕ) := (1 + 2 * reciprocalCut X) * (I + ε / 2 + K * reciprocalCut X)
  have hModel : Tendsto model atTop (𝓝 (I + ε / 2)) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).add (hRec.const_mul 2)
    have h₂ := (tendsto_const_nhds (x := I + ε / 2)).add (hRec.const_mul K)
    simpa only [model, mul_zero, add_zero, one_mul] using h₁.mul h₂
  have hModelUpper : ∀ᶠ X : ℕ in atTop, model X < I + ε := by
    apply hModel.eventually (gt_mem_nhds ?_)
    linarith only [hε]
  filter_upwards [hModelUpper, eventually_weighted_reciprocal_le ha hab (half_pos hε) f hf,
    hZ.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with X hModelX hMain hZX hXnat
  have hX : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hZX₂ : (2 : ℝ) ≤ Z X := by exact_mod_cast hZX
  have hZX₀ : (0 : ℝ) < Z X := by linarith
  let P := markedBand X a b
  let g (p : ℕ) := f (Real.log (p : ℝ) / Real.log X)
  have hSub : P.erase (Z X) ⊆ band X a b := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.mp hp
    obtain ⟨hpPrime, hlo, hhi⟩ := mem_markedBand.mp hp
    have hpZ : Z X ≤ p := Nat.ceil_le.mpr hlo
    have hpCast : (Z X : ℝ) < p := by exact_mod_cast lt_of_le_of_ne hpZ (Ne.symm hne)
    exact mem_band.mpr ⟨hpPrime, (Nat.le_ceil _).trans_lt hpCast, hhi.le⟩
  have hTrim : (∑ p ∈ P.erase (Z X), g p / (p : ℝ)) ≤ ∑ p ∈ band X a b, g p / (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hSub fun p hp _ =>
      div_nonneg (hf₀ _ (log_coordinate_mem hX hp)) (Nat.cast_nonneg _)
  have hBoundary : (∑ p ∈ P, g p / (p : ℝ)) ≤
      (∑ p ∈ P.erase (Z X), g p / (p : ℝ)) + K * reciprocalCut X := by
    by_cases hMem : Z X ∈ P
    · rw [← sum_erase_add P (fun p => g p / (p : ℝ)) hMem]
      apply add_le_add le_rfl
      have hg := hK _ (marked_log_coordinate_mem hX hMem)
      simpa only [reciprocalCut, mul_one_div] using div_le_div_of_nonneg_right hg hZX₀.le
    · rw [erase_eq_of_notMem hMem]
      exact le_add_of_nonneg_right (mul_nonneg hK₀ (by dsimp [reciprocalCut]; positivity))
  have hReciprocal : (∑ p ∈ P, g p / (p : ℝ)) ≤ I + ε / 2 + K * reciprocalCut X :=
    hBoundary.trans (add_le_add (hTrim.trans hMain) le_rfl)
  have hShift : (∑ p ∈ P, g p / ((p : ℝ) - 1)) ≤
      (1 + 2 * reciprocalCut X) * ∑ p ∈ P, g p / (p : ℝ) := by
    rw [mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hg₀ := hf₀ _ (marked_log_coordinate_mem hX hp)
    have hpZ : (Z X : ℝ) ≤ p := by
      exact_mod_cast (Nat.ceil_le.mpr (mem_markedBand.mp hp).2.1)
    have hp₀ : 0 < (p : ℝ) := hZX₀.trans_le hpZ
    have hp₁ : 0 < (p : ℝ) - 1 := by linarith
    have hFrac : 1 / ((p : ℝ) - 1) ≤ 2 * reciprocalCut X := by
      have h₂eq : (2 : ℝ) * reciprocalCut X = 2 / (Z X : ℝ) := by
        unfold reciprocalCut
        ring
      rw [h₂eq]
      apply (div_le_div_iff₀ hp₁ hZX₀).mpr
      linarith
    have hOne : 1 / ((p : ℝ) - 1) ≤ (1 + 2 * reciprocalCut X) / (p : ℝ) := by
      apply (le_div_iff₀ hp₀).mpr
      calc
        _ = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp₁.ne']; ring
        _ ≤ _ := add_le_add le_rfl hFrac
    calc
      _ = g p * (1 / ((p : ℝ) - 1)) := by rw [mul_one_div]
      _ ≤ g p * ((1 + 2 * reciprocalCut X) / (p : ℝ)) := mul_le_mul_of_nonneg_left hOne hg₀
      _ = _ := by ring
  have hFactor : 0 ≤ 1 + 2 * reciprocalCut X := by dsimp [reciprocalCut]; positivity
  exact (hShift.trans (mul_le_mul_of_nonneg_left hReciprocal hFactor)).trans hModelX.le

#print axioms eventually_weighted_reciprocal_le
#print axioms eventually_weighted_marked_reciprocal_le

end Chen39P2MarkedPrimeLimit
