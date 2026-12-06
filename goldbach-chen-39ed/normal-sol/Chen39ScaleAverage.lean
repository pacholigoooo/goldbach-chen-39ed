import GapSixNecessary

/-! The right-window incidence estimate for 39ed and its trimmed-average consequence. -/

namespace Chen39ScaleAverage

open Finset

def rightWindow (X : ℕ) : Finset ℕ := Icc (X + X / 2 + 1) (2 * X)

def scaleBand (X : ℕ) : Finset ℕ := Icc (3 * X / 4) (4 * X / 3)

def scalesOf (n : ℕ) : Finset ℕ := Icc ((n + 1) / 2) ((2 * n - 1) / 3)

noncomputable def failures (bad : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (rightWindow X).filter bad

@[simp] theorem mem_failures {bad : ℕ → Prop} {X n : ℕ} :
    n ∈ failures bad X ↔ n ∈ rightWindow X ∧ bad n := by
  classical
  exact mem_filter

theorem mem_scalesOf_iff {X n : ℕ} (hn : 0 < n) :
    X ∈ scalesOf n ↔ n ∈ rightWindow X := by
  simp only [scalesOf, rightWindow, mem_Icc]
  omega

private theorem scalesOf_subset_band {X n : ℕ} (hn : n ∈ rightWindow X) :
    scalesOf n ⊆ scaleBand X := by
  intro Y hY
  simp only [rightWindow, scalesOf, scaleBand, mem_Icc] at hn hY ⊢
  omega

private theorem scalesOf_card_ge {X n : ℕ} (hn : n ∈ rightWindow X) :
    X / 4 ≤ (scalesOf n).card := by
  rw [rightWindow, mem_Icc] at hn
  rw [scalesOf, Nat.card_Icc]
  omega

/-- Each failing target is counted at least `X / 4 - omitted.card` times. -/
theorem count_le_trimmed_sum (bad : ℕ → Prop) (X : ℕ) (omitted : Finset ℕ) :
    (X / 4 - omitted.card) * (failures bad X).card ≤
      ∑ Y ∈ scaleBand X \ omitted, (failures bad Y).card := by
  classical
  let G := scaleBand X \ omitted
  let E := failures bad X
  let inc (n Y : ℕ) : Prop := n ∈ rightWindow Y
  have habove {n : ℕ} (hn : n ∈ E) :
      X / 4 - omitted.card ≤ (G.bipartiteAbove inc n).card := by
    have hwin := (mem_failures.mp hn).1
    have hnpos : 0 < n := by
      rw [rightWindow, mem_Icc] at hwin
      omega
    have hsub : scalesOf n \ omitted ⊆ G.bipartiteAbove inc n := by
      intro Y hY
      obtain ⟨hY, hNot⟩ := mem_sdiff.mp hY
      apply mem_filter.mpr
      exact
        ⟨mem_sdiff.mpr ⟨scalesOf_subset_band (mem_failures.mp hn).1 hY, hNot⟩,
          (mem_scalesOf_iff hnpos).mp hY⟩
    calc
      X / 4 - omitted.card ≤ (scalesOf n).card - omitted.card :=
        Nat.sub_le_sub_right (scalesOf_card_ge hwin) _
      _ ≤ (scalesOf n \ omitted).card := le_card_sdiff _ _
      _ ≤ (G.bipartiteAbove inc n).card := card_le_card hsub
  have hbelow (Y : ℕ) : E.bipartiteBelow inc Y ⊆ failures bad Y := by
    intro n hn
    obtain ⟨hn, hwin⟩ := mem_filter.mp hn
    exact mem_failures.mpr ⟨hwin, (mem_failures.mp hn).2⟩
  calc
    (X / 4 - omitted.card) * E.card = ∑ _n ∈ E, (X / 4 - omitted.card) := by
      simp [Nat.mul_comm]
    _ ≤ ∑ n ∈ E, (G.bipartiteAbove inc n).card := sum_le_sum fun _ hn => habove hn
    _ = ∑ Y ∈ G, (E.bipartiteBelow inc Y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc
    _ ≤ ∑ Y ∈ G, (failures bad Y).card := sum_le_sum fun Y _ => card_le_card (hbelow Y)

def WindowPower (bad : ℕ → Prop) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((failures bad X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

def TrimmedAveragePower (bad : ℕ → Prop) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ∃ omitted : Finset ℕ, omitted.card ≤ X / 8 ∧
      (∑ Y ∈ scaleBand X \ omitted, ((failures bad Y).card : ℝ)) ≤ C * (X : ℝ) ^ (2 - δ)

theorem windowPower_of_trimmedAveragePower {bad : ℕ → Prop} (h : TrimmedAveragePower bad) :
    WindowPower bad := by
  obtain ⟨δ, C, hδ, hδ', hC, X₀, h⟩ := h
  refine ⟨δ, 10 * C, hδ, hδ', by positivity, max X₀ 40, ?_⟩
  intro X hX
  have h40 : 40 ≤ X := (le_max_right X₀ 40).trans hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨omitted, hSmall, hMean⟩ := h X ((le_max_left X₀ 40).trans hX)
  have hCount : ((X / 4 - omitted.card : ℕ) : ℝ) * ((failures bad X).card : ℝ) ≤
      ∑ Y ∈ scaleBand X \ omitted, ((failures bad Y).card : ℝ) := by
    exact_mod_cast count_le_trimmed_sum bad X omitted
  have hFactor : (X : ℝ) ≤ 10 * ((X / 4 - omitted.card : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 10 * (X / 4 - omitted.card) by omega)
  have hPower : (X : ℝ) ^ (2 - δ) = (X : ℝ) * (X : ℝ) ^ (1 - δ) := by
    rw [show (2 : ℝ) - δ = 1 + (1 - δ) by ring, Real.rpow_add hXpos, Real.rpow_one]
  apply (le_of_mul_le_mul_left · hXpos)
  calc
    (X : ℝ) * ((failures bad X).card : ℝ) ≤
        (10 * ((X / 4 - omitted.card : ℕ) : ℝ)) * ((failures bad X).card : ℝ) :=
      mul_le_mul_of_nonneg_right hFactor (by positivity)
    _ ≤ 10 * (C * (X : ℝ) ^ (2 - δ)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCount.trans hMean) (by norm_num)
    _ = (X : ℝ) * (10 * C * (X : ℝ) ^ (1 - δ)) := by rw [hPower]; ring

theorem sum_le_power_in_band {X : ℕ} {δ C : ℝ} (hX : 3 ≤ X)
    (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C) (G : Finset ℕ) (hG : G ⊆ scaleBand X)
    (f : ℕ → ℝ) (hPoint : ∀ Y ∈ G, f Y ≤ C * (Y : ℝ) ^ (1 - δ)) :
    (∑ Y ∈ G, f Y) ≤ (2 * C) * (X : ℝ) ^ (2 - δ) := by
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCard : G.card ≤ X := (card_le_card hG).trans (by
    rw [scaleBand, Nat.card_Icc]
    omega)
  have hTwo : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have hTerm {Y : ℕ} (hy : Y ∈ G) : f Y ≤ 2 * C * (X : ℝ) ^ (1 - δ) := by
    have hY : Y ≤ 2 * X := by
      have hY' := hG hy
      rw [scaleBand, mem_Icc] at hY'
      omega
    have hYPow : (Y : ℝ) ^ (1 - δ) ≤ (2 : ℝ) * (X : ℝ) ^ (1 - δ) := by
      calc
        (Y : ℝ) ^ (1 - δ) ≤ ((2 : ℝ) * (X : ℝ)) ^ (1 - δ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY) (by linarith)
        _ ≤ 2 * (X : ℝ) ^ (1 - δ) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXpos.le]
          exact mul_le_mul_of_nonneg_right hTwo (by positivity)
    refine (hPoint Y hy).trans ((mul_le_mul_of_nonneg_left hYPow hC.le).trans_eq ?_)
    ring
  calc
    (∑ Y ∈ G, f Y) ≤ ∑ _Y ∈ G, 2 * C * (X : ℝ) ^ (1 - δ) :=
      sum_le_sum fun _ hy => hTerm hy
    _ ≤ (X : ℝ) * (2 * C * (X : ℝ) ^ (1 - δ)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCard) (by positivity)
    _ = (2 * C) * (X : ℝ) ^ (2 - δ) := by
      rw [show (2 : ℝ) - δ = 1 + (1 - δ) by ring, Real.rpow_add hXpos, Real.rpow_one]
      ring

theorem trimmedAveragePower_of_good_scales {bad : ℕ → Prop} {δ C : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) (hC : 0 < C)
    (h : ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ omitted : Finset ℕ, omitted.card ≤ X / 8 ∧
      ∀ Y ∈ scaleBand X \ omitted, ((failures bad Y).card : ℝ) ≤ C * (Y : ℝ) ^ (1 - δ)) :
    TrimmedAveragePower bad := by
  obtain ⟨X₀, h⟩ := h
  refine ⟨δ, 2 * C, hδ, hδ', by positivity, max X₀ 3, ?_⟩
  intro X hX
  obtain ⟨omitted, hCard, hGood⟩ := h X ((le_max_left X₀ 3).trans hX)
  exact ⟨omitted, hCard, sum_le_power_in_band ((le_max_right X₀ 3).trans hX) hδ hδ' hC _
    sdiff_subset _ hGood⟩

theorem windowPower_iff_trimmedAveragePower {bad : ℕ → Prop} :
    WindowPower bad ↔ TrimmedAveragePower bad := by
  refine ⟨?_, windowPower_of_trimmedAveragePower⟩
  rintro ⟨δ, C, hδ, hδ', hC, X₀, h⟩
  refine trimmedAveragePower_of_good_scales hδ hδ' hC ⟨2 * X₀, ?_⟩
  intro X hX
  refine ⟨∅, by simp, ?_⟩
  intro Y hY
  have hY' := (mem_sdiff.mp hY).1
  rw [scaleBand, mem_Icc] at hY'
  exact h Y (by omega)

abbrev badChenTarget (n : ℕ) : Prop := n % 6 = 4 ∧ ¬ Sol39Chen.HasRepresentation n

private theorem frozenFailures_eq (X : ℕ) :
    failures badChenTarget X =
      {n ∈ Icc (X + X / 2 + 1) (2 * X) |
        n % 6 = 4 ∧ ¬ ∃ p ∈ range (n + 1),
          (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2} := by
  ext n
  simp only [mem_failures, rightWindow, mem_filter]

theorem frozen_iff_trimmedAveragePower :
    Sol39Chen.FrozenRightBound ↔ TrimmedAveragePower badChenTarget := by
  simpa only [WindowPower, Sol39Chen.FrozenRightBound, frozenFailures_eq] using
    (windowPower_iff_trimmedAveragePower (bad := badChenTarget))

#print axioms count_le_trimmed_sum
#print axioms frozen_iff_trimmedAveragePower

end Chen39ScaleAverage
