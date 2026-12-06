import Mathlib

namespace Chen39ScaleBridge

open Finset Filter
open scoped Classical Topology

def rightWindow (X : ℕ) : Finset ℕ := Icc (X + X / 2 + 1) (2 * X)

noncomputable def rightCount (bad : ℕ → Prop) (X : ℕ) : ℕ :=
  ((rightWindow X).filter bad).card

noncomputable def prefixCount (bad : ℕ → Prop) (N : ℕ) : ℕ :=
  ((range (N + 1)).filter bad).card

private theorem prefix_mono (bad : ℕ → Prop) : Monotone (prefixCount bad) := by
  intro m n hmn
  apply card_le_card
  intro i hi
  obtain ⟨hi, hbad⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le (Nat.succ_le_succ hmn)), hbad⟩

private theorem right_le_prefix (bad : ℕ → Prop) (X : ℕ) :
    rightCount bad X ≤ prefixCount bad (2 * X) := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, hbad⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), hbad⟩

/-- These three right windows cover one dyadic band, with the exact natural-number endpoints. -/
theorem band_covered {M n : ℕ} (hn₁ : 16 * M < n) (hn₂ : n ≤ 32 * M) :
    n ∈ rightWindow (9 * M) ∪ rightWindow (12 * M) ∪ rightWindow (16 * M) := by
  unfold rightWindow
  simp only [mem_union, mem_Icc]
  omega

private theorem band_bound (bad : ℕ → Prop) (M : ℕ) :
    prefixCount bad (32 * M) ≤
      prefixCount bad (16 * M) + rightCount bad (9 * M) +
        rightCount bad (12 * M) + rightCount bad (16 * M) := by
  let P := (range (16 * M + 1)).filter bad
  let A := (rightWindow (9 * M)).filter bad
  let B := (rightWindow (12 * M)).filter bad
  let C := (rightWindow (16 * M)).filter bad
  have hSub : (range (32 * M + 1)).filter bad ⊆ P ∪ A ∪ B ∪ C := by
    intro n hn
    obtain ⟨hn, hbad⟩ := mem_filter.mp hn
    by_cases h : n ≤ 16 * M
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h), hbad⟩)))
    · have hCover := band_covered (lt_of_not_ge h) (Nat.le_of_lt_succ (mem_range.mp hn))
      simp only [mem_union] at hCover ⊢
      rcases hCover with (ha | hb) | hc
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨ha, hbad⟩)))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hb, hbad⟩))
      · exact Or.inr (mem_filter.mpr ⟨hc, hbad⟩)
  change _ ≤ P.card + A.card + B.card + C.card
  calc
    _ ≤ (P ∪ A ∪ B ∪ C).card := card_le_card hSub
    _ ≤ (P ∪ A ∪ B).card + C.card := card_union_le _ _
    _ ≤ ((P ∪ A).card + B.card) + C.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by have h := card_union_le P A; omega

def PowerRight (bad : ℕ → Prop) (γ : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ X : ℕ in atTop, (rightCount bad X : ℝ) ≤ C * (X : ℝ) ^ γ

def PowerPrefix (bad : ℕ → Prop) (γ : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ N : ℕ in atTop, (prefixCount bad N : ℝ) ≤ C * (N : ℝ) ^ γ

def PowerThreeScales (bad : ℕ → Prop) (γ : ℝ) : Prop :=
  ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∀ s ∈ ({9, 12, 16} : Finset ℕ),
    (rightCount bad (s * 2 ^ k) : ℝ) ≤ C * ((s * 2 ^ k : ℕ) : ℝ) ^ γ

theorem three_scales_of_right {bad : ℕ → Prop} {γ : ℝ} (h : PowerRight bad γ) :
    PowerThreeScales bad γ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  refine ⟨C, hC, eventually_atTop.mpr ⟨X₀, ?_⟩⟩
  intro k hk s hs
  apply hX₀
  have hp : k ≤ (2 : ℕ) ^ k := k.lt_two_pow_self.le
  have hs₁ : 1 ≤ s := by
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  exact hk.trans (hp.trans (Nat.le_mul_of_pos_left _ hs₁))

theorem right_of_prefix {bad : ℕ → Prop} {γ : ℝ} (h : PowerPrefix bad γ) : PowerRight bad γ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  refine ⟨C * (2 : ℝ) ^ γ, by positivity, eventually_atTop.mpr ⟨N₀, ?_⟩⟩
  intro X hX
  have hCumul := hN₀ (2 * X) (by omega)
  have hCard : (rightCount bad X : ℝ) ≤ prefixCount bad (2 * X) := by
    exact_mod_cast right_le_prefix bad X
  refine hCard.trans (hCumul.trans_eq ?_)
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X), mul_assoc]

theorem prefix_of_three_scales {bad : ℕ → Prop} {γ : ℝ} (hγ : 0 < γ)
    (h : PowerThreeScales bad γ) : PowerPrefix bad γ := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp h
  let M₀ := (2 : ℕ) ^ k₀
  have hM₀ : 0 < M₀ := by positivity
  let A := (16 * M₀ + 1 : ℕ) + 3 * C / ((2 : ℝ) ^ γ - 1)
  have hRatio : 1 < (2 : ℝ) ^ γ := Real.one_lt_rpow (by norm_num) hγ
  have hA : 0 < A := by dsimp [A]; positivity
  have hRec : 3 * C ≤ A * ((2 : ℝ) ^ γ - 1) := by
    dsimp [A]
    rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hRatio.ne')]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hRatio.le))
  have hAll (j : ℕ) : (prefixCount bad (16 * (M₀ * 2 ^ j)) : ℝ) ≤
      A * ((16 * (M₀ * 2 ^ j) : ℕ) : ℝ) ^ γ := by
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      have hCards : (prefixCount bad (16 * M₀) : ℝ) ≤ (16 * M₀ + 1 : ℕ) := by
        exact_mod_cast (show prefixCount bad (16 * M₀) ≤ 16 * M₀ + 1 by
          unfold prefixCount
          exact card_filter_le _ _ |>.trans_eq (card_range _))
      have hA₀ : ((16 * M₀ + 1 : ℕ) : ℝ) ≤ A := by
        dsimp [A]
        exact le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hRatio.le))
      have hBase : (1 : ℝ) ≤ ((16 * M₀ : ℕ) : ℝ) ^ γ := by
        apply Real.one_le_rpow _ hγ.le
        exact_mod_cast (show 1 ≤ 16 * M₀ by omega)
      exact hCards.trans (hA₀.trans (le_mul_of_one_le_right hA.le hBase))
    | succ j ih =>
      let M := M₀ * 2 ^ j
      let U := ((16 * M : ℕ) : ℝ) ^ γ
      have hUpper (s : ℕ) (hs : s ∈ ({9, 12, 16} : Finset ℕ)) :
          (rightCount bad (s * M) : ℝ) ≤ C * U := by
        have hB := hk₀ (k₀ + j) (Nat.le_add_right _ _) s hs
        rw [pow_add] at hB
        change (rightCount bad (s * M) : ℝ) ≤ C * ((s * M : ℕ) : ℝ) ^ γ at hB
        have hs₁ : s ≤ 16 := by
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> omega
        have hCast : ((s * M : ℕ) : ℝ) ≤ ((16 * M : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right M hs₁
        exact hB.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hCast hγ.le) hC.le)
      have hBand : (prefixCount bad (32 * M) : ℝ) ≤ (prefixCount bad (16 * M) : ℝ) +
          (rightCount bad (9 * M) : ℝ) + (rightCount bad (12 * M) : ℝ) +
            (rightCount bad (16 * M) : ℝ) := by
        exact_mod_cast band_bound bad M
      change (prefixCount bad (16 * M) : ℝ) ≤ A * U at ih
      have hAll' : (prefixCount bad (32 * M) : ℝ) ≤ (A + 3 * C) * U := by
        linarith only [hBand, ih, hUpper 9 (by simp), hUpper 12 (by simp), hUpper 16 (by simp)]
      have hGrow : A + 3 * C ≤ A * (2 : ℝ) ^ γ := by linarith only [hRec]
      have hMul : ((32 * M : ℕ) : ℝ) ^ γ = (2 : ℝ) ^ γ * U := by
        dsimp [U]
        rw [show 32 * M = 2 * (16 * M) by omega, Nat.cast_mul]
        exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      have hTarget : 16 * (M₀ * 2 ^ (j + 1)) = 32 * M := by
        simp only [M, pow_succ]
        ring
      rw [hTarget, hMul]
      exact hAll'.trans (by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ U))
  refine ⟨A * (16 * (M₀ : ℝ)) ^ γ, by positivity, eventually_atTop.mpr ⟨1, ?_⟩⟩
  intro N hN
  let k := Nat.log 2 N
  have hPowLo : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hPowHi : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) N
  have hNext : N ≤ 16 * (M₀ * 2 ^ k) := by
    rw [pow_succ] at hPowHi
    have hAux := Nat.le_mul_of_pos_left (2 ^ k) hM₀
    omega
  have hMono : (prefixCount bad N : ℝ) ≤ prefixCount bad (16 * (M₀ * 2 ^ k)) := by
    exact_mod_cast prefix_mono bad hNext
  have hRpow : ((16 * (M₀ * 2 ^ k) : ℕ) : ℝ) ^ γ ≤ (16 * (M₀ : ℝ)) ^ γ * (N : ℝ) ^ γ := by
    rw [show 16 * (M₀ * 2 ^ k) = (16 * M₀) * 2 ^ k by ring, Nat.cast_mul, Real.mul_rpow
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hPowLo) hγ.le) (by positivity)
  exact hMono.trans ((hAll k).trans (by
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hRpow hA.le)))

theorem right_iff_prefix {bad : ℕ → Prop} {γ : ℝ} (hγ : 0 < γ) :
    PowerRight bad γ ↔ PowerPrefix bad γ :=
  ⟨fun h => prefix_of_three_scales hγ (three_scales_of_right h), right_of_prefix⟩

theorem right_iff_three_scales {bad : ℕ → Prop} {γ : ℝ} (hγ : 0 < γ) :
    PowerRight bad γ ↔ PowerThreeScales bad γ :=
  ⟨three_scales_of_right, fun h => right_of_prefix (prefix_of_three_scales hγ h)⟩

/-- Numbers missed by every single-grid scan, restricted to the original target residue. -/
def dyadicBlind (n : ℕ) : Prop := n % 6 = 4 ∧ ∀ k : ℕ, n ∉ rightWindow (2 ^ k)

@[simp] theorem dyadic_blind_right_count (k : ℕ) : rightCount dyadicBlind (2 ^ k) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  exact (mem_filter.mp hn).2.2 k (mem_filter.mp hn).1

private theorem in_dyadic_gap {k n : ℕ} (hn₁ : 2 * 2 ^ k < n) (hn₂ : n ≤ 3 * 2 ^ k) :
    ∀ j : ℕ, n ∉ rightWindow (2 ^ j) := by
  intro j hn
  obtain ⟨hLeft, hRight⟩ := mem_Icc.mp hn
  by_cases hj : j ≤ k
  · have hPow : (2 : ℕ) ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hj
    omega
  · have hPow : (2 : ℕ) ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hPow
    omega

/-- Sampling only at powers of two misses linearly many targets even in the required residue. -/
theorem dyadic_blind_prefix_lower (k : ℕ) : (2 ^ k) / 6 ≤ prefixCount dyadicBlind (3 * 2 ^ k) := by
  let M := 2 ^ k
  let f (j : ℕ) := 6 * ((2 * M + 2) / 6 + j) + 4
  calc
    M / 6 = (range (M / 6)).card := (card_range _).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn f
      · intro j hj
        have hLt := mem_range.mp hj
        have hLow : 2 * M < f j := by dsimp [f]; omega
        have hHigh : f j ≤ 3 * M := by dsimp [f]; omega
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hHigh),
          ⟨by dsimp [f]; omega, in_dyadic_gap hLow hHigh⟩⟩
      · intro i _ j _ hEq
        dsimp [f] at hEq
        omega

abbrev failure (n : ℕ) : Prop := n % 6 = 4 ∧
  ¬∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
    ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
    (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2

private theorem right_failure_count (X : ℕ) :
    rightCount failure X = ((Icc (X + X / 2 + 1) (2 * X)).filter failure).card := by
  unfold rightCount rightWindow
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]

theorem frozen_iff_three_scales :
    (∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter failure).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) ↔
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ PowerThreeScales failure (1 - δ) := by
  constructor
  · rintro ⟨δ, C, hδ, hδ₁, hC, X₀, hBound⟩
    refine ⟨δ, hδ, hδ₁, three_scales_of_right ⟨C, hC, eventually_atTop.mpr ⟨X₀, ?_⟩⟩⟩
    intro X hX
    rw [right_failure_count]
    exact hBound X hX
  · rintro ⟨δ, hδ, hδ₁, hBound⟩
    obtain ⟨C, hC, h⟩ := (right_iff_three_scales (sub_pos.mpr hδ₁)).mpr hBound
    simp only [right_failure_count] at h
    exact ⟨δ, C, hδ, hδ₁, hC, eventually_atTop.mp h⟩

#print axioms frozen_iff_three_scales
#print axioms dyadic_blind_prefix_lower

end Chen39ScaleBridge
