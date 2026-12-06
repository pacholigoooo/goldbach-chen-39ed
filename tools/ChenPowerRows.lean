import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# Simultaneous genuine Chen representations in prescribed rows

The exceptional targets in the original right half of the dyadic interval can
be chosen simultaneously for every admissible row. Both summands are genuine
Chen primes and the additive relation is exact.
-/

namespace ChenPowerRows

open Finset Filter ChenSquareSample
open scoped Classical Topology

open private ChenPrescribedProgressions.box_exceptions_mod from
  Conjectures.Goldbach.ChenPrescribedProgressions

def window (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4)

def admissible (d n a b : ℕ) : Prop :=
  a < d ∧ b < d ∧ Nat.Coprime (a * (a + 2) * b * (b + 2)) d ∧ n % d = (a + b) % d

def represents (d n a b : ℕ) : Prop :=
  ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b

noncomputable def badTargets (X d : ℕ) : Finset ℕ :=
  (window X).filter (fun n => ∃ a b, admissible d n a b ∧ ¬ represents d n a b)

theorem represents_of_not_mem_badTargets {X d n a b : ℕ} (hn : n ∈ window X)
    (hGood : n ∉ badTargets X d) (hRow : admissible d n a b) : represents d n a b := by
  by_contra h
  exact hGood (mem_filter.mpr ⟨hn, a, b, hRow, h⟩)

private def scale (X : ℕ) : ℕ := 3 * X / 5

private noncomputable def rows (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range d)).filter (fun ab =>
    Nat.Coprime (ab.1 * (ab.1 + 2) * ab.2 * (ab.2 + 2)) d)

private noncomputable def boxBad (N d a b : ℕ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun n =>
    5 * (2 * N) ≤ 4 * n ∧ 4 * n ≤ 7 * (2 * N) ∧
    n % 6 = 4 ∧ n % d = (a + b) % d ∧ ¬ represents d n a b)

private theorem window_in_box {X n : ℕ} (hX : 120 ≤ X) (hn : n ∈ window X) :
    n ∈ range (4 * scale X + 1) ∧ 5 * (2 * scale X) ≤ 4 * n ∧
      4 * n ≤ 7 * (2 * scale X) ∧ n % 6 = 4 := by
  obtain ⟨hI, hSix⟩ := mem_filter.mp hn
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp hI
  unfold scale
  exact ⟨mem_range.mpr (by omega), by omega, by omega, hSix⟩

private theorem badTargets_subset_boxes {X : ℕ} (hX : 120 ≤ X) (d : ℕ) :
    badTargets X d ⊆ (rows d).biUnion (fun ab => boxBad (scale X) d ab.1 ab.2) := by
  intro n hn
  obtain ⟨hWin, a, b, hRow, hMissing⟩ := mem_filter.mp hn
  obtain ⟨ha, hb, hcop, hsum⟩ := hRow
  obtain ⟨hRange, hLo, hHi, hSix⟩ := window_in_box hX hWin
  refine mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩, hcop⟩
  · exact mem_filter.mpr ⟨hRange, hLo, hHi, hSix, hsum, hMissing⟩

private theorem rows_card_bound (d : ℕ) : ((rows d).card : ℝ) ≤ (d : ℝ) ^ 2 := by
  have h := card_le_card (filter_subset
    (fun ab : ℕ × ℕ => Nat.Coprime (ab.1 * (ab.1 + 2) * ab.2 * (ab.2 + 2)) d)
    ((range d) ×ˢ (range d)))
  rw [card_product, card_range] at h
  rw [sq, ← Nat.cast_mul]
  exact_mod_cast h

private theorem badTargets_card_of_rows {X d : ℕ} {K : ℝ} (hX : 120 ≤ X) (hK : 0 ≤ K)
    (hSingle : ∀ a b : ℕ, a < d → b < d →
      Nat.Coprime (a * (a + 2) * b * (b + 2)) d → ((boxBad (scale X) d a b).card : ℝ) ≤ K) :
    ((badTargets X d).card : ℝ) ≤ (d : ℝ) ^ 2 * K := by
  have hCover := (card_le_card (badTargets_subset_boxes hX d)).trans card_biUnion_le
  calc
    _ ≤ ∑ ab ∈ rows d, ((boxBad (scale X) d ab.1 ab.2).card : ℝ) := by exact_mod_cast hCover
    _ ≤ ∑ _ab ∈ rows d, K := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨hPair, hcop⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hPair
      exact hSingle _ _ (mem_range.mp ha) (mem_range.mp hb) hcop
    _ = ((rows d).card : ℝ) * K := by simp
    _ ≤ (d : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_right (rows_card_bound d) hK

private theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2 * b + 5)] with X hX
  unfold scale
  omega

private theorem polynomial_rows_fit {X d : ℕ} {θ : ℝ} (hX : 120 ≤ X)
    (hθ : θ ≤ 1 / 64) (hd : (d : ℝ) ≤ (X : ℝ) ^ θ) :
    (d : ℝ) ≤ (scale X : ℝ) ^ (1 / 32 : ℝ) := by
  have h1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hX3N : X ≤ 3 * scale X := by unfold scale; omega
  have h3N : 3 ≤ scale X := by unfold scale; omega
  have hXNN : X ≤ scale X ^ 2 :=
    hX3N.trans (by simpa only [pow_two] using Nat.mul_le_mul_right (scale X) h3N)
  calc
    (d : ℝ) ≤ (X : ℝ) ^ θ := hd
    _ ≤ (X : ℝ) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hθ
    _ ≤ ((scale X : ℝ) ^ 2) ^ (1 / 64 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hXNN) (by norm_num)
    _ = (scale X : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (scale X))]
      norm_num

private theorem eventually_row_bound :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) →
        ((badTargets X d).card : ℝ) ≤ 4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, hκ, hκMax, hBox⟩ := ChenPrescribedProgressions.box_exceptions_mod
  refine ⟨κ, hκ, hκMax, ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), scale_tendsto.eventually hBox] with X hX hBoxes
  intro d hd hdX
  have hdN := polynomial_rows_fit hX le_rfl hdX
  have hNX : (scale X : ℝ) ≤ X := by exact_mod_cast (show scale X ≤ X by unfold scale; omega)
  have hPow : (scale X : ℝ) ^ (1 - 3 * κ / 2) ≤ (X : ℝ) ^ (1 - 3 * κ / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith)
  calc
    _ ≤ (d : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - 3 * κ / 2)) := by
      apply badTargets_card_of_rows hX (by positivity)
      intro a b ha hb hcop
      have hBoxRow : ((boxBad (scale X) d a b).card : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (scale X : ℝ) ^ (1 - 3 * κ / 2) :=
        hBoxes d a b hd hdN ha hb hcop
      exact hBoxRow.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
    _ = _ := by ring

private theorem card_bound_absorb {X d : ℕ} {κ θ : ℝ} (hX : 1 ≤ X)
    (hθ : 0 < θ) (hθκ : θ ≤ κ / 16)
    (hd : (d : ℝ) ≤ (X : ℝ) ^ θ) :
    4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) ≤
      4 * (X : ℝ) ^ (1 - κ - θ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hPower := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 4
  calc
    _ ≤ 4 * (((X : ℝ) ^ θ) ^ 4) * (X : ℝ) ^ (1 - 3 * κ / 2) := by
      gcongr
    _ = 4 * (X : ℝ) ^ (θ * 4 + (1 - 3 * κ / 2)) := by
      rw [← Real.rpow_mul_natCast hx.le, mul_assoc, Real.rpow_add hx]
      norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)

/-- At each sufficiently large scale, one power-saving exceptional set suffices
    for all admissible rows of each individual polynomially bounded modulus. -/
theorem eventually_bad_targets_power :
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
        ((badTargets X d).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκMax, hRaw⟩ := eventually_row_bound
  let θ := min (κ / 16) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  refine ⟨θ, κ, hθ, hκ, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRaw] with X hX hRows
  intro d hd hdX
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hdRaw := hdX.trans (Real.rpow_le_rpow_of_exponent_le hx (min_le_right _ _))
  calc
    _ ≤ 4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) := hRows d hd hdRaw
    _ ≤ 4 * (X : ℝ) ^ (1 - κ - θ) := card_bound_absorb hX hθ (min_le_left _ _) hdX
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)

/-- The same small exceptional set can in fact be chosen for all such moduli
    simultaneously, so the modulus and the row may both depend on the target. -/
theorem eventually_shared_bad_targets_power :
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ B : Finset ℕ, ((B.card : ℝ)) ≤ 4 * (X : ℝ) ^ (1 - δ) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ θ → badTargets X d ⊆ B := by
  obtain ⟨κ, hκ, hκMax, hRaw⟩ := eventually_row_bound
  let θ := min (κ / 16) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  refine ⟨θ, κ, hθ, hκ, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRaw] with X hX hRows
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  let K := ⌊(X : ℝ) ^ θ⌋₊
  have hK : (K : ℝ) ≤ (X : ℝ) ^ θ := Nat.floor_le (by positivity)
  let D := Ioc 0 K
  let B := D.biUnion (badTargets X)
  refine ⟨B, ?_, ?_⟩
  · have hCover : (B.card : ℝ) ≤ ∑ d ∈ D, ((badTargets X d).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := D) (t := badTargets X))
    have hD : D.card = K := by simp [D]
    calc
      _ ≤ ∑ d ∈ D, ((badTargets X d).card : ℝ) := hCover
      _ ≤ ∑ _d ∈ D, 4 * (X : ℝ) ^ (1 - κ - θ) := by
        apply sum_le_sum
        intro d hmem
        obtain ⟨hPos, hdk⟩ := mem_Ioc.mp hmem
        have hdX : (d : ℝ) ≤ (X : ℝ) ^ θ := (Nat.cast_le.mpr hdk).trans hK
        have hdRaw := hdX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _))
        exact (hRows d hPos hdRaw).trans (card_bound_absorb hX hθ (min_le_left _ _) hdX)
      _ = (K : ℝ) * (4 * (X : ℝ) ^ (1 - κ - θ)) := by simp [hD]
      _ ≤ (X : ℝ) ^ θ * (4 * (X : ℝ) ^ (1 - κ - θ)) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hx]
        congr 2
        ring
  · intro d hd hdX n hn
    apply mem_biUnion.mpr
    refine ⟨d, mem_Ioc.mpr ⟨hd, ?_⟩, hn⟩
    exact Nat.le_floor hdX

#print axioms represents_of_not_mem_badTargets
#print axioms eventually_bad_targets_power
#print axioms eventually_shared_bad_targets_power

end ChenPowerRows
