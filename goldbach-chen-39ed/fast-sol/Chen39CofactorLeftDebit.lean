import Chen39SparseAPTransfer

/-! The one-sided left budget accepts any capped right weight with the
four right roughness conditions, including a prime cofactor selector. -/

namespace Chen39CofactorLeftDebit

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier
open QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment QuantRowsToJoint39DebitBudget
open Chen39SparseAPTransfer
open scoped Classical Topology

open private QuantRowsToJoint39DebitBudget.weighted_old_debit
  QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots from QuantRowsToJoint39DebitBudget

/-- The actual right support supplies the other four roots in each reflected left slice. -/
theorem eventually_reflected_left_debit :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K Y : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (R : ℕ → ℝ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      RankedBlock N Q b W K η τ c₀ C δ → 0 ≤ C → 0 ≤ δ →
      2 ≤ Y → Y ≤ w → D + 3 ≤ b → 0 < ζ → ζ ≤ 1 →
      ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      (∀ q ∈ A, q ≤ T ∧ T - q ∈ Ioc N (2 * N)) →
      (∀ q ∈ A, R q ≠ 0 → RightClean Y q) →
      (∀ q ∈ A, R q ≤ M) → 0 ≤ M →
      (∑ q ∈ A, canonicalDebit N Q b η C δ (T - q) * R q) ≤
        M * ((16 * C ^ 3 * L) * (C₁ * (B : ℝ) * density (rightRoots T) w *
          ((δ + 18 / (2 : ℝ) ^ Q) / ζ ^ D)) + L * ((B / z : ℕ) : ℝ)) := by
  obtain ⟨C₁, D, hC₁, hDebit⟩ := QuantRowsToJoint39DebitBudget.weighted_old_debit
  refine ⟨C₁, D, hC₁, ?_⟩
  filter_upwards [hDebit] with N hDebit
  intro T Q b W K Y η τ c₀ C δ ζ M A R B w z L hBlock hC hδ
    hY hYw hb hζ hζOne hLog hLine hClean hCap hM
  let Alive := A.filter (fun q => R q ≠ 0)
  let P := Alive.image (fun q => T - q)
  let v := canonicalDebit N Q b η C δ
  have hEq : (∑ q ∈ A, v (T - q) * R q) = ∑ p ∈ P, v p * R (T - p) := by
    have hAlive : ∑ q ∈ Alive, v (T - q) * R q = ∑ q ∈ A, v (T - q) * R q := by
      apply sum_subset (filter_subset ..)
      intro q hq hNotAlive
      have hZero : R q = 0 := by
        by_contra h
        exact hNotAlive (mem_filter.mpr ⟨hq, h⟩)
      rw [hZero, mul_zero]
    rw [← hAlive]
    unfold P
    rw [sum_image]
    · apply sum_congr rfl
      intro q hq
      rw [Nat.sub_sub_self (hLine q (mem_filter.mp hq).1).1]
    · intro q hq r hr he
      have hqT := (hLine q (mem_filter.mp hq).1).1
      have hrT := (hLine r (mem_filter.mp hr).1).1
      change T - q = T - r at he
      omega
  have hP : P ⊆ Ioc N (2 * N) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (hLine q (mem_filter.mp hq).1).2
  have hSlice (y : ℕ) (_hy : y ≤ w) : slice P y ⊆ sifted (leftRoots T) (min y Y) 0 B := by
    intro p hp
    obtain ⟨hpP, hp₀, hp₂⟩ := mem_filter.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpP
    obtain ⟨hqA, hqR⟩ := mem_filter.mp hq
    obtain ⟨hqT, hqP⟩ := hLine q hqA
    have hpB : T - q ≤ B := (mem_Ioc.mp hqP).2.trans (by dsimp only [B]; omega)
    apply QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots hqT hpB
    intro ℓ hℓ hSeven
    obtain ⟨hℓle, hℓPrime⟩ := Nat.mem_primesLE.mp hℓ
    have hℓY : ℓ ∈ Y.primesLE :=
      Nat.mem_primesLE.mpr ⟨hℓle.trans (min_le_right y Y), hℓPrime⟩
    obtain ⟨hq₀, hq₂, hq₆, hq₈⟩ := hClean q hqA hqR ℓ hℓY hSeven
    exact ⟨hq₀, hq₂, hq₆, hq₈, clean_mono (min_le_left y Y) hp₀ ℓ hℓ,
      clean_mono (min_le_left y Y) hp₂ ℓ hℓ⟩
  have hReflectedCap (p : ℕ) (hp : p ∈ P) : R (T - p) ≤ M := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    have hqA := (mem_filter.mp hq).1
    rw [Nat.sub_sub_self (hLine q hqA).1]
    exact hCap q hqA
  have hBound := hDebit Q b W K Y η τ c₀ C δ ζ M (leftRoots T) P (fun p => R (T - p))
    hBlock hC hδ hY hYw hb hζ hζOne hLog (leftRoots_local T) hP hSlice hReflectedCap hM
  rw [leftRoots_density] at hBound
  rw [hEq]
  exact hBound

/-- With the exact left mask the transfer uses one copy of the actual debit. -/
theorem row_pair_lower_with_actual_debit {N Q b W K T d a c : ℕ} {η τ c₀ C δ : ℝ}
    {R : ℕ → ℝ} (hBlock : RankedBlock N Q b W K η τ c₀ C δ)
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0) (hR : ∀ q, 0 ≤ R q) :
    rowPair T d a c (canonicalModel N Q η τ) R +
      rowPair T d a c (canonicalU N Q b η τ) R -
      lineDebit N T d a c (canonicalDebit N Q b η C δ) R ≤
      rowPair T d a c (canonicalGenuine N Q) R := by
  have hModelOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalModel N Q η τ p = 0 := by
    rw [canonicalModel, rough_on_block, onBlock, ite_eq_right hp, mul_zero]
  have hUout (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalU N Q b η τ p = 0 :=
    ite_eq_right hp
  have hGenuineOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalGenuine N Q p = 0 :=
    ite_eq_right hp
  rw [rowPair_eq_sum_line hModelOut hRout, rowPair_eq_sum_line hUout hRout,
    rowPair_eq_sum_line hGenuineOut hRout, lineDebit, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro q _
  simpa only [add_mul, sub_mul] using
    mul_le_mul_of_nonneg_right (canonical_lower hBlock (T - q)) (hR q)

#print axioms eventually_reflected_left_debit
#print axioms row_pair_lower_with_actual_debit

end Chen39CofactorLeftDebit
