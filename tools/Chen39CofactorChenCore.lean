import Chen39CofactorPrimeSieve
import Chen39SparseAPModel
import Chen39OneSidedSquarefree

/-! A true right cofactor can be frozen before the left convolution. The
ordinary canonical debit applies to its integer support. -/

namespace Chen39CofactorChenCore

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary Chen39CofactorPrimeSieve
open scoped Classical Topology

open private QuantRowsToJoint39DebitBudget.weighted_old_debit
  QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots from QuantRowsToJoint39DebitBudget
open private ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions

abbrev scale (X : ℕ) := 3 * X / 5

noncomputable def hardTargets (X : ℕ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun T => T % 5 = 1 ∨ T % 5 = 4

/-- The right support depends on `X` and its cutoff, with a literal prime
    cofactor and a `P₃` shift on the same right integer. -/
noncomputable def cofactorRight (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun q =>
    Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧ (q + 6).primeFactorsList.length ≤ 3 ∧
      Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u

noncomputable def roughFiber (X T Z : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q =>
    q ≤ T ∧ T - q ∈ Ioc (scale X) (2 * scale X) ∧ Clean Z (T - q) ∧ Clean Z (T - q + 2)

noncomputable def chenFiber (X T w : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q =>
    q ≤ T ∧ T - q ∈ Ioc (scale X) (2 * scale X) ∧ IsChen (T - q) ∧
      Clean w (T - q) ∧ Clean w (T - q + 2)

noncomputable def commonRough (X T Z : ℕ) : Finset ℕ := roughFiber X T Z (cofactorRight X Z)

noncomputable def commonChen (X T Z w : ℕ) : Finset ℕ := chenFiber X T w (cofactorRight X Z)

def RelativeRoughSupply (η : ℝ) (targets : ℕ → Finset ℕ) (F : ℕ → ℕ → Finset ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop, ∀ T ∈ targets X,
    let Z := powerFloor X η
    a * (X : ℝ) * density (rightRoots T) Z ≤ ((roughFiber X T Z (F X Z)).card : ℝ)

/-- The only input from the Richert argument is the actual count measured
    against the six-root density at its common cutoff. -/
def RichertSupply (η : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop, ∀ T ∈ hardTargets X,
    let Z := powerFloor X η
    a * (X : ℝ) * density (rightRoots T) Z ≤ ((commonRough X T Z).card : ℝ)

theorem right_clean_of_cofactor {X Z q w : ℕ} (hw : w ≤ Z) (hq : q ∈ cofactorRight X Z) :
    RightClean w q := by
  obtain ⟨_, h₀, h₂, h₆, _, _, u, _, huZ, _, hu, he⟩ := mem_filter.mp hq
  intro p hp h7
  refine ⟨clean_mono hw h₀ p hp, clean_mono hw h₂ p hp, clean_mono hw h₆ p hp, ?_⟩
  intro hpDiv
  rw [he] at hpDiv
  have hpP := Nat.prime_of_mem_primesLE hp
  rcases hpP.dvd_mul.mp hpDiv with hp5 | hpU
  · have h := Nat.le_of_dvd (by decide : 0 < 5) hp5
    omega
  · have hp₁ := (Nat.mem_primesLE.mp hp).1
    rcases (Nat.dvd_prime hu).mp hpU with h | h
    · exact hpP.ne_one h
    · omega

noncomputable def rightWeight (N : ℕ) (S : Finset ℕ) (q : ℕ) : ℝ :=
  if q ∈ S then Real.log ((3 * N : ℕ) : ℝ) else 0

theorem right_weight_bounds (N : ℕ) (S : Finset ℕ) (q : ℕ) :
    0 ≤ rightWeight N S q ∧ rightWeight N S q ≤ Real.log ((3 * N : ℕ) : ℝ) := by
  unfold rightWeight
  split_ifs <;> exact ⟨by positivity, by first | exact le_rfl | positivity⟩

theorem right_weight_out {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Ioc N (2 * N))
    (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : rightWeight N S q = 0 :=
  ite_eq_right fun h => hq (hS h)

theorem cofactor_right_block (X Z : ℕ) : cofactorRight X Z ⊆ Ioc (scale X) (2 * scale X) :=
  filter_subset ..

/-- Ignore the primality of the right cofactor when paying the debit.
    Every rank slice still has all six roots of the original model. -/
theorem eventually_debit_against_rough_right :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T Q b W K : ℕ) (η τ c₀ C δ : ℝ) (S : Finset ℕ),
      let B := 3 * N
      let w := smallCut B Q
      let z := roughCut B η
      let L := Real.log (B : ℝ)
      RankedBlock N Q b W K η τ c₀ C δ → 0 ≤ C → 0 ≤ δ → D + 3 ≤ b →
      0 < rankAlpha Q → rankAlpha Q ≤ 1 → S ⊆ Ioc N (2 * N) →
      (∀ q ∈ S, RightClean w q) →
      rowPair T 1 0 0 (canonicalDebit N Q b η C δ) (rightWeight N S) ≤
        ((16 * C^3) * C₁ * ((δ + 18 / (2 : ℝ)^Q) / (rankAlpha Q)^D)) *
          (B : ℝ) * L^2 * density (rightRoots T) w + L^2 * ((B / z : ℕ) : ℝ) := by
  obtain ⟨C₁, D, hC₁, hOld⟩ := QuantRowsToJoint39DebitBudget.weighted_old_debit
  refine ⟨C₁, D, hC₁, hOld.mono ?_⟩
  intro N hOld T Q b W K η τ c₀ C δ S B w z L hBlock hC hδ hb hα hα₁ hS hClean
  let A := (rowLine N T 1 0 0).filter (fun q => q ∈ S)
  let P := A.image (fun q => T - q)
  let v := canonicalDebit N Q b η C δ
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hP : P ⊆ Ioc N (2 * N) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact (mem_rowLine.mp (mem_filter.mp hq).1).2.2.1
  have hSlice (y : ℕ) (_ : y ≤ w) : slice P y ⊆ sifted (leftRoots T) (min y w) 0 B := by
    intro p hp
    obtain ⟨hpP, hp₀, hp₂⟩ := mem_filter.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpP
    obtain ⟨hrow, hSup⟩ := mem_filter.mp hq
    obtain ⟨hqT, _, hpI, _, _⟩ := mem_rowLine.mp hrow
    apply QuantRowsToJoint39DebitBudget.mem_sifted_leftRoots hqT
      ((mem_Ioc.mp hpI).2.trans (by unfold B; omega))
    intro ℓ hℓ h7
    have hℓw : ℓ ∈ w.primesLE := Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hℓ).1.trans (min_le_right ..), Nat.prime_of_mem_primesLE hℓ⟩
    obtain ⟨h₀, h₂, h₆, h₈⟩ := hClean q hSup ℓ hℓw h7
    exact ⟨h₀, h₂, h₆, h₈, clean_mono (min_le_left ..) hp₀ ℓ hℓ,
      clean_mono (min_le_left ..) hp₂ ℓ hℓ⟩
  have hCost := hOld Q b W K w η τ c₀ C δ (rankAlpha Q) L (leftRoots T) P
    (fun _ => L) hBlock hC hδ hw le_rfl hb hα hα₁ hBlock.small.small_log
    (leftRoots_local T) hP hSlice (fun _ _ => le_rfl) (Real.log_natCast_nonneg B)
  have hVOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : v p = 0 := ite_eq_right hp
  calc
    _ = ∑ q ∈ A, v (T - q) * L := by
      rw [rowPair_eq_sum_line hVOut (right_weight_out hS)]
      simp only [A, sum_filter, rightWeight, mul_ite, mul_zero, L, B]
    _ = ∑ p ∈ P, v p * L := by
      symm
      apply sum_image
      intro q hq q' hq' he
      have hqT := (mem_rowLine.mp (mem_filter.mp hq).1).1
      have hq'T := (mem_rowLine.mp (mem_filter.mp hq').1).1
      change T - q = T - q' at he
      omega
    _ ≤ _ := hCost.trans_eq (by rw [leftRoots_density]; ring)

theorem pair_one (T : ℕ) (l r : ℕ → ℝ) : rowPair T 1 0 0 l r = pairValue T l r := by
  have h (g : ℕ → ℝ) : ChenPrescribedProgressions.mask 1 0 g = g := by
    funext q
    exact ite_eq_left (Nat.mod_one q)
  simp only [rowPair, h]

theorem model_lower_fiber {X T Z Q b W K : ℕ} {η τ c₀ C δ : ℝ} {S : Finset ℕ}
    (hI : S ⊆ Ioc (scale X) (2 * scale X))
    (hBlock : RankedBlock (scale X) Q b W K η τ c₀ C δ) (hc₀ : 0 ≤ c₀)
    (hwZ : smallCut (3 * scale X) Q ≤ Z) :
    let N := scale X
    let L := Real.log ((3 * N : ℕ) : ℝ)
    let m₀ := modelScalar (3 * N) Q η τ
    (m₀ * L) * ((roughFiber X T Z S).card : ℝ) ≤
      rowPair T 1 0 0 (canonicalModel N Q η τ) (rightWeight N S) := by
  intro N L m₀
  let w := smallCut (3 * N) Q
  let M := canonicalModel N Q η τ
  let A := roughFiber X T Z S
  have hOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : M p = 0 := by
    change m₀ * roughWeight (2 * N) w p = 0
    rw [rough_on_block, onBlock, ite_eq_right hp, mul_zero]
  have hSub : A ⊆ rowLine N T 1 0 0 := by
    intro q hq
    obtain ⟨hS, hqT, hpI, _, _⟩ := mem_filter.mp hq
    exact mem_rowLine.mpr ⟨hqT, hI hS, hpI, Nat.mod_one _, Nat.mod_one _⟩
  rw [rowPair_eq_sum_line hOut (right_weight_out hI)]
  calc
    _ = ∑ _q ∈ A, m₀ * L := by
      change (m₀ * L) * (A.card : ℝ) = _
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ q ∈ A, M (T - q) * rightWeight N S q := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hS, _, hpI, hp₀, hp₂⟩ := mem_filter.mp hq
      change m₀ * L = (m₀ * roughWeight (2 * N) w (T - q)) * rightWeight N S q
      rw [rough_on_block, onBlock, ite_eq_left hpI, rightWeight, ite_eq_left hS, ind,
        ite_eq_left (And.intro (clean_mono hwZ hp₀) (clean_mono hwZ hp₂)), mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ =>
      mul_nonneg (canonical_model_bounds hBlock hc₀ (T - q)).1 (right_weight_bounds N S q).1)

theorem genuine_upper_fiber (X T Q : ℕ) {S : Finset ℕ} (hI : S ⊆ Ioc (scale X) (2 * scale X)) :
    let N := scale X
    let L := Real.log ((3 * N : ℕ) : ℝ)
    rowPair T 1 0 0 (canonicalGenuine N Q) (rightWeight N S) ≤
      L^2 * ((chenFiber X T (smallCut (3 * N) Q) S).card : ℝ) := by
  intro N L
  let V := canonicalGenuine N Q
  let A := (rowLine N T 1 0 0).filter (fun q => q ∈ S ∧ V (T - q) ≠ 0)
  have hOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : V p = 0 := ite_eq_right hp
  rw [rowPair_eq_sum_line hOut (right_weight_out hI)]
  have hSub : A ⊆ chenFiber X T (smallCut (3 * N) Q) S := by
    intro q hq
    obtain ⟨hrow, hS, hv⟩ := mem_filter.mp hq
    obtain ⟨hqT, _, _, _, _⟩ := mem_rowLine.mp hrow
    obtain ⟨hpI, _, hpC, hp₀, hp₂⟩ := canonical_genuine_support hv
    exact mem_filter.mpr ⟨hS, hqT, hpI, hpC, hp₀, hp₂⟩
  calc
    _ = ∑ q ∈ A, V (T - q) * rightWeight N S q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q _ hq
      by_cases hS : q ∈ S
      · have hV : V (T - q) = 0 := by
          by_contra hno
          exact hq (mem_filter.mpr ⟨‹q ∈ rowLine N T 1 0 0›, hS, hno⟩)
        rw [hV, zero_mul]
      · simp only [rightWeight, ite_eq_right hS, mul_zero]
    _ ≤ ∑ _q ∈ A, L^2 := by
      apply sum_le_sum
      intro q _
      rw [pow_two]
      exact mul_le_mul (canonical_genuine_bounds N Q (T - q)).2 (right_weight_bounds N S q).2
        (right_weight_bounds N S q).1 (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (sq_nonneg L)
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using h

theorem model_lower_cofactor {X T Z Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (hBlock : RankedBlock (scale X) Q b W K η τ c₀ C δ) (hc₀ : 0 ≤ c₀)
    (hwZ : smallCut (3 * scale X) Q ≤ Z) :
    let N := scale X
    let L := Real.log ((3 * N : ℕ) : ℝ)
    let m₀ := modelScalar (3 * N) Q η τ
    (m₀ * L) * ((commonRough X T Z).card : ℝ) ≤
      rowPair T 1 0 0 (canonicalModel N Q η τ) (rightWeight N (cofactorRight X Z)) :=
  model_lower_fiber (cofactor_right_block X Z) hBlock hc₀ hwZ

theorem genuine_upper_cofactor (X T Z Q : ℕ) :
    let N := scale X
    let L := Real.log ((3 * N : ℕ) : ℝ)
    rowPair T 1 0 0 (canonicalGenuine N Q) (rightWeight N (cofactorRight X Z)) ≤
      L^2 * ((commonChen X T Z (smallCut (3 * N) Q)).card : ℝ) :=
  genuine_upper_fiber X T Q (cofactor_right_block X Z)

/-- On the same right support the exact left model and its residual pay
    for actual Chen mass. The right coefficient is preserved pointwise. -/
theorem genuine_lower_cofactor {N T Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    {S : Finset ℕ} (hBlock : RankedBlock N Q b W K η τ c₀ C δ) :
    rowPair T 1 0 0 (canonicalModel N Q η τ) (rightWeight N S) +
      rowPair T 1 0 0 (canonicalU N Q b η τ) (rightWeight N S) -
      rowPair T 1 0 0 (canonicalDebit N Q b η C δ) (rightWeight N S) ≤
      rowPair T 1 0 0 (canonicalGenuine N Q) (rightWeight N S) := by
  simp only [pair_one, pairValue, ← sum_add_distrib, ← sum_sub_distrib, ← add_mul, ← sub_mul]
  apply sum_le_sum
  intro p _
  exact mul_le_mul_of_nonneg_right (canonical_lower hBlock p) (right_weight_bounds N S (T - p)).1

#print axioms right_clean_of_cofactor
#print axioms eventually_debit_against_rough_right
#print axioms model_lower_cofactor
#print axioms genuine_upper_cofactor
#print axioms genuine_lower_cofactor

end Chen39CofactorChenCore
