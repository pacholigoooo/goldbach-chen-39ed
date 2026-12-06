import Chen39SparseAPOriginal
import Chen39CofactorPrimeSieve

/-!
The canonical left main term is a scalar times the two exact anchor
conditions. A nonnegative right weight can be paired with this main term
and the existing left residual without a domination hypothesis by the
canonical right Chen weight.
-/

namespace Chen39CofactorLeftModel

open Finset Chen39CofactorPrimeSieve
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39FourMoment
open scoped Classical

theorem canonical_model_eq_clean_indicator (N Q p : ℕ) (η τ : ℝ) :
    canonicalModel N Q η τ p =
      if p ∈ Ioc N (2 * N) ∧
          Clean (smallCut (3 * N) Q) p ∧ Clean (smallCut (3 * N) Q) (p + 2)
        then modelScalar (3 * N) Q η τ else 0 := by
  unfold canonicalModel
  rw [rough_on_block]
  by_cases hp : p ∈ Ioc N (2 * N)
  · by_cases hClean : Clean (smallCut (3 * N) Q) p ∧
      Clean (smallCut (3 * N) Q) (p + 2) <;>
      simp [onBlock, ind, hp, hClean]
  · simp [onBlock, hp]

/-- The clean right mass in an actual row pays the whole left model term. -/
theorem row_model_eq_clean_mass {N Q T d a c : ℕ} (η τ : ℝ) {R : ℕ → ℝ}
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0) :
    rowPair T d a c (canonicalModel N Q η τ) R =
      modelScalar (3 * N) Q η τ *
        ∑ q ∈ (rowLine N T d a c).filter (fun q =>
          Clean (smallCut (3 * N) Q) (T - q) ∧ Clean (smallCut (3 * N) Q) (T - q + 2)),
          R q := by
  have hOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalModel N Q η τ p = 0 := by
    simp [canonical_model_eq_clean_indicator, hp]
  rw [rowPair_eq_sum_line hOut hRout, sum_filter, mul_sum]
  apply sum_congr rfl
  intro q hq
  have hp := (mem_rowLine.mp hq).2.2.1
  by_cases hClean : Clean (smallCut (3 * N) Q) (T - q) ∧
      Clean (smallCut (3 * N) Q) (T - q + 2) <;>
    simp [canonical_model_eq_clean_indicator, hp, hClean]

/-- For a fixed right weight, the original pointwise left minorant incurs
one left debit on that same weight. -/
theorem canonical_one_side_row_lower {N Q b W K T d a c : ℕ} {η τ c₀ C δ : ℝ}
    {R : ℕ → ℝ} (hBlock : RankedBlock N Q b W K η τ c₀ C δ)
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0)
    (hR : ∀ q, 0 ≤ R q) :
    rowPair T d a c (canonicalModel N Q η τ) R +
      rowPair T d a c (canonicalU N Q b η τ) R -
        rowPair T d a c (canonicalDebit N Q b η C δ) R ≤
      rowPair T d a c (canonicalGenuine N Q) R := by
  have hm (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalModel N Q η τ p = 0 := by
    simp [canonical_model_eq_clean_indicator, hp]
  have hu (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalU N Q b η τ p = 0 := by
    simp [canonicalU, onBlock, hp]
  have hv (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalDebit N Q b η C δ p = 0 := by
    simp [canonicalDebit, onBlock, hp]
  have hν (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalGenuine N Q p = 0 := by
    simp [canonicalGenuine, onBlock, hp]
  rw [rowPair_eq_sum_line hm hRout, rowPair_eq_sum_line hu hRout,
    rowPair_eq_sum_line hv hRout, rowPair_eq_sum_line hν hRout,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro q _
  simpa only [add_mul, sub_mul] using
    mul_le_mul_of_nonneg_right (canonical_lower hBlock (T - q)) (hR q)

#print axioms canonical_model_eq_clean_indicator
#print axioms row_model_eq_clean_mass
#print axioms canonical_one_side_row_lower

private def cofactorCoordinate {ℓ : ℕ} [Fact ℓ.Prime] (hFive : (5 : ZMod ℓ) ≠ 0) :
    ZMod ℓ ≃ ZMod ℓ where
  toFun a := 5 * a - 8
  invFun x := (5 : ZMod ℓ)⁻¹ * (x + 8)
  left_inv a := by
    change (5 : ZMod ℓ)⁻¹ * ((5 : ZMod ℓ) * a - 8 + 8) = a
    rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hFive, one_mul]
  right_inv x := by
    change (5 : ZMod ℓ) * ((5 : ZMod ℓ)⁻¹ * (x + 8)) - 8 = x
    rw [← mul_assoc, mul_inv_cancel₀ hFive, one_mul, add_sub_cancel_right]

/-- The additional root in the raw six-form row is exactly the zero residue
of the genuine prime variable. Coincident companion roots are allowed. -/
theorem forbidden_units_card_add_one {T ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 7 < ℓ) :
    (forbiddenUnits T ℓ).card + 1 = (rightRoots T ℓ).card := by
  have hFive : (5 : ZMod ℓ) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < ℓ)
      ((ZMod.natCast_eq_zero_iff 5 ℓ).mp h)
  let e := cofactorCoordinate hFive
  have hMap : (forbiddenUnits T ℓ).map e.toEmbedding =
      (ChenSixRoughWindow.rawRoots T ℓ).erase (-8) := by
    ext x
    rw [mem_map_equiv, mem_erase]
    have hZero : e.symm x ≠ 0 ↔ x ≠ -8 := by
      change (5 : ZMod ℓ)⁻¹ * (x + 8) ≠ 0 ↔ x ≠ -8
      rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hFive)]
      exact not_congr (eq_neg_iff_add_eq_zero).symm
    have hMul : (5 : ZMod ℓ) * e.symm x = x + 8 := by
      change (5 : ZMod ℓ) * ((5 : ZMod ℓ)⁻¹ * (x + 8)) = x + 8
      rw [← mul_assoc, mul_inv_cancel₀ hFive, one_mul]
    rw [forbiddenUnits, mem_filter, hZero, hMul]
    simp only [mem_univ, true_and]
    apply and_congr_right
    intro hx
    have h₀ : x + 8 = 8 ↔ x = 0 :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h₂ : x + 8 = 6 ↔ x = -2 :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have h₆ : x + 8 = 2 ↔ x = -6 :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    have hT : x + 8 = (T : ZMod ℓ) + 8 ↔ x = (T : ZMod ℓ) :=
      add_right_cancel_iff
    have hT₂ : x + 8 = (T : ZMod ℓ) + 10 ↔ x = (T : ZMod ℓ) + 2 :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simp only [companionRoots, ChenSixRoughWindow.rawRoots, mem_insert, mem_singleton,
      h₀, h₂, h₆, hT, hT₂, hx, false_or]
  have hMem : (-8 : ZMod ℓ) ∈ ChenSixRoughWindow.rawRoots T ℓ := by
    simp [ChenSixRoughWindow.rawRoots]
  have hCard := congrArg Finset.card hMap
  rw [card_map, card_erase_of_mem hMem] at hCard
  rw [rightRoots, ite_eq_left hℓ]
  have hPos := card_pos.mpr ⟨(-8 : ZMod ℓ), hMem⟩
  omega

noncomputable def cofactorUnitSurvival (T ℓ : ℕ) : ℝ :=
  if h : ℓ.Prime ∧ 7 < ℓ then
    letI : Fact ℓ.Prime := ⟨h.1⟩
    1 - ((forbiddenUnits T ℓ).card : ℝ) / ((ℓ : ℝ) - 1)
  else 1

theorem cofactor_unit_survival_eq {T ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 7 < ℓ) :
    cofactorUnitSurvival T ℓ =
      (1 - localMass (rightRoots T) ℓ) * (1 - (ℓ : ℝ)⁻¹)⁻¹ := by
  let _ : Fact ℓ.Prime := ⟨hp⟩
  have hCount : ((forbiddenUnits T ℓ).card : ℝ) + 1 = ((rightRoots T ℓ).card : ℝ) := by
    exact_mod_cast forbidden_units_card_add_one (T := T) hℓ
  have hPrimeOne : (1 : ℝ) < ℓ := by exact_mod_cast (show 1 < ℓ by omega)
  have hPrime : (0 : ℝ) < ℓ := zero_lt_one.trans hPrimeOne
  have hDen : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hPrimeOne.ne'
  have hInv : (1 - (ℓ : ℝ)⁻¹)⁻¹ = (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by
    rw [show 1 - (ℓ : ℝ)⁻¹ = ((ℓ : ℝ) - 1) / (ℓ : ℝ) by field_simp]
    exact inv_div _ _
  rw [cofactorUnitSurvival, dite_eq_left ⟨hp, hℓ⟩, localMass, hInv, ← hCount]
  field_simp [hPrime.ne', hDen]
  ring

theorem product_cofactor_unit_survival (T w : ℕ) :
    (∏ ℓ ∈ w.primesLE, cofactorUnitSurvival T ℓ) =
      density (rightRoots T) w *
        ∏ ℓ ∈ w.primesLE.filter (fun ℓ => 7 < ℓ), (1 - (ℓ : ℝ)⁻¹)⁻¹ := by
  unfold density
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro ℓ hℓ
  by_cases hSeven : 7 < ℓ
  · simpa only [ite_eq_left hSeven] using
      cofactor_unit_survival_eq (T := T) (Nat.prime_of_mem_primesLE hℓ) hSeven
  · simp [cofactorUnitSurvival, rightRoots, localMass, hSeven]

#print axioms forbidden_units_card_add_one
#print axioms product_cofactor_unit_survival

end Chen39CofactorLeftModel
