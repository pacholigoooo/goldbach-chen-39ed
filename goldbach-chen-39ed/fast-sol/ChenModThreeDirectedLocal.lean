import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree

namespace ChenModThreeDirectedLocal

open Finset
open scoped Classical

theorem unit_product_weight_sum (M : ℕ) [NeZero M] (a : (ZMod M)ˣ)
    (W : (ZMod M)ˣ → ℝ) :
    (∑ b, W (a * b)) = ∑ t, W t :=
  Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)

/-- A fixed CRT weight supported in class 2 modulo 3 has the same sum after
multiplication by a unit with either class and restricting to the other one. -/
theorem directed_unit_weight_sum {M : ℕ} [NeZero M] (hM : 3 ∣ M) (a : (ZMod M)ˣ)
    {i j : ZMod 3} (ha : ZMod.castHom hM (ZMod 3) (a : ZMod M) = i) (hij : i * j = 2)
    (W : (ZMod M)ˣ → ℝ)
    (hW : ∀ t : (ZMod M)ˣ, ZMod.castHom hM (ZMod 3) (t : ZMod M) ≠ 2 → W t = 0) :
    (∑ b : (ZMod M)ˣ, if ZMod.castHom hM (ZMod 3) (b : ZMod M) = j then W (a * b) else 0) =
      ∑ t, W t := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← unit_product_weight_sum M a W]
  apply sum_congr rfl
  intro b _
  by_cases hb : ZMod.castHom hM (ZMod 3) (b : ZMod M) = j
  · simp only [hb, ite_true]
  · rw [ite_eq_right hb]
    symm
    apply hW
    intro ht
    have hi : i ≠ 0 := fun h =>
      (by decide : (0 : ZMod 3) ≠ 2) (by simpa only [h, zero_mul] using hij)
    apply hb
    apply mul_left_cancel₀ hi
    rw [hij]
    simpa only [Units.val_mul, map_mul, ha] using ht

/-- In the forced-five branch, with `t = q + 6`, these roots correspond
to the five other linear forms in the genuine representation. -/
noncomputable def targetRoots (n ℓ : ℕ) : Finset (ZMod ℓ) :=
  {6, 4, -2, (n : ZMod ℓ) + 6, (n : ZMod ℓ) + 8}

noncomputable def targetUnits (n ℓ : ℕ) [Fact ℓ.Prime] : Finset (ZMod ℓ) :=
  univ \ insert 0 (targetRoots n ℓ)

noncomputable def switchedUnits (n ℓ : ℕ) [Fact ℓ.Prime] (a : ZMod ℓ) : Finset (ZMod ℓ) :=
  univ.filter fun b => b ≠ 0 ∧ a * b ∉ targetRoots n ℓ

theorem targetUnits_card (n ℓ : ℕ) [Fact ℓ.Prime] :
    (targetUnits n ℓ).card = ℓ - 1 - ((targetRoots n ℓ).erase 0).card := by
  have hInsert : insert 0 (targetRoots n ℓ) = insert 0 ((targetRoots n ℓ).erase 0) := by
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [targetUnits, card_sdiff, inter_univ, card_univ, ZMod.card,
    hInsert, card_insert_of_notMem (notMem_erase _ _)]
  omega

/-- Any unit factor, from either of the modulo-three orientations, gives the
same finite local kernel as a prime value of the product. -/
theorem switchedUnits_card {n ℓ : ℕ} [Fact ℓ.Prime] {a : ZMod ℓ} (ha : a ≠ 0) :
    (switchedUnits n ℓ a).card = (targetUnits n ℓ).card := by
  refine card_bij' (fun b _ => a * b) (fun t _ => a⁻¹ * t) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨_, hZero, hRoot⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, not_or]
    exact ⟨mul_ne_zero ha hZero, hRoot⟩
  · intro t ht
    have hTarget : t ≠ 0 ∧ t ∉ targetRoots n ℓ := by
      simpa only [targetUnits, mem_sdiff, mem_univ, true_and, mem_insert, not_or] using ht
    obtain ⟨hZero, hRoot⟩ := hTarget
    have hProduct : a * (a⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    refine mem_filter.mpr ⟨mem_univ _, mul_ne_zero (inv_ne_zero ha) hZero, ?_⟩
    simpa only [hProduct] using hRoot
  · intro b _
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  · intro t _
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem targetUnits_card_lower (n ℓ : ℕ) [Fact ℓ.Prime] : ℓ - 6 ≤ (targetUnits n ℓ).card := by
  have hCard : (targetRoots n ℓ).card ≤ 5 := by
    unfold targetRoots
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
  have hErase := card_le_card (erase_subset (0 : ZMod ℓ) (targetRoots n ℓ))
  rw [targetUnits_card]
  omega

/-- When the switched factor is the test prime itself, all five accompanying
forms pass at that prime exactly when neither left form collides with it. -/
theorem switchedUnits_card_zero (n ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 7 ≤ ℓ) :
    (switchedUnits n ℓ 0).card = if ℓ ∣ (n + 6) * (n + 8) then 0 else ℓ - 1 := by
  have cast_ne_zero {k : ℕ} (hk : 0 < k) (hkℓ : k < ℓ) : (k : ZMod ℓ) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hk hkℓ ((ZMod.natCast_eq_zero_iff k ℓ).mp h)
  have h6 : (0 : ZMod ℓ) ≠ 6 := (cast_ne_zero (k := 6) (by decide) (by omega)).symm
  have h4 : (0 : ZMod ℓ) ≠ 4 := (cast_ne_zero (k := 4) (by decide) (by omega)).symm
  have h2 : (0 : ZMod ℓ) ≠ -2 := by
    intro h
    exact cast_ne_zero (k := 2) (by decide) (by omega) (neg_eq_zero.mp h.symm)
  have hN6 : ((0 : ZMod ℓ) = (n : ZMod ℓ) + 6) ↔ ℓ ∣ n + 6 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, eq_comm] using ZMod.natCast_eq_zero_iff (n + 6) ℓ
  have hN8 : ((0 : ZMod ℓ) = (n : ZMod ℓ) + 8) ↔ ℓ ∣ n + 8 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, eq_comm] using ZMod.natCast_eq_zero_iff (n + 8) ℓ
  have hp : ℓ.Prime := Fact.out
  have hRoot : (0 : ZMod ℓ) ∈ targetRoots n ℓ ↔ ℓ ∣ (n + 6) * (n + 8) := by
    simpa only [targetRoots, mem_insert, mem_singleton, h6, h4, h2, false_or, hN6, hN8]
      using (hp.dvd_mul (m := n + 6) (n := n + 8)).symm
  by_cases h : ℓ ∣ (n + 6) * (n + 8)
  · simp [switchedUnits, h, hRoot.mpr h]
  · have hGood : (0 : ZMod ℓ) ∉ targetRoots n ℓ := fun hh => h (hRoot.mp hh)
    rw [ite_eq_right h, switchedUnits]
    have hf : univ.filter (fun b : ZMod ℓ => b ≠ 0 ∧ 0 * b ∉ targetRoots n ℓ) = univ.erase 0 := by
      ext b
      simp [hGood]
    rw [hf, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

/-- On the full-product squarefree branch the switched product shares no
prime factor with either left target shift. -/
theorem coprime_left_collisions {n p t : ℕ} (hSum : t + p = n + 6)
    (hs : Squarefree (t * (p * (p + 2)))) :
    t.Coprime ((n + 6) * (n + 8)) := by
  refine Nat.coprime_of_dvd fun r hr ht hD => ?_
  have hp : n + 6 - t = p := by omega
  have hp₂ : n + 8 - t = p + 2 := by omega
  have hLeft : r ∣ p * (p + 2) := by
    rcases hr.dvd_mul.mp hD with h | h
    · exact dvd_mul_of_dvd_left (hp ▸ Nat.dvd_sub h ht) _
    · exact dvd_mul_of_dvd_right (hp₂ ▸ Nat.dvd_sub h ht) _
  exact Nat.squarefree_iff_prime_squarefree.mp hs r hr (mul_dvd_mul ht hLeft)

/-- The harmonic Mangoldt mass removed by the target's collision primes in
a medium or large switched factor band. -/
theorem collision_factor_weight_le (D Y : ℕ) (hD : D ≠ 0) (hY : 0 < Y) :
    (∑ ℓ ∈ D.primeFactors.filter (fun ℓ => Y ≤ ℓ), Real.log (ℓ : ℝ) / (ℓ : ℝ)) ≤
      Real.log (D : ℝ) / (Y : ℝ) := by
  let S := D.primeFactors.filter (fun ℓ => Y ≤ ℓ)
  have hPrime (ℓ : ℕ) (h : ℓ ∈ S) : ℓ.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hY₀ : 0 < (Y : ℝ) := Nat.cast_pos.mpr hY
  have hProdDvd : (∏ ℓ ∈ S, ℓ) ∣ D :=
    (prod_dvd_prod_of_subset S D.primeFactors id (filter_subset _ _)).trans D.prod_primeFactors_dvd
  have hProdPos : 0 < ∏ ℓ ∈ S, (ℓ : ℝ) :=
    prod_pos fun ℓ h => Nat.cast_pos.mpr (hPrime ℓ h).pos
  have hProdLe : (∏ ℓ ∈ S, (ℓ : ℝ)) ≤ (D : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hProdDvd
  calc
    _ ≤ ∑ ℓ ∈ S, Real.log (ℓ : ℝ) / (Y : ℝ) := by
      apply sum_le_sum
      intro ℓ h
      exact div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.mpr (hPrime ℓ h).one_lt.le))
        hY₀ (Nat.cast_le.mpr (mem_filter.mp h).2)
    _ = (∑ ℓ ∈ S, Real.log (ℓ : ℝ)) / (Y : ℝ) := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hY₀.le
      rw [← Real.log_prod (fun ℓ h => Nat.cast_ne_zero.mpr (hPrime ℓ h).ne_zero)]
      exact Real.log_le_log hProdPos hProdLe

#print axioms unit_product_weight_sum
#print axioms directed_unit_weight_sum
#print axioms targetUnits_card
#print axioms switchedUnits_card
#print axioms targetUnits_card_lower
#print axioms switchedUnits_card_zero
#print axioms coprime_left_collisions
#print axioms collision_factor_weight_le

end ChenModThreeDirectedLocal
