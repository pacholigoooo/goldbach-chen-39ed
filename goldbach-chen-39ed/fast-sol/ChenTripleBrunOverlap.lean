import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# The three-form Brun bound for intersections of translated Chen supports

For a fixed positive multiple `Δ` of six, the forms `p`, `p+2`, and `p+Δ`
have three distinct forbidden residues away from primes dividing `2*Δ*(Δ-2)`.
The dyadic bound uses the checked interval Brun upper sieve and the elementary
harmonic lower bound for the inverse Mertens product.
-/

namespace ChenTripleBrunOverlap

open Finset Filter
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open scoped Classical Topology

/-- Points of the original dyadic block for which the three forms pass the same cutoff. -/
noncomputable def cleanTriple (X w Δ : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun p => Clean w p ∧ Clean w (p + 2) ∧ Clean w (p + Δ)

/-- The three forms with no prime divisor at most `X^α`. -/
noncomputable def roughTriple (X : ℕ) (α : ℝ) (Δ : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun p =>
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℝ) ≤ (X : ℝ) ^ α →
      ¬ℓ ∣ p ∧ ¬ℓ ∣ (p + 2) ∧ ¬ℓ ∣ (p + Δ)

/-- The forbidden residue classes for the three forms. -/
def tripleRoots (Δ ℓ : ℕ) : Finset (ZMod ℓ) := {0, -2, -(Δ : ZMod ℓ)}

/-- The only possible collisions divide one of the three differences. -/
theorem triple_roots_card_three {Δ ℓ : ℕ} (hΔ : 2 ≤ Δ)
    (hGood : ¬ ℓ ∣ 2 * Δ * (Δ - 2)) : (tripleRoots Δ ℓ).card = 3 := by
  have h₂ : ¬ℓ ∣ 2 := fun h => hGood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h Δ) (Δ - 2))
  have hD : ¬ℓ ∣ Δ := fun h => hGood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) (Δ - 2))
  have hD₂ : ¬ℓ ∣ Δ - 2 := fun h => hGood (dvd_mul_of_dvd_right h (2 * Δ))
  have h02 : (0 : ZMod ℓ) ≠ -2 := by
    intro h
    apply h₂ ((ZMod.natCast_eq_zero_iff 2 ℓ).mp ?_)
    linear_combination h
  have h0D : (0 : ZMod ℓ) ≠ -(Δ : ZMod ℓ) := by
    intro h
    apply hD ((ZMod.natCast_eq_zero_iff Δ ℓ).mp ?_)
    linear_combination h
  have h2D : (-2 : ZMod ℓ) ≠ -(Δ : ZMod ℓ) := by
    intro h
    apply hD₂ ((ZMod.natCast_eq_zero_iff (Δ - 2) ℓ).mp ?_)
    rw [Nat.cast_sub hΔ]
    linear_combination h
  have hOuter : (0 : ZMod ℓ) ∉ ({-2, -(Δ : ZMod ℓ)} : Finset (ZMod ℓ)) := by
    simpa only [mem_insert, mem_singleton, not_or] using And.intro h02 h0D
  have hInner : (-2 : ZMod ℓ) ∉ ({-(Δ : ZMod ℓ)} : Finset (ZMod ℓ)) := by
    simpa only [mem_singleton] using h2D
  rw [tripleRoots, card_insert_of_notMem hOuter, card_insert_of_notMem hInner, card_singleton]

private theorem roots_locally_admissible {Δ : ℕ} (h6 : 6 ∣ Δ) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (tripleRoots Δ ℓ).card ≤ 4 ∧ localMass (tripleRoots Δ) ℓ ≤ 4 / 5 := by
  have hcard : (tripleRoots Δ ℓ).card ≤ 3 := card_le_three
  refine ⟨hcard.trans (by decide), ?_⟩
  by_cases h5 : 5 ≤ ℓ
  · unfold localMass
    apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ.pos)).mpr
    have hR : (5 : ℝ) ≤ ℓ := Nat.cast_le.mpr h5
    have hC : ((tripleRoots Δ ℓ).card : ℝ) ≤ 3 := by exact_mod_cast hcard
    linarith
  have h4 : ℓ ≠ 4 := fun h => (by decide : ¬ (4 : ℕ).Prime) (h ▸ hℓ)
  have hSmall : ℓ = 2 ∨ ℓ = 3 := by have := hℓ.two_le; omega
  have hd : ℓ ∣ Δ := dvd_trans (hSmall.elim (fun h => h.symm ▸ (by decide : 2 ∣ 6))
    (fun h => h.symm ▸ (by decide : 3 ∣ 6))) h6
  have hz : (Δ : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff Δ ℓ).mpr hd
  rw [localMass, tripleRoots, hz, neg_zero]
  have hSet : ({0, -2, 0} : Finset (ZMod ℓ)) = {0, -2} := by
    ext t
    simp only [mem_insert, mem_singleton]
    tauto
  rw [hSet]
  rcases hSmall with rfl | rfl
  · norm_num [show ({0, -2} : Finset (ZMod 2)).card = 1 by decide]
  · norm_num [show ({0, -2} : Finset (ZMod 3)).card = 2 by decide]

private theorem normalized_factor_le {Δ : ℕ} (hΔ : 2 ≤ Δ) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (1 - localMass (tripleRoots Δ) ℓ) * (1 + 1 / ((ℓ : ℝ) - 1)) ^ 3 ≤
      if ℓ ∣ 2 * Δ * (Δ - 2) then 8 else 1 := by
  have hTwo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hPos : (0 : ℝ) < ℓ := by linarith
  have hShift : 0 < (ℓ : ℝ) - 1 := by linarith
  have hNorm : 0 ≤ 1 + 1 / ((ℓ : ℝ) - 1) := by positivity
  by_cases hBad : ℓ ∣ 2 * Δ * (Δ - 2)
  · rw [ite_eq_left hBad]
    have hRecip : 1 / ((ℓ : ℝ) - 1) ≤ 1 := (div_le_one hShift).mpr (by linarith)
    have hNorm₂ : 1 + 1 / ((ℓ : ℝ) - 1) ≤ 2 := by linarith
    have hLocal : 0 ≤ localMass (tripleRoots Δ) ℓ := by unfold localMass; positivity
    calc
      _ ≤ 1 * (1 + 1 / ((ℓ : ℝ) - 1)) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hNorm 3)
      _ ≤ 8 := by simpa only [one_mul, show (2 : ℝ) ^ 3 = 8 by norm_num] using
        pow_le_pow_left₀ hNorm hNorm₂ 3
  rw [ite_eq_right hBad, localMass, triple_roots_card_three hΔ hBad]
  push_cast
  have hEq : (1 - 3 / (ℓ : ℝ)) * (1 + 1 / ((ℓ : ℝ) - 1)) ^ 3 =
      1 - (3 * (ℓ : ℝ) - 1) / ((ℓ : ℝ) - 1) ^ 3 := by
    field_simp [hPos.ne', hShift.ne']
    ring
  rw [hEq]
  exact sub_le_self _ (div_nonneg (by linarith) (by positivity))

/-- The density retains all three logarithms. The finite exceptional-prime factor
only depends on the fixed shift. -/
theorem triple_density_le {Δ : ℕ} (hΔ : 0 < Δ) (h6 : 6 ∣ Δ) (w : ℕ) (hw : 2 ≤ w) :
    density (tripleRoots Δ) w ≤
      (8 : ℝ) ^ (2 * Δ * (Δ - 2)).primeFactors.card / (Real.log ((w : ℝ) + 1)) ^ 3 := by
  let E := 2 * Δ * (Δ - 2)
  have hSix : 6 ≤ Δ := Nat.le_of_dvd hΔ h6
  have hD₂ : 2 ≤ Δ := by omega
  have hE : E ≠ 0 := by
    dsimp [E]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hΔ.ne') (by omega)
  have hExceptional : (w.primesLE.filter fun ℓ => ℓ ∣ E) ⊆ E.primeFactors := by
    intro ℓ hℓ
    obtain ⟨hprime, hd⟩ := mem_filter.mp hℓ
    exact (Nat.prime_of_mem_primesLE hprime).mem_primeFactors hd hE
  have hProd := prod_le_prod₀ (s := w.primesLE)
    (f := fun ℓ => (1 - localMass (tripleRoots Δ) ℓ) * (1 + 1 / ((ℓ : ℝ) - 1)) ^ 3)
    (g := fun ℓ => if ℓ ∣ E then 8 else 1)
    (fun ℓ hℓ => by
      have hP := Nat.prime_of_mem_primesLE hℓ
      have hTwo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hP.two_le
      exact mul_nonneg (by linarith only [(roots_locally_admissible h6 ℓ hP).2])
        (pow_nonneg (add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))) 3))
    (fun ℓ hℓ => normalized_factor_le hD₂ ℓ (Nat.prime_of_mem_primesLE hℓ))
  rw [prod_mul_distrib, Finset.prod_pow, Finset.prod_ite, prod_const, prod_const_one, mul_one] at hProd
  change density (tripleRoots Δ) w * primeProduct w.primesLE ^ 3 ≤
    (8 : ℝ) ^ (w.primesLE.filter fun ℓ => ℓ ∣ E).card at hProd
  have hLog : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hNonneg : 0 ≤ density (tripleRoots Δ) w := prod_nonneg fun ℓ hℓ => by
    linarith only [(roots_locally_admissible h6 ℓ (Nat.prime_of_mem_primesLE hℓ)).2]
  apply (le_div_iff₀ (pow_pos hLog 3)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 3) hNonneg).trans
    (hProd.trans (pow_le_pow_right₀ (by norm_num) (card_le_card hExceptional)))

private theorem primes_eq (w : ℕ) : FareyBrun.primes w = w.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

/-- The finite interval estimate before choosing a power-sized cutoff. -/
theorem cleanTriple_card_le {Δ : ℕ} (h6 : 6 ∣ Δ) (X w : ℕ) (hw : 2 ≤ w) :
    ((cleanTriple X w Δ).card : ℝ) ≤
      4 * ((X : ℝ) + 1) * density (tripleRoots Δ) w + (w : ℝ) ^ 2080 := by
  have hSub : cleanTriple X w Δ ⊆ sifted (tripleRoots Δ) w X (2 * X) := by
    intro p hp
    obtain ⟨hpI, h0, h2, hD⟩ := mem_filter.mp hp
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hpI
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo.le, hHi⟩, ?_⟩
    intro ℓ hℓ hBad
    rw [primes_eq] at hℓ
    simp only [tripleRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with h | h | h
    · exact h0 ℓ hℓ ((ZMod.natCast_eq_zero_iff p ℓ).mp h)
    · apply h2 ℓ hℓ ((ZMod.natCast_eq_zero_iff (p + 2) ℓ).mp ?_)
      push_cast
      linear_combination h
    · apply hD ℓ hℓ ((ZMod.natCast_eq_zero_iff (p + Δ) ℓ).mp ?_)
      push_cast
      linear_combination h
  refine (Nat.cast_le.mpr (card_le_card hSub)).trans ?_
  simpa only [show 2 * X - X + 1 = X + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    primes_eq, density, ← pow_mul, show 8 * (128 + 2) * 2 = 2080 by decide] using
    (interval_upper (tripleRoots Δ) hw (lo := X) (hi := 2 * X) (by omega)
      (roots_locally_admissible h6))

private theorem eventually_card_cleanTriple_le_log_cube_of_scale {Δ : ℕ} (hΔ : 0 < Δ)
    (h6 : 6 ∣ Δ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * X) 131072 →
      ρ * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) →
      ((cleanTriple X w Δ).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  let B : ℝ := (8 : ℝ) ^ (2 * Δ * (Δ - 2)).primeFactors.card
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨8 * B / ρ ^ 3 + 1, by positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogGrow := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLogGrow.eventually_ge_atTop 1,
    hCast.eventually hSmall] with X hX hLog₁ hPower w hw hCut hRough
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXPos : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  change 1 ≤ Real.log (X : ℝ) at hLog₁
  have hLog : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog₁
  change ‖Real.log (X : ℝ) ^ (3 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hPower
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hLog.le 3),
    Real.norm_of_nonneg (Real.rpow_nonneg hXPos.le _)] at hPower
  have hW : (w : ℝ) ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr : (w : ℝ) ^ 2080 ≤ (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
    have hBase : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have hBasePos := zero_lt_one.trans_le hBase
    have hRoot : (w : ℝ) ^ 2080 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
          refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hW _).trans ?_
          rw [← Real.rpow_mul_natCast hBasePos.le]
          exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
        _ ≤ _ := by
          push_cast
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hXPos.le]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
    apply (le_div_iff₀ (pow_pos hLog 3)).mpr
    calc
      _ ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hRoot hPower (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = X := by rw [← Real.rpow_add hXPos]; norm_num
  have hDensity : density (tripleRoots Δ) w ≤ B / (ρ * Real.log (X : ℝ)) ^ 3 := by
    refine (triple_density_le hΔ h6 w hw).trans ?_
    exact div_le_div_of_nonneg_left hB.le (pow_pos (mul_pos hρ hLog) 3)
      (pow_le_pow_left₀ (mul_pos hρ hLog).le hRough 3)
  have hNonneg : 0 ≤ density (tripleRoots Δ) w := prod_nonneg fun ℓ hℓ => by
    linarith only [(roots_locally_admissible h6 ℓ (Nat.prime_of_mem_primesLE hℓ)).2]
  have hSize : 4 * ((X : ℝ) + 1) ≤ 8 * (X : ℝ) := by linarith
  calc
    _ ≤ 4 * ((X : ℝ) + 1) * density (tripleRoots Δ) w + (w : ℝ) ^ 2080 :=
      cleanTriple_card_le h6 X w hw
    _ ≤ 8 * (X : ℝ) * (B / (ρ * Real.log (X : ℝ)) ^ 3) + (X : ℝ) / Real.log (X : ℝ) ^ 3 :=
      add_le_add (mul_le_mul hSize hDensity hNonneg (by positivity)) hErr
    _ = _ := by field_simp [hρ.ne', hLog.ne']

/-- Uniform in the choice of cutoff, with the scale conditions of the genuine Chen block. -/
theorem eventually_card_cleanTriple_le_log_cube_of_cut {Δ : ℕ} (hΔ : 0 < Δ)
    (h6 : 6 ∣ Δ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * X) 131072 →
      ρ * Real.log (((3 * X : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      ((cleanTriple X w Δ).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  obtain ⟨C, hC, hBound⟩ := eventually_card_cleanTriple_le_log_cube_of_scale hΔ h6 hρ
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hBound] with X hX hXBound w hw hCut hRough
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLong : Real.log (X : ℝ) ≤ Real.log (((3 * X : ℕ) : ℝ) + 3) := by
    apply Real.log_le_log hXPos
    push_cast
    linarith
  have hShort : Real.log (w : ℝ) ≤ Real.log ((w : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
  exact hXBound w hw hCut ((mul_le_mul_of_nonneg_left hLong hρ.le).trans (hRough.trans hShort))

/-- The overlap estimate at every fixed positive power `α` of the original scale. -/
theorem eventually_card_roughTriple_le_log_cube {Δ : ℕ} (hΔ : 0 < Δ) (h6 : 6 ∣ Δ)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((roughTriple X α Δ).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ 3 := by
  let β := min α (1 / 131072)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβ₁ : β ≤ α := min_le_left ..
  have hβ₂ : β ≤ 1 / 131072 := min_le_right ..
  obtain ⟨C, hC, hBound⟩ := eventually_card_cleanTriple_le_log_cube_of_scale hΔ h6 hβ
  refine ⟨C, hC, ?_⟩
  have hPower := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 2, hBound]
    with X hX hXPower hXBound
  let w := ⌊(X : ℝ) ^ β⌋₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXPos : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hX₂ : (X : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ 2 * X)
  have hw : 2 ≤ w := Nat.le_floor (by simpa using hXPower)
  have hCut : w ≤ FareyBrun.cut (2 * X) 131072 := by
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow_of_exponent_le hX₁ hβ₂).trans ?_
    apply Real.rpow_le_rpow hXPos.le hX₂
    norm_num
  have hLog : β * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hXPos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hXPos _) (Nat.lt_floor_add_one _).le
  have hSub : roughTriple X α Δ ⊆ cleanTriple X w Δ := by
    intro p hp
    obtain ⟨hpI, hpR⟩ := mem_filter.mp hp
    have hPrimes (ℓ : ℕ) (hℓ : ℓ ∈ w.primesLE) : ¬ℓ ∣ p ∧ ¬ℓ ∣ p + 2 ∧ ¬ℓ ∣ p + Δ := by
      obtain ⟨hℓw, hℓP⟩ := Nat.mem_primesLE.mp hℓ
      apply hpR ℓ hℓP
      exact (Nat.cast_le.mpr hℓw).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hX₁ hβ₁))
    exact mem_filter.mpr ⟨hpI, fun ℓ hℓ => (hPrimes ℓ hℓ).1,
      fun ℓ hℓ => (hPrimes ℓ hℓ).2.1, fun ℓ hℓ => (hPrimes ℓ hℓ).2.2⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hXBound w hw hCut hLog)

#print axioms eventually_card_cleanTriple_le_log_cube_of_cut
#print axioms eventually_card_roughTriple_le_log_cube

end ChenTripleBrunOverlap
