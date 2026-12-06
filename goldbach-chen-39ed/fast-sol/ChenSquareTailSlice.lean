import ChenQuadBrunOverlap

/-!
# Four-form upper sieve in a square-divisor progression

The negative slopes in the complementary forms are encoded by the official
`forbidden n` roots. The public progression sieve removes the prime dividing
the square modulus and preserves the four-logarithm estimate.
-/

namespace ChenSquareTailSlice

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenQuadBrunOverlap
open scoped Classical

open private ChenSquareSample.RoughModel.admissible
  ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-- A single square-divisor slice with both summands and both Chen shifts rough. -/
noncomputable def cleanSquareSlice (n w r s : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q =>
    r ^ 2 ∣ q + s ∧ Clean w q ∧ Clean w (q + 2) ∧ Clean w (n - q) ∧ Clean w (n - q + 2)

private def squareResidue (r s : ℕ) : ℕ := r ^ 2 - s % (r ^ 2)

private theorem modEq_squareResidue {q r s : ℕ} (hr : 0 < r) (hd : r ^ 2 ∣ q + s) :
    q ≡ squareResidue r s [MOD r ^ 2] := by
  let d := r ^ 2
  let a := squareResidue r s
  have hD : 0 < d := pow_pos hr 2
  have hSum : (a + s) % d = 0 := calc
    _ = (a + s % d) % d := (Nat.mod_modEq s d).symm.add_left a
    _ = 0 := by dsimp only [a, squareResidue, d]; rw [Nat.sub_add_cancel (Nat.mod_lt s hD).le, Nat.mod_self]
  have hEq : q + s ≡ a + s [MOD d] := (Nat.mod_eq_zero_of_dvd hd).trans hSum.symm
  exact Nat.ModEq.add_right_cancel' s hEq

private theorem clean_square_slice_subset (n w r s : ℕ) (hr : 0 < r) :
    cleanSquareSlice n w r s ⊆
      (sifted (forbidden n) w 0 n).filter (fun q => q ≡ squareResidue r s [MOD r ^ 2]) := by
  intro q hq
  obtain ⟨hqI, hDiv, hQ, hQ₂, hP, hP₂⟩ := mem_filter.mp hq
  have hqn := Nat.lt_succ_iff.mp (mem_range.mp hqI)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hqn⟩, ?_⟩,
    modEq_squareResidue hr hDiv⟩
  intro ℓ hℓ hBad
  rw [ChenSquareSample.RoughModel.primes_eq] at hℓ
  simp only [forbidden, mem_insert, mem_singleton] at hBad
  rcases hBad with he | he | he | he
  · exact hQ ℓ hℓ ((ZMod.natCast_eq_zero_iff q ℓ).mp he)
  · apply hQ₂ ℓ hℓ ((ZMod.natCast_eq_zero_iff (q + 2) ℓ).mp ?_)
    push_cast
    linear_combination he
  · apply hP ℓ hℓ ((ZMod.natCast_eq_zero_iff (n - q) ℓ).mp ?_)
    rw [Nat.cast_sub hqn]
    linear_combination -he
  · apply hP₂ ℓ hℓ ((ZMod.natCast_eq_zero_iff (n - q + 2) ℓ).mp ?_)
    rw [Nat.cast_add, Nat.cast_sub hqn]
    linear_combination -he

private theorem translated_quad_roots (n ℓ : ℕ) :
    (quadRoots (n + 2) ℓ).image (fun x => x + ((n + 2 : ℕ) : ZMod ℓ)) = forbidden n ℓ := by
  rw [quadRoots, image_insert, image_insert, image_insert, image_singleton]
  have hZero : (0 : ZMod ℓ) + ((n + 2 : ℕ) : ZMod ℓ) = (n : ZMod ℓ) + 2 := by
    push_cast
    ring
  have hTwo : (-2 : ZMod ℓ) + ((n + 2 : ℕ) : ZMod ℓ) = (n : ZMod ℓ) := by
    push_cast
    ring
  have hLast : -((n + 2 + 2 : ℕ) : ZMod ℓ) + ((n + 2 : ℕ) : ZMod ℓ) = (-2 : ZMod ℓ) := by
    push_cast
    ring
  rw [hZero, hTwo, neg_add_cancel, hLast]
  ext x
  simp only [forbidden, mem_insert, mem_singleton]
  tauto

private theorem forbidden_card_eq_quad (n ℓ : ℕ) :
    (forbidden n ℓ).card = (quadRoots (n + 2) ℓ).card := by
  rw [← translated_quad_roots]
  exact card_image_of_injective _ (fun _ _ he => add_right_cancel he)

/-- Reflection of a summand gives the same four-root product as a translated pair. -/
theorem forbidden_density_le {n : ℕ} (hn : n % 6 = 4) {w : ℕ} (hw : 2 ≤ w) :
    density (forbidden n) w ≤ 2 * quadPenalty (n + 2) / Real.log ((w : ℝ) + 1) ^ 4 := by
  have hDensity : density (forbidden n) w = density (quadRoots (n + 2)) w := by
    unfold density
    apply prod_congr rfl
    intro ℓ _
    rw [localMass, localMass, forbidden_card_eq_quad]
  rw [hDensity]
  exact quad_density_le (by omega) (by omega : 6 ∣ n + 2) w hw

/-- Uniform in the target, the prime square modulus, and the shift. The public
Brun progression estimate gives a factor of 27 for the omitted modulus prime. -/
theorem clean_square_slice_card_le {n w r s : ℕ} (hn : n % 6 = 4) (hr : r.Prime) (hw : 2 ≤ w) :
    ((cleanSquareSlice n w r s).card : ℝ) ≤
      216 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) * quadPenalty (n + 2) / Real.log ((w : ℝ) + 1) ^ 4 +
        (w : ℝ) ^ 2080 := by
  have hDivisors : (r ^ 2).divisors.card = 3 := by rw [Nat.divisors_prime_pow hr, card_map, card_range]
  have hBrun :
      (((sifted (forbidden n) w 0 n).filter (fun q => q ≡ squareResidue r s [MOD r ^ 2])).card : ℝ) ≤
        4 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) * (density (forbidden n) w * 27) + (w : ℝ) ^ 2080 := by
    simpa only [hDivisors, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul,
      show 8 * (128 + 2) * 2 = 2080 by decide, show (3 : ℝ) ^ 3 = 27 by norm_num] using
      sifted_progression (forbidden n) w n (squareResidue r s) (pow_pos hr.pos 2)
        (ChenSquareSample.RoughModel.admissible hn)
  have hCard := (Nat.cast_le.mpr (card_le_card (clean_square_slice_subset n w r s hr.pos)) :
    ((cleanSquareSlice n w r s).card : ℝ) ≤
      (((sifted (forbidden n) w 0 n).filter (fun q => q ≡ squareResidue r s [MOD r ^ 2])).card : ℝ))
  calc
    _ ≤ 4 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) * (density (forbidden n) w * 27) + (w : ℝ) ^ 2080 :=
      hCard.trans hBrun
    _ ≤ 4 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) *
        ((2 * quadPenalty (n + 2) / Real.log ((w : ℝ) + 1) ^ 4) * 27) + (w : ℝ) ^ 2080 := by
      have hMain := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (forbidden_density_le hn hw) (show (0 : ℝ) ≤ 27 by norm_num))
        (show 0 ≤ 4 * ((n : ℝ) / (r : ℝ) ^ 2 + 1) by positivity)
      exact add_le_add hMain (le_refl ((w : ℝ) ^ 2080))
    _ = _ := by
      apply congrArg (fun t : ℝ => t + (w : ℝ) ^ 2080)
      ring

#print axioms forbidden_density_le
#print axioms clean_square_slice_card_le

end ChenSquareTailSlice
