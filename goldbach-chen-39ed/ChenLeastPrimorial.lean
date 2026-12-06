import Mathlib.NumberTheory.Primorial
import ChenLeastRightEndpoint
import ChenGrowingShift

/-!
The primorial version of the least-right-endpoint argument reuses
`ChenLeastRightEndpoint.leastHits`. The congruence excludes all smaller
right summands and leaves an admissible row for the prescribed endpoint.
-/

namespace ChenLeastPrimorial

open Finset ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open ChenLeastRightEndpoint
open scoped Classical

/-- A primorial residue excludes every smaller right endpoint. -/
theorem no_smaller_right_primorial {n q : ℕ} (hN : q ≤ n) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD primorial q]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hNear₁ : s + 1 ≠ q := by
    intro he
    have hDvd : 2 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h <;> omega
  have hNear₂ : s + 2 ≠ q := by
    intro he
    have hDvd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hsChen.1).mp hDvd with h | h
    · omega
    · have hNine : s + 6 = 9 := by omega
      exact (by decide : ¬ Nat.Prime 9) (hNine ▸ hsSix.1)
  let k := q - 1 - s
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkq : k ≤ q := by dsimp [k]; omega
  have hkp : k < p := by dsimp [k]; omega
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  let ell := k.minFac
  have hEll : ell.Prime := Nat.minFac_prime (by omega)
  have hEllk : ell ≤ k := Nat.minFac_le (by omega)
  have hEllDvd : ell ∣ primorial q := hEll.dvd_primorial_iff.mpr (hEllk.trans hkq)
  have hCong : p + s ≡ k + s [MOD ell] := by
    rw [hsum, hkSum]
    exact hrow.of_dvd hEllDvd
  have hKZero : k ≡ 0 [MOD ell] := Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd k)
  have hPZero := (Nat.ModEq.add_right_cancel' s hCong).trans hKZero
  exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hPZero)
    hEll.two_le (hEllk.trans_lt hkp) hp.1

/-- The growing-row bound gives a least-right-endpoint bound throughout the
entire range where the primorial fits inside the available moduli. -/
theorem least_right_primorial :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (primorial q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((primorial q : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := ChenGrowingShift.growing_right_hits
  refine ⟨θ, C, hθ, hθ', hC, max T 1, ?_⟩
  intro X hX q hRange hqMod hq hqSix
  let D := primorial q
  let a := D - 1
  have hD : 0 < D := primorial_pos q
  have hqD : q ≤ D := Nat.le_of_dvd hD hq.1.dvd_primorial
  have h6D : 6 ∣ D := by
    have h2 := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ q by omega)
    have h3 := Nat.prime_three.dvd_primorial_iff.mpr (show 3 ≤ q by omega)
    exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have ha : a < D := by dsimp [a]; omega
  have haMod : a % 6 = 5 := by
    dsimp [a]
    have := Nat.mod_eq_zero_of_dvd h6D
    omega
  have haCop : (a * (a + 2)).Coprime D := by
    have hfirst : a.Coprime (a + 1) := by simp
    have hNext : a + 1 = D := by dsimp [a]; omega
    have hsecond : (D + 1).Coprime D := by simp
    rw [hNext] at hfirst
    rw [Nat.coprime_mul_iff_left, show a + 2 = D + 1 by omega]
    exact ⟨hfirst, hsecond⟩
  have haRow : (a + q) % D = (q - 1) % D := by
    rw [show a + q = q - 1 + D by dsimp [a]; omega]
    simp
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_right T 1).trans hX
  have hDle : (D : ℝ) ≤ X := hRange.trans
    ((Real.rpow_le_rpow_of_exponent_le hXR (hθ'.trans (by norm_num))).trans_eq (Real.rpow_one _))
  have hqX : q ≤ X := hqD.trans (Nat.cast_le.mp hDle)
  have hsub : fixedRightHits X D ((a + q) % D) q ⊆ leastHits X q := by
    intro n hn
    obtain ⟨hwin, hnD, hmod, hrep⟩ := mem_filter.mp hn
    have hLower := (mem_Icc.mp hwin).1
    have hCong : n ≡ q - 1 [MOD primorial q] := (show n % D = (a + q) % D from hnD).trans haRow
    exact mem_filter.mpr ⟨hwin, hmod, hrep, no_smaller_right_primorial (by omega) hqMod hCong⟩
  exact (hcount X ((le_max_left T 1).trans hX) D a q hD h6D hRange ha haMod
    haCop hqD hqMod hq hqSix).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- A single logarithmic range and a single count constant work for all the
genuine right pairs in the range. -/
theorem least_right_logarithmic_range :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ q : ℕ,
      (q : ℝ) ≤ c * Real.log (X : ℝ) → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      C * (X : ℝ) / ((16 : ℝ) ^ q * scaleLog X ^ 2) ≤ ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, _, hC, T, hcount⟩ := least_right_primorial
  let c := θ / Real.log 4
  have hLog₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨c, C, div_pos hθ hLog₄, hC, max T 1, ?_⟩
  intro X hX q hqRange hqMod hq hqSix
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hD4 : (primorial q : ℝ) ≤ (4 : ℝ) ^ q := by
    exact_mod_cast primorial_le_four_pow q
  have hEq : (4 : ℝ) ^ (c * Real.log (X : ℝ)) = (X : ℝ) ^ θ := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hx]
    congr 1
    dsimp [c]
    field_simp [hLog₄.ne']
  have hRange : (primorial q : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ (4 : ℝ) ^ q := hD4
      _ = (4 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (4 : ℝ) ^ (c * Real.log (X : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hqRange
      _ = _ := hEq
  have hSq : (primorial q : ℝ) ^ 2 ≤ (16 : ℝ) ^ q := by
    calc
      _ ≤ ((4 : ℝ) ^ q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD4 2
      _ = _ := by rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
  have hD : 0 < (primorial q : ℝ) := Nat.cast_pos.mpr (primorial_pos q)
  calc
    _ ≤ C * (X : ℝ) / ((primorial q : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos hD) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_right hSq (sq_nonneg _))
    _ ≤ _ := hcount X ((le_max_left T 1).trans hX) q hRange hqMod hq hqSix

end ChenLeastPrimorial
