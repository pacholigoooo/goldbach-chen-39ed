import ChenLeastRightEndpoint
import ChenGrowingShift

/-!
Only actual smaller right endpoints are needed in the exclusion modulus.
One prime factor of each difference suffices. The positive-count argument
uses the uniform growing-row theorem from `ChenGrowingShift`.
-/

namespace ChenLeastSparse

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open ChenLeastRightEndpoint
open scoped Classical Topology

noncomputable def smallerEndpoints (q : ℕ) : Finset ℕ :=
  (range q).filter fun s => IsChen s ∧ IsChen (s + 6)

noncomputable def sparseModulus (q : ℕ) : ℕ :=
  6 * q * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac

private theorem difference_ge_two {s q : ℕ} (hq : q % 6 = 5)
    (hs : s ∈ smallerEndpoints q) : 2 ≤ q - 1 - s := by
  obtain ⟨hsRange, hsChen, hsSix⟩ := mem_filter.mp hs
  have hslt := mem_range.mp hsRange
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
  omega

theorem sparseModulus_pos {q : ℕ} (hq : 0 < q) : 0 < sparseModulus q :=
  Nat.mul_pos (Nat.mul_pos (by decide) hq) (prod_pos fun s _ => Nat.minFac_pos _)

theorem six_dvd_sparseModulus (q : ℕ) : 6 ∣ sparseModulus q := by
  refine ⟨q * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac, ?_⟩
  exact Nat.mul_assoc _ _ _

theorem le_sparseModulus {q : ℕ} (hq : 0 < q) : q ≤ sparseModulus q := by
  apply Nat.le_of_dvd (sparseModulus_pos hq)
  refine ⟨6 * ∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac, ?_⟩
  unfold sparseModulus
  rw [Nat.mul_comm 6 q, Nat.mul_assoc]

/-- The modulus grows with the number of genuine earlier endpoints. -/
theorem sparseModulus_le (q : ℕ) (hq : q % 6 = 5) :
    sparseModulus q ≤ 6 * q ^ (1 + (smallerEndpoints q).card) := by
  have hProd : (∏ s ∈ smallerEndpoints q, (q - 1 - s).minFac) ≤
      ∏ _s ∈ smallerEndpoints q, q := by
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro s hs
    have hk := difference_ge_two hq hs
    exact (Nat.minFac_le (by omega)).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  unfold sparseModulus
  calc
    _ ≤ (6 * q) * (∏ _s ∈ smallerEndpoints q, q) := Nat.mul_le_mul_left _ hProd
    _ = _ := by rw [prod_const, pow_add, pow_one, Nat.mul_assoc]

/-- The sparse modulus excludes every genuine smaller endpoint in the indicated row. -/
theorem no_smaller_right_sparse {n q : ℕ} (hN : q ≤ n) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD sparseModulus q]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hsMem : s ∈ smallerEndpoints q := mem_filter.mpr ⟨mem_range.mpr hs, hsChen, hsSix⟩
  let k := q - 1 - s
  have hk : 2 ≤ k := difference_ge_two hq hsMem
  have hkp : k < p := by dsimp [k]; omega
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  let ell := k.minFac
  have hEll : ell.Prime := Nat.minFac_prime (by omega)
  have hEllk : ell ≤ k := Nat.minFac_le (by omega)
  have hEllProd : ell ∣ ∏ t ∈ smallerEndpoints q, (q - 1 - t).minFac :=
    dvd_prod_of_mem (fun t => (q - 1 - t).minFac) hsMem
  have hProdDvd : (∏ t ∈ smallerEndpoints q, (q - 1 - t).minFac) ∣ sparseModulus q :=
    ⟨6 * q, Nat.mul_comm _ _⟩
  have hCong : p + s ≡ k + s [MOD ell] := by
    rw [hsum, hkSum]
    exact hrow.of_dvd (hEllProd.trans hProdDvd)
  have hKZero : k ≡ 0 [MOD ell] := Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd k)
  have hPZero := (Nat.ModEq.add_right_cancel' s hCong).trans hKZero
  exact Nat.not_prime_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp hPZero)
    hEll.two_le (hEllk.trans_lt hkp) hp.1

/-- The count is uniform across genuine right pairs whose sparse moduli fit
the available range. -/
theorem least_right_sparse :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (sparseModulus q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := ChenGrowingShift.growing_right_hits
  refine ⟨θ, C, hθ, hθ', hC, max T 1, ?_⟩
  intro X hX q hRange hqMod hq hqSix
  let D := sparseModulus q
  let a := D - 1
  have hD : 0 < D := sparseModulus_pos hq.1.pos
  have hqD : q ≤ D := le_sparseModulus hq.1.pos
  have h6D : 6 ∣ D := six_dvd_sparseModulus q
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
    have hCong : n ≡ q - 1 [MOD sparseModulus q] := (show n % D = (a + q) % D from hnD).trans haRow
    exact mem_filter.mpr ⟨hwin, hmod, hrep, no_smaller_right_sparse (by omega) hqMod hCong⟩
  exact (hcount X ((le_max_left T 1).trans hX) D a q hD h6D hRange ha haMod
    haCop hqD hqMod hq hqSix).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- The same estimate with the ordinary logarithm in the denominator. -/
theorem least_right_sparse_log_sq :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ q : ℕ, (sparseModulus q : ℝ) ≤ (X : ℝ) ^ θ →
        q % 6 = 5 → IsChen q → IsChen (q + 6) →
        C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * Real.log (X : ℝ) ^ 2) ≤
          ((leastHits X q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθ', hC, T, hcount⟩ := least_right_sparse
  refine ⟨θ, C / 4, hθ, hθ', by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (1 + Real.log 4)] with X hX hOne hLarge
  intro q hRange hqMod hq hqSix
  change 1 + Real.log 4 ≤ Real.log (X : ℝ) at hLarge
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hOne
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hXR
  have hLX : 0 < Real.log (X : ℝ) := by
    linarith only [hLarge, Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hLog₄ := Real.log_le_log (show 0 < 3 * (X : ℝ) + 1 by positivity)
    (show 3 * (X : ℝ) + 1 ≤ 4 * (X : ℝ) by linarith only [hXR])
  rw [Real.log_mul (by norm_num) hx.ne'] at hLog₄
  have hScale : scaleLog X ≤ 2 * Real.log (X : ℝ) := by
    unfold scaleLog
    push_cast
    linarith only [hLarge, hLog₄]
  have hSq := pow_le_pow_left₀ (scale_log_pos X).le hScale 2
  have hd : 0 < (sparseModulus q : ℝ) := Nat.cast_pos.mpr (sparseModulus_pos hq.1.pos)
  calc
    _ = C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * (2 * Real.log (X : ℝ)) ^ 2) := by
      field_simp [hd.ne', hLX.ne']
      ring
    _ ≤ C * (X : ℝ) / ((sparseModulus q : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
    _ ≤ _ := hcount X hX q hRange hqMod hq hqSix

end ChenLeastSparse
