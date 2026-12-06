import Mathlib

/-!
# Exact signed rows for the 39ed right endpoint

The finite identities keep the prime and Chen tests in the row weight.
Distribution of the centered prime correlation is a separate analytic input.
-/

namespace Chen39SignedTypeIIRows

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

/-- Use the first factor of q+6 and the first factor of q+2.
The prime branch of q+2 is represented by r=1. -/
def rightRowLabel (q : ℕ) : ℕ × ℕ :=
  ((q + 6).minFac, if (q + 2).Prime then 1 else (q + 2).minFac)

def rightRow (S : Finset ℕ) (label : ℕ × ℕ) : Finset ℕ :=
  S.filter fun q => rightRowLabel q = label

theorem sum_right_rows (S : Finset ℕ) (w : ℕ → ℝ) :
    (∑ label ∈ S.image rightRowLabel, ∑ q ∈ rightRow S label, w q) =
      ∑ q ∈ S, w q := by
  simpa only [rightRow] using
    (Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image rightRowLabel)
      (g := rightRowLabel) (fun q hq => mem_image_of_mem rightRowLabel hq) w)

theorem min_factor_pow_length_le {t : ℕ} (ht : 0 < t) :
    t.minFac ^ t.primeFactorsList.length ≤ t := by
  have hBound (p : ℕ) (hp : p ∈ t.primeFactorsList) : t.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  have h := List.pow_length_le_prod t.primeFactorsList t.minFac hBound
  rwa [Nat.prod_primeFactorsList ht.ne'] at h

theorem row_label_power_bounds {X q k : ℕ} (hX : q + 6 ≤ X)
    (hOmega : k ≤ (q + 6).primeFactorsList.length)
    (hChen : (q + 2).Prime ∨ 2 ≤ (q + 2).primeFactorsList.length) :
    (rightRowLabel q).1 ^ k ≤ X ∧ (rightRowLabel q).2 ^ 2 ≤ X := by
  constructor
  · exact (Nat.pow_le_pow_right (Nat.minFac_pos _) hOmega).trans
      ((min_factor_pow_length_le (by omega : 0 < q + 6)).trans hX)
  · by_cases hp : (q + 2).Prime
    · simp only [rightRowLabel, ite_eq_left hp, one_pow]
      omega
    · simp only [rightRowLabel, ite_eq_right hp]
      exact (Nat.pow_le_pow_right (Nat.minFac_pos _) (hChen.resolve_left hp)).trans
        ((min_factor_pow_length_le (by omega : 0 < q + 2)).trans (by omega))

/-- The congruences corresponding to the two labels cannot share an odd
prime factor, since the two right forms differ by four. -/
theorem shift_labels_coprime {q m r : ℕ} (hm₄ : m.Coprime 4)
    (hm : m ∣ q + 6) (hr : r ∣ q + 2) : m.Coprime r := by
  have hg₁ := Nat.gcd_dvd_left m r
  have hg₂ := Nat.gcd_dvd_right m r
  have hFour := Nat.dvd_sub (hg₁.trans hm) (hg₂.trans hr)
  have hh : q + 6 - (q + 2) = 4 := by omega
  rw [hh] at hFour
  exact Nat.eq_one_of_dvd_coprimes hm₄ hg₁ hFour

/-- Two points in the same row have a single lag. Each of the three
other affine factor coordinates uses its exact lag, with no endpoint shift. -/
theorem same_row_lag {q q' m r v v' s s' : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hC : m.Coprime r) (hqq : q ≤ q')
    (hv : q + 6 = m * v) (hv' : q' + 6 = m * v')
    (hs : q + 2 = r * s) (hs' : q' + 2 = r * s') :
    ∃ h : ℕ, q' = q + (m * r) * h ∧ v' = v + r * h ∧ s' = s + m * h := by
  have hmDiv : m ∣ q' - q := by
    have hEq : q' - q = (q' + 6) - (q + 6) := by omega
    rw [hEq, hv, hv', ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right m _
  have hrDiv : r ∣ q' - q := by
    have hEq : q' - q = (q' + 2) - (q + 2) := by omega
    rw [hEq, hs, hs', ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right r _
  obtain ⟨h, hLag⟩ := hC.mul_dvd_of_dvd_of_dvd hmDiv hrDiv
  have hq' : q' = q + (m * r) * h := by omega
  refine ⟨h, hq', Nat.eq_of_mul_eq_mul_left hm ?_, Nat.eq_of_mul_eq_mul_left hr ?_⟩
  · calc
      m * v' = q' + 6 := hv'.symm
      _ = (q + 6) + (m * r) * h := by omega
      _ = m * (v + r * h) := by rw [hv]; ring
  · calc
      r * s' = q' + 2 := hs'.symm
      _ = (q + 2) + (m * r) * h := by omega
      _ = r * (s + m * h) := by rw [hs]; ring

/-- Retaining one wheel class multiplies all three steps by the wheel. -/
theorem same_row_lag_with_wheel {W q q' m r v v' s s' : ℕ}
    (hm : 0 < m) (hr : 0 < r) (hC : m.Coprime r) (hW : W.Coprime (m * r))
    (hWdiff : W ∣ q' - q) (hqq : q ≤ q')
    (hv : q + 6 = m * v) (hv' : q' + 6 = m * v')
    (hs : q + 2 = r * s) (hs' : q' + 2 = r * s') :
    ∃ h : ℕ, q' = q + (W * m * r) * h ∧ v' = v + (W * r) * h ∧
      s' = s + (W * m) * h := by
  obtain ⟨j, hq, hvj, hsj⟩ := same_row_lag hm hr hC hqq hv hv' hs hs'
  have hDiff : q' - q = (m * r) * j := by omega
  obtain ⟨h, hj⟩ := hW.dvd_of_dvd_mul_left (hDiff ▸ hWdiff)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [hq, hj]
    ring
  · rw [hvj, hj]
    ring
  · rw [hsj, hj]
    ring

theorem bounded_progression_card {S : Finset ℕ} {q M H : ℕ}
    (hS : ∀ q' ∈ S, ∃ h ≤ H, q' = q + M * h) : S.card ≤ H + 1 := by
  let A := (range (H + 1)).image fun h => q + M * h
  have hSub : S ⊆ A := by
    intro q' hq'
    obtain ⟨h, hH, hEq⟩ := hS q' hq'
    exact mem_image.mpr ⟨h, mem_range.mpr (Nat.lt_succ_of_le hH), hEq.symm⟩
  exact (card_le_card hSub).trans (card_image_le.trans_eq (card_range _))

/-- An absolute bound for all pairs retained in a short-lag expansion.
The sets may already contain all arithmetic filters. -/
theorem short_pair_mass_le {ι : Type*} (S : Finset ι) (F : ι → Finset ι)
    (w : ι → ℝ) {B : ℝ} {H : ℕ}
    (hSize : ∀ q ∈ S, (F q).card ≤ H)
    (hMain : ∀ q ∈ S, |w q| ≤ B)
    (hNeighbors : ∀ q ∈ S, ∀ q' ∈ F q, |w q'| ≤ B) :
    (∑ q ∈ S, ∑ q' ∈ F q, |w q * w q'|) ≤ (S.card : ℝ) * H * B ^ 2 := by
  calc
    (∑ q ∈ S, ∑ q' ∈ F q, |w q * w q'|) ≤ ∑ q ∈ S, (H : ℝ) * B ^ 2 := by
      apply sum_le_sum
      intro q hq
      calc
        (∑ q' ∈ F q, |w q * w q'|) ≤ ∑ _q' ∈ F q, B ^ 2 := by
          apply sum_le_sum
          intro q' hq'
          rw [abs_mul, pow_two]
          exact mul_le_mul (hMain q hq) (hNeighbors q hq q' hq')
            (abs_nonneg _) ((abs_nonneg _).trans (hMain q hq))
        _ ≤ (H : ℝ) * B ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hSize q hq)) (sq_nonneg B)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- A shared divisor of two coprime-step coordinates divides the row lag. -/
theorem common_divisor_dvd_lag {a a' d h p : ℕ} (hStep : a' = a + d * h)
    (hC : p.Coprime d) (ha : p ∣ a) (ha' : p ∣ a') : p ∣ h := by
  apply hC.dvd_of_dvd_mul_left
  simpa only [hStep, Nat.add_sub_cancel_left] using Nat.dvd_sub ha' ha

/-- The nonzero multiples of a positive lag divisor give an H/p cap,
with no additive constant. -/
theorem bounded_positive_multiples_card {S : Finset ℕ} {p H : ℕ} (hp : 0 < p)
    (hS : ∀ h ∈ S, 0 < h ∧ h ≤ H ∧ p ∣ h) : S.card ≤ H / p := by
  let A := (Icc 1 (H / p)).image fun j => p * j
  have hSub : S ⊆ A := by
    intro h hh
    obtain ⟨hPos, hBound, j, hEq⟩ := hS h hh
    have hj : 0 < j := by
      by_contra! hj
      have hZero : j = 0 := by omega
      simp [hZero] at hEq
      omega
    have hjH : j ≤ H / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm, ← hEq] using hBound)
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj, hjH⟩, hEq.symm⟩
  exact (card_le_card hSub).trans (card_image_le.trans_eq (by simp [Nat.card_Icc]))

theorem signed_factor_product {t m v : ℕ} (ht : t = m * v) (hSq : Squarefree t) :
    μ t = μ m * μ v := by
  have hC : m.Coprime v := Nat.coprime_of_squarefree_mul (ht ▸ hSq)
  rw [ht, isMultiplicative_moebius.map_mul_of_coprime hC]

theorem signed_first_factor {t m v : ℕ} (hm : m.Prime)
    (ht : t = m * v) (hSq : Squarefree t) : μ t = -μ v := by
  rw [signed_factor_product ht hSq, moebius_apply_prime hm, neg_one_mul]

theorem vonMangoldt_exact_on_squarefree {j : ℕ} (hSq : Squarefree j) :
    ArithmeticFunction.vonMangoldt j = if j.Prime then Real.log (j : ℝ) else 0 := by
  by_cases hP : j.Prime
  · simpa only [ite_eq_left hP] using vonMangoldt_apply_prime hP
  · simp only [ite_eq_right hP]
    exact vonMangoldt_eq_zero_iff.mpr
      (fun h => hP (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hSq, h⟩))

/-- Separate a row-constant prime progression error from the remaining
centered correlation. The equality holds for any chosen row level and mean. -/
theorem centered_row_sum {ι : Type*} (S : Finset ι) (a v : ι → ℝ) (c u : ℝ) :
    (∑ q ∈ S, a q * v q) =
      c * (∑ q ∈ S, a q) + u * ((∑ q ∈ S, v q) - c * S.card) +
        ∑ q ∈ S, (a q - u) * (v q - c) := by
  calc
    (∑ q ∈ S, a q * v q) =
        ∑ q ∈ S, (c * a q + u * (v q - c) + (a q - u) * (v q - c)) := by
      apply sum_congr rfl
      intro q _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring

theorem squared_row_split {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ) :
    (∑ q ∈ S, w q) ^ 2 =
      (∑ q ∈ S, (w q) ^ 2) + ∑ q ∈ S, ∑ q' ∈ S.erase q, w q * w q' := by
  rw [pow_two, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum, pow_two]
  simpa only [add_comm] using
    (Finset.sum_erase_add S (fun q' => w q * w q') hq).symm

#print axioms sum_right_rows
#print axioms row_label_power_bounds
#print axioms shift_labels_coprime
#print axioms same_row_lag
#print axioms same_row_lag_with_wheel
#print axioms bounded_progression_card
#print axioms short_pair_mass_le
#print axioms common_divisor_dvd_lag
#print axioms bounded_positive_multiples_card
#print axioms signed_factor_product
#print axioms signed_first_factor
#print axioms vonMangoldt_exact_on_squarefree
#print axioms centered_row_sum
#print axioms squared_row_split

end Chen39SignedTypeIIRows
