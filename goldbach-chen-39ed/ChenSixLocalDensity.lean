import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
Uniform local-density bound for the six affine forms in the balanced
right-endpoint search. The worst normalized factors telescope when we
include every integer greater than six.
-/

namespace ChenSixLocalDensity

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open scoped Classical

private noncomputable def factor (m : ℕ) : ℝ :=
  (1 - 6 / (m : ℝ)) * (1 + 1 / ((m : ℝ) - 1)) ^ 6

private noncomputable def constant : ℝ := 720 / 46656

private theorem factor_bounds {m : ℕ} (hm : 6 < m) :
    0 ≤ factor m ∧ factor m ≤ 1 := by
  have hx : (6 : ℝ) < m := by exact_mod_cast hm
  have hM : (0 : ℝ) < m := by linarith
  have hP : 0 < (m : ℝ) - 1 := by linarith
  have hDiv : 1 / (m : ℝ) < 1 := (div_lt_one hM).mpr (by linarith)
  have he : 1 + 1 / ((m : ℝ) - 1) = (1 - 1 / (m : ℝ))⁻¹ := by
    field_simp [hM.ne', hP.ne', (sub_pos.mpr hDiv).ne']
    ring
  have hBern := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith : -2 ≤ -(1 / (m : ℝ))) 6
  have hB : 1 - 6 / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ 6 := by
    norm_num only [Nat.cast_ofNat] at hBern
    convert hBern using 1
    ring
  refine ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr hx.le)) (by positivity), ?_⟩
  rw [factor, he, inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (pow_pos (sub_pos.mpr hDiv) _)).mpr hB

private theorem factor_step {m : ℕ} (hm : 6 ≤ m) :
    factor (m + 1) * (((m + 1).descFactorial 6 : ℕ) : ℝ) =
      (((m : ℝ) + 1) / m) ^ 6 * ((m.descFactorial 6 : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx' : (m : ℝ) + 1 ≠ 0 := by positivity
  have h₁ : (m + 1).descFactorial 6 = (m + 1) * m.descFactorial 5 := Nat.succ_descFactorial_succ m 5
  have h₂ : m.descFactorial 6 = (m - 5) * m.descFactorial 5 := Nat.descFactorial_succ m 5
  rw [h₁, h₂, factor]
  push_cast [Nat.cast_sub (show 5 ≤ m by omega)]
  rw [add_sub_cancel_right]
  field_simp [hx.ne', hx']
  ring

private theorem product_identity (N : ℕ) (hN : 6 ≤ N) :
    (∏ m ∈ Ioc 6 N, factor m) * ((N.descFactorial 6 : ℕ) : ℝ) = constant * (N : ℝ) ^ 6 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [constant, Nat.descFactorial]
  | succ n hn ih =>
    have hx : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [prod_Ioc_succ_top hn, mul_assoc, factor_step hn]
    calc
      _ = (((n : ℝ) + 1) / n) ^ 6 *
          ((∏ m ∈ Ioc 6 n, factor m) * ((n.descFactorial 6 : ℕ) : ℝ)) := by ring
      _ = constant * ((n + 1 : ℕ) : ℝ) ^ 6 := by
        rw [ih, Nat.cast_add_one]
        field_simp [hx.ne']

private theorem normalized_subset_lower (z : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 6 (max 6 z)) :
    constant ≤ ∏ p ∈ s, factor p := by
  let N := max 6 z
  have hn : 6 ≤ N := le_max_left _ _
  have hx : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfloor : constant ≤ ∏ m ∈ Ioc 6 N, factor m := by
    have hdesc : ((N.descFactorial 6 : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
      exact_mod_cast Nat.descFactorial_le_pow N 6
    apply le_of_mul_le_mul_right _ (pow_pos hx 6)
    calc
      _ = (∏ m ∈ Ioc 6 N, factor m) * ((N.descFactorial 6 : ℕ) : ℝ) := (product_identity N hn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdesc (prod_nonneg fun m hm => (factor_bounds (mem_Ioc.mp hm).1).1)
  exact hfloor.trans (prod_le_prod_of_subset_of_le_one₀ hs
    (fun m hm => (factor_bounds (mem_Ioc.mp hm).1).1)
    (fun m hm _ => (factor_bounds (mem_Ioc.mp hm).1).2))

/-- The truncated six-dimensional singular series has an explicit uniform lower bound. -/
theorem normalized_six_lower (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hSmall : ∀ p, p.Prime → p ≤ 6 → (R p).card = 0)
    (hCard : ∀ p, p.Prime → (R p).card ≤ 6) :
    720 / 46656 ≤ density R z * (primeProduct z.primesLE) ^ 6 := by
  let S := z.primesLE.filter (fun p => 6 < p)
  have hS : S ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    obtain ⟨hpr, h₆⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨h₆, (Nat.mem_primesLE.mp hpr).1.trans (le_max_right _ _)⟩
  have hLower := normalized_subset_lower z S hS
  change constant ≤ ∏ p ∈ z.primesLE.filter (fun p => 6 < p), factor p at hLower
  rw [prod_filter] at hLower
  have hNorm := prod_le_prod₀ (s := z.primesLE)
    (f := fun p => if 6 < p then factor p else 1)
    (g := fun p => (1 - localMass R p) * (1 + 1 / ((p : ℝ) - 1)) ^ 6)
    (fun p _ => by split_ifs with h; exact (factor_bounds h).1; norm_num)
    (fun p hp => by
      have hprime := Nat.prime_of_mem_primesLE hp
      have hx : (1 : ℝ) < p := Nat.cast_lt.mpr hprime.one_lt
      have hM : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      by_cases hFull : 6 < p
      · rw [ite_eq_left hFull, factor]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hC : ((R p).card : ℝ) ≤ 6 := by exact_mod_cast hCard p hprime
        exact sub_le_sub_left (div_le_div_of_nonneg_right hC (Nat.cast_nonneg p)) 1
      · simp only [ite_eq_right hFull, localMass, hSmall p hprime (by omega), Nat.cast_zero, zero_div, sub_zero, one_mul]
        exact one_le_pow₀ (le_add_of_nonneg_right hM))
  rw [prod_mul_distrib, Finset.prod_pow] at hNorm
  exact hLower.trans hNorm

/-- A single constant works for every balanced row and every sieve cutoff. -/
theorem six_root_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ),
      (∀ p, p.Prime → p ≤ 6 → (R p).card = 0) →
      (∀ p, p.Prime → (R p).card ≤ 6) →
      C / (1 + Real.log ((z : ℝ) + 1)) ^ 6 ≤ density R z := by
  obtain ⟨K, hK, hMertens⟩ := prime_product_band
  have hKp := zero_lt_one.trans_le hK
  refine ⟨constant / K ^ 6, div_pos (by norm_num [constant]) (pow_pos hKp _), ?_⟩
  intro R z hSmall hCard
  let L := 1 + Real.log ((z : ℝ) + 1)
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg z)))
  have hP : primeProduct z.primesLE ≤ K * L := by simpa [L] using hMertens z 0 (Nat.zero_le _)
  have hP₀ : 0 ≤ primeProduct z.primesLE := by
    apply prod_nonneg
    intro p hp
    have hx : (1 : ℝ) < p := Nat.cast_lt.mpr (Nat.prime_of_mem_primesLE hp).one_lt
    positivity
  have hD₀ : 0 ≤ density R z := by
    apply prod_nonneg
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    by_cases h : p ≤ 6
    · simp [localMass, hSmall p hpr h]
    · have hx : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hC : (R p).card ≤ p := (hCard p hpr).trans (by omega)
      exact sub_nonneg.mpr ((div_le_one hx).mpr (Nat.cast_le.mpr hC))
  have hProd := (normalized_six_lower R z hSmall hCard).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP₀ hP 6) hD₀)
  change constant / K ^ 6 / L ^ 6 ≤ density R z
  rw [div_div, ← mul_pow]
  exact (div_le_iff₀ (pow_pos (mul_pos hKp hL) _)).mpr hProd

end ChenSixLocalDensity
