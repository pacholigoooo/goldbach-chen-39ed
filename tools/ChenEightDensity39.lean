import ChenEightSieve39

/-! Uniform Euler-product comparisons with a bounded number of forbidden residues. -/
namespace ChenEightDensity39

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped BigOperators Topology Classical

theorem density_pos (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hR : ∀ p, p.Prime → localMass R p ≤ 4/5) : 0 < density R z := by
  apply prod_pos
  intro p hp
  linarith only [hR p (Nat.prime_of_mem_primesLE hp)]

private noncomputable def squareTail : ℝ := ∑' n : ℕ, 1 / (n : ℝ)^2

private theorem sum_reciprocal_square_le (P : Finset ℕ) :
    ∑ p ∈ P, (1 / (p : ℝ)^2) ≤ squareTail :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum P
    (fun n _ => by positivity)

private theorem log_local (k : ℕ) {x p : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x)
    (hmax : x ≤ 4/5) (hm : x ≤ (k : ℝ)/p) :
    -(k : ℝ) * Real.log (1 + 1/(p-1)) - (5*(k : ℝ)^2) * (1/p^2) ≤ Real.log (1-x) := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 0 < p-1 := by linarith only [hp]
  have hpos : 0 < 1-x := by linarith only [hmax]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have heq : (1-x)⁻¹ - 1 = x + x^2/(1-x) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at hinv
  have hquad : x^2/(1-x) ≤ 5*x^2 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 4-5*x by linarith only [hmax])]
  have hsquare := pow_le_pow_left₀ hx hm 2
  rw [show ((k : ℝ)/p)^2 = (k : ℝ)^2*(1/p^2) by ring] at hsquare
  have hg : 1/(p:ℝ) ≤ Real.log (1+1/(p-1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1+1/(p-1) by positivity)
    have he : 1-(1+1/(p-1))⁻¹ = 1/p := by
      have ht : 1+1/(p-1) = p/(p-1) := by field_simp [hp₁.ne']; ring
      rw [ht, inv_div]
      field_simp [hp₀.ne']
      ring
    rwa [he] at h
  linarith only [hinv,hquad,hsquare,hm,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg k),
    show (k : ℝ)/p = (k : ℝ)*(1/p) by ring]

private theorem product_of_radius (k : ℕ) (R : (p : ℕ) → Finset (ZMod p)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hR : ∀ p, p.Prime → (R p).card ≤ k ∧ localMass R p ≤ 4/5) :
    Real.exp (-(5*(k : ℝ)^2)*squareTail) ≤
      (∏ p ∈ P, (1-localMass R p)) * primeProduct P^k := by
  have hfactor (p : ℕ) (hp : p ∈ P) : 0 < 1-localMass R p := by
    linarith only [(hR p (hP p hp)).2]
  have hp1 (p : ℕ) (hp : p ∈ P) : 0 < (p : ℝ)-1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    linarith only [hp2]
  have hprime (p : ℕ) (hp : p ∈ P) : 0 < 1+1/((p : ℝ)-1) := by
    have h := hp1 p hp
    positivity
  have hRow (p : ℕ) (hp : p ∈ P) :
      -(k : ℝ) * Real.log (1 + 1/((p : ℝ)-1)) - (5*(k : ℝ)^2) * (1/(p : ℝ)^2) ≤
        Real.log (1-localMass R p) := by
    have hr := hR p (hP p hp)
    apply log_local k (by exact_mod_cast (hP p hp).two_le) (by unfold localMass; positivity) hr.2
    exact div_le_div_of_nonneg_right (by exact_mod_cast hr.1) (Nat.cast_nonneg p)
  have hSum := sum_le_sum hRow
  simp only [sum_sub_distrib, ← mul_sum] at hSum
  have hV := prod_pos hfactor
  have hPP : 0 < primeProduct P := prod_pos hprime
  rw [← Real.exp_log (mul_pos hV (pow_pos hPP k))]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hV.ne' (pow_ne_zero k hPP.ne'), Real.log_pow,
    Real.log_prod (fun p hp => (hfactor p hp).ne')]
  unfold primeProduct
  rw [Real.log_prod (fun p hp => (hprime p hp).ne')]
  linarith only [hSum,mul_le_mul_of_nonneg_left (sum_reciprocal_square_le P)
    (show 0 ≤ 5*(k : ℝ)^2 by positivity)]

/-- Removing an interval of primes costs the corresponding power of its prime product,
up to an absolute factor. The forbidden sets can depend on the target. -/
theorem density_cut_of_radius (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (y z : ℕ), y ≤ z →
      (∀ p, p.Prime → (R p).card ≤ k ∧ localMass R p ≤ 4/5) →
      density R y ≤ C * density R z * primeProduct (z.primesLE \ y.primesLE)^k := by
  let K := (5*(k : ℝ)^2)*squareTail
  refine ⟨Real.exp K, Real.exp_pos _, ?_⟩
  intro R y z hyz hR
  let A := z.primesLE \ y.primesLE
  have hP (p : ℕ) (hp : p ∈ A) : p.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hSub : y.primesLE ⊆ z.primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hyz, Nat.prime_of_mem_primesLE hp⟩
  have hprod : (∏ p ∈ A, (1-localMass R p)) * density R y = density R z := prod_sdiff hSub
  have h := mul_le_mul_of_nonneg_left (product_of_radius k R A hP hR)
    (show 0 ≤ Real.exp K * density R y from
      mul_nonneg (Real.exp_pos _).le (density_pos R y fun p hp => (hR p hp).2).le)
  rw [show Real.exp K * density R y * Real.exp (-(5*(k : ℝ)^2)*squareTail) = density R y by
    rw [show -(5*(k : ℝ)^2)*squareTail = -K by dsimp only [K]; ring,
      mul_right_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]] at h
  have hEq : Real.exp K * density R y * ((∏ p ∈ A, (1-localMass R p)) * primeProduct A^k) =
      Real.exp K * density R z * primeProduct A^k := by
    rw [← hprod]
    ring
  exact h.trans_eq hEq

/-- The logarithmic floor uses the actual bound on the number of forbidden residues. -/
theorem density_log_floor_of_radius (k : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ),
      (∀ p, p.Prime → (R p).card ≤ k ∧ localMass R p ≤ 4/5) →
      c / (1 + Real.log ((z : ℝ)+1))^k ≤ density R z := by
  obtain ⟨C,hC,hcut⟩ := density_cut_of_radius k
  obtain ⟨K,hK,hband⟩ := prime_product_band
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1/(C*K^k), by positivity, ?_⟩
  intro R z hR
  have hmain := hcut R 0 z (Nat.zero_le _) hR
  have hBand := hband z 0 (Nat.zero_le _)
  have hZero : (0 : ℕ).primesLE = ∅ := by decide
  simp only [hZero, sdiff_empty, Nat.cast_zero, zero_add, Real.log_one, add_zero, div_one] at hBand
  simp only [density, hZero, prod_empty, sdiff_empty] at hmain
  change 1 ≤ C * density R z * primeProduct z.primesLE ^ k at hmain
  have hV := (density_pos R z fun p hp => (hR p hp).2).le
  have hPr := (zero_le_one.trans (product_one_le _ fun _ => Nat.prime_of_mem_primesLE) :
    0 ≤ primeProduct z.primesLE)
  have h := hmain.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPr hBand k) (mul_nonneg hC.le hV))
  have hL : 0 < 1+Real.log ((z : ℝ)+1) := by
    have hLog := Real.log_nonneg (show 1 ≤ (z : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) z])
    linarith only [hLog]
  apply (div_le_iff₀ (pow_pos hL k)).mpr
  apply (div_le_iff₀ (mul_pos hC (pow_pos hK₀ k))).mpr
  rw [mul_pow] at h
  convert h using 1
  ring

theorem density_cut_eight : ∃ C : ℝ, 0 < C ∧
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (y z : ℕ), y ≤ z →
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      density R y ≤ C * density R z * primeProduct (z.primesLE \ y.primesLE)^8 :=
  density_cut_of_radius 8

theorem density_log_floor_eight : ∃ c : ℝ, 0 < c ∧
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ),
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      c / (1 + Real.log ((z : ℝ)+1))^8 ≤ density R z := density_log_floor_of_radius 8

#print axioms density_log_floor_of_radius
#print axioms density_cut_eight
#print axioms density_log_floor_eight

end ChenEightDensity39
