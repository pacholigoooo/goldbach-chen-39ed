import Chen39FiveDilatedPrimeGap
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Explicit complementary intervals for the genuine left summand. -/
namespace Chen39FiveDilatedLeftIntervals

open Chen39FiveDilatedPrimeGap

set_option maxHeartbeats 500000 in
theorem complementary_factor {T p : ℕ} {δ : ℝ} (hT : 0 < T) (hp : 0 < p) (hPT : p ≤ T)
    (hΩ : 1 < p.primeFactorsList.length) (hSep : separated T p δ) :
    ∃ r d : ℕ,
      r.Prime ∧ 0 < d ∧ p=r*d ∧ d.primeFactorsList.length+1=p.primeFactorsList.length ∧
      (T : ℝ)^(highExponent p.primeFactorsList.length δ) < (r : ℝ) ∧
      (d : ℝ) < (T : ℝ)^(1-highExponent p.primeFactorsList.length δ) := by
  obtain ⟨r,hr,hD,hLarge⟩ := hSep hΩ
  let d := p/r
  let b := highExponent p.primeFactorsList.length δ
  have hm : r*d=p := Nat.mul_div_cancel' hD
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hp hD) hr.pos
  have hLength : d.primeFactorsList.length+1=p.primeFactorsList.length := by
    have h := (Nat.perm_primeFactorsList_mul (a := r) (b := d) hr.ne_zero hd.ne').length_eq
    rw [hm,Nat.primeFactorsList_prime hr,List.length_append,List.length_singleton] at h
    omega
  have hT₀ : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  refine ⟨r,d,hr,hd,hm.symm,hLength,hLarge,?_⟩
  change (d : ℝ) < (T : ℝ)^(1-b)
  by_contra! hBad
  have hProduct : (r : ℝ)*(d : ℝ) ≤ (T : ℝ) := by exact_mod_cast (hm.le.trans hPT)
  have ht : (T : ℝ) < (T : ℝ) := calc
    _ = (T : ℝ)^b*(T : ℝ)^(1-b) := by rw [← Real.rpow_add hT₀,show b+(1-b)=1 by ring,Real.rpow_one]
    _ ≤ (T : ℝ)^b*(d : ℝ) := mul_le_mul_of_nonneg_left hBad (Real.rpow_nonneg hT₀.le _)
    _ < (r : ℝ)*(d : ℝ) := mul_lt_mul_of_pos_right hLarge (Nat.cast_pos.mpr hd)
    _ ≤ _ := hProduct
  exact (lt_irrefl _ ht)

/-- A two-factor left summand splits strictly across the two half-power
cutoffs. The cutoff is at the physical target, so no dilation is hidden. -/
theorem semiprime_intervals {T p : ℕ} {δ : ℝ} (hT : 0 < T) (hp : 0 < p) (hPT : p ≤ T)
    (hΩ : p.primeFactorsList.length=2) (hSep : separated T p δ) :
    ∃ r d : ℕ, r.Prime ∧ d.Prime ∧ p=r*d ∧
      (T : ℝ)^(1/2+δ) < (r : ℝ) ∧ (d : ℝ) < (T : ℝ)^(1/2-δ) := by
  obtain ⟨r,d,hr,_,hm,hLen,hB,hS⟩ := complementary_factor hT hp hPT (by omega) hSep
  have hd : d.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by
    change d.primeFactorsList.length=1
    omega)
  have hb : highExponent p.primeFactorsList.length δ=1/2+δ := by rw [hΩ]; norm_num [highExponent]
  rw [hb] at hB hS
  have hs : 1-(1/2+δ)=1/2-δ := by ring
  exact ⟨r,d,hr,hd,hm,hB,hs ▸ hS⟩

/-- With three factors, one crosses the upper cube-root cutoff while a
different factor falls below the corresponding lower cutoff. -/
theorem three_factor_intervals {T p : ℕ} {δ : ℝ} (hT : 0 < T) (hp : 0 < p) (hPT : p ≤ T)
    (hΩ : p.primeFactorsList.length=3) (hδ : 0 < δ) (hT' : 1 < T) (hSep : separated T p δ) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r∣p ∧ s∣p ∧ r ≠ s ∧
      (T : ℝ)^(1/3+δ) < (r : ℝ) ∧ (s : ℝ) < (T : ℝ)^(1/3-δ/2) := by
  obtain ⟨r,d,hr,hd,hm,hLen,hB,hS⟩ := complementary_factor hT hp hPT (by omega) hSep
  obtain ⟨s,t,hList⟩ := List.length_eq_two.mp (show d.primeFactorsList.length=2 by omega)
  have hs : s∈d.primeFactorsList := by rw [hList]; simp
  have ht : t∈d.primeFactorsList := by rw [hList]; simp
  have hd' : d=s*t := by rw [← Nat.prod_primeFactorsList hd.ne',hList]; simp
  have hb : highExponent p.primeFactorsList.length δ=1/3+δ := by rw [hΩ]; norm_num [highExponent]
  rw [hb] at hB hS
  let c := (T : ℝ)^(1/3-δ/2)
  have hS' : (d : ℝ) < c*c := by
    dsimp only [c]
    rwa [← Real.rpow_add (Nat.cast_pos.mpr hT),show (1/3-δ/2)+(1/3-δ/2)=1-(1/3+δ) by ring]
  have hSmall : (s : ℝ) < c ∨ (t : ℝ) < c := by
    by_contra! hBad
    have hD : c*c ≤ (d : ℝ) := by
      rw [hd',Nat.cast_mul]
      exact mul_le_mul hBad.1 hBad.2 (by dsimp only [c]; positivity) (Nat.cast_nonneg _)
    exact (not_le_of_gt hS') hD
  obtain ⟨u,hu,hu'⟩ : ∃ u∈d.primeFactorsList,(u : ℝ)<c :=
    hSmall.elim (fun h => ⟨s,hs,h⟩) (fun h => ⟨t,ht,h⟩)
  have hR : r∣p := hm ▸ dvd_mul_right r d
  have hU : u∣p := (Nat.dvd_of_mem_primeFactorsList hu).trans (hm ▸ dvd_mul_left d r)
  have hUpper : c ≤ (T : ℝ)^(1/3+δ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hT'.le)
    (by linarith only [hδ])
  have hNe : r ≠ u := by intro h; rw [h] at hB; exact (not_lt_of_ge hUpper) (hB.trans hu')
  exact ⟨r,u,hr,Nat.prime_of_mem_primeFactorsList hu,hR,hU,hNe,hB,hu'⟩

#print axioms complementary_factor
#print axioms semiprime_intervals
#print axioms three_factor_intervals

end Chen39FiveDilatedLeftIntervals
