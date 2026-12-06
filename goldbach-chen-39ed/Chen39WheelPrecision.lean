import Chen39BareTripleSieve
import Mathlib.Tactic

/-! Finite estimates for a whole small-prime wheel followed by a signed lower
sieve, and for the two possible divisibility obstructions on a Chen left end. -/

namespace Chen39WheelPrecision

open Finset

theorem product_norm {ι : Type*} (P : Finset ι) (u : ι → ℝ)
    (h₀ : ∀ i ∈ P, 0 ≤ u i) (h₁ : ∀ i ∈ P, u i < 1) :
    (∏ i ∈ P, (1+u i)) ≤ 1 / (∏ i ∈ P, (1-u i)) := by
  apply (le_div_iff₀ (prod_pos (fun i hi => sub_pos.mpr (h₁ i hi)))).mpr
  rw [← prod_mul_distrib]
  calc
    _ ≤ ∏ _i ∈ P, (1:ℝ) := by
      apply prod_le_prod₀
      · intro i hi
        exact mul_nonneg (by linarith [h₀ i hi]) (sub_nonneg.mpr (h₁ i hi).le)
      · intro i _
        nlinarith [sq_nonneg (u i)]
    _ = 1 := by simp

/-- The model error is relative for each selected residue class. A lower
sieve with model mass at least three quarters of the product survives this
perturbation, even though its coefficients can have either sign. -/
theorem lower_sieve_stable {ι : Type*} (S : Finset ι)
    (c x m : ι → ℝ) {N V err count : ℝ} (hN : 0 ≤ N) (hV : 0 < V)
    (he : 0 ≤ err) (heV : err ≤ V^2/4)
    (counts : ∀ i ∈ S, |x i-m i| ≤ err*m i)
    (coeff : ∑ i ∈ S, |c i| * m i ≤ N/V)
    (main : 3/4*N*V ≤ ∑ i ∈ S, c i*m i)
    (lower : ∑ i ∈ S, c i*x i ≤ count) : N*V/2 ≤ count := by
  have diff : (∑ i ∈ S, c i*m i) - (∑ i ∈ S, c i*x i) ≤ err*(N/V) := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ S, err*(|c i| * m i) := by
        apply sum_le_sum
        intro i hi
        calc
          c i*m i-c i*x i = c i*(m i-x i) := by ring
          _ ≤ |c i*(m i-x i)| := le_abs_self _
          _ = |c i| * |x i-m i| := by rw [abs_mul,abs_sub_comm]
          _ ≤ |c i| * (err*m i) := mul_le_mul_of_nonneg_left (counts i hi) (abs_nonneg _)
          _ = _ := by ring
      _ = err * ∑ i ∈ S, |c i| * m i := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left coeff he
  have budget : err*(N/V) ≤ N*V/4 := by
    calc
      _ ≤ (V^2/4)*(N/V) := mul_le_mul_of_nonneg_right heV (div_nonneg hN hV.le)
      _ = _ := by field_simp
  linarith only [main,diff,budget,lower]

private theorem two_factors_exhaust {t r s : ℕ} (ht : t ≠ 0)
    (hr : r.Prime) (hs : s.Prime) (hd : r*s ∣ t)
    (hΩ : t.primeFactorsList.length ≤ 2) : t=r*s := by
  obtain ⟨k,hk⟩ := hd
  have hn : k ≠ 0 := by rintro rfl; simp_all
  have h₁₂ := (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] at h₁₂
  have h₃ := (Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hr.ne_zero hs.ne_zero) hn).length_eq
  rw [← hk] at h₃
  simp only [List.length_append, List.length_cons, List.length_nil] at h₁₂ h₃
  have hnil : k.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
  have hk₁ : k=1 := ((Nat.primeFactorsList_eq_nil k).mp hnil).resolve_left hn
  rw [hk,hk₁,mul_one]

/-- If at least one included prime divides the left prime, or two different
ones divide its companion, a true Chen left endpoint lies below the square
of the cutoff. No interval restriction on q beyond q ≤ n is required. -/
theorem chen_left_small {n q z : ℕ} (hq : q ≤ n) (hz : 1 ≤ z)
    (hp : (n-q).Prime) (hΩ : (n-q+2).primeFactorsList.length ≤ 2)
    (hit : (∃ l ≤ z, l.Prime ∧ q ≡ n [MOD l]) ∨
      (∃ r ≤ z, ∃ s ≤ z, r.Prime ∧ s.Prime ∧ r ≠ s ∧
        q ≡ n+2 [MOD r] ∧ q ≡ n+2 [MOD s])) :
    n-q ≤ z^2 := by
  rcases hit with ⟨l,hlz,hl,h⟩ | ⟨r,hrz,s,hsz,hr,hs,hne,h₁,h₂⟩
  · have hd := (Nat.modEq_iff_dvd' hq).mp h
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (hl.ne_one h).elim
    · calc
        n-q = l := h.symm
        _ ≤ z := hlz
        _ ≤ z^2 := by nlinarith [Nat.mul_le_mul_left z hz]
  · have hsub : n+2-q=n-q+2 := by omega
    have hd₁ := (Nat.modEq_iff_dvd' (show q ≤ n+2 by omega)).mp h₁
    have hd₂ := (Nat.modEq_iff_dvd' (show q ≤ n+2 by omega)).mp h₂
    rw [hsub] at hd₁ hd₂
    have hd := ((Nat.coprime_primes hr hs).mpr hne).mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have he := two_factors_exhaust (by omega) hr hs hd hΩ
    have hb := Nat.mul_le_mul hrz hsz
    rw [pow_two]
    omega

/-- Only the largest inspected prime enters the cutoff for the physical
left endpoint, even when the product of the inspected prime squares grows. -/
theorem residues_of_large_chen {P : Finset ℕ} {a n q z : ℕ}
    (hP : ∀ l ∈ P, l.Prime ∧ l ≤ z) (hz : 1 ≤ z) (hq : q ≤ n)
    (hrow : ∀ l ∈ P, n ≡ a [MOD l^2])
    (hp : Sol39Chen.ChenPrime (n-q)) (hlarge : z^2 < n-q) :
    (∀ l ∈ P, ¬ q ≡ a [MOD l]) ∧
    (∀ r ∈ P, ∀ s ∈ P, q ≡ a+2 [MOD r] → q ≡ a+2 [MOD s] → r=s) ∧
    (∀ l ∈ P, ¬ q ≡ a+2 [MOD l^2]) := by
  have hmod {l : ℕ} (hl : l ∈ P) : n ≡ a [MOD l] :=
    (hrow l hl).of_dvd (by rw [pow_two]; exact dvd_mul_right l l)
  refine ⟨?_, ?_, ?_⟩
  · intro l hl h
    exact (Nat.not_le_of_lt hlarge) (chen_left_small hq hz hp.1 hp.2
      (Or.inl ⟨l, (hP l hl).2, (hP l hl).1, h.trans (hmod hl).symm⟩))
  · intro r hr s hs h₁ h₂
    by_contra hne
    exact (Nat.not_le_of_lt hlarge) (chen_left_small hq hz hp.1 hp.2
      (Or.inr ⟨r, (hP r hr).2, s, (hP s hs).2, (hP r hr).1, (hP s hs).1, hne,
        h₁.trans ((hmod hr).add_right 2).symm, h₂.trans ((hmod hs).add_right 2).symm⟩))
  · intro l hl h
    have hd := (Nat.modEq_iff_dvd' (show q ≤ n+2 by omega)).mp
      (h.trans ((hrow l hl).add_right 2).symm)
    rw [show n+2-q=n-q+2 by omega, pow_two] at hd
    have he := two_factors_exhaust (by omega) (hP l hl).1 (hP l hl).1 hd hp.2
    have hb := Nat.mul_le_mul (hP l hl).2 (hP l hl).2
    rw [pow_two] at hlarge
    omega

/-- A repeated marker can actually account for the whole Chen companion.
The physical witness is in the hard row and has p = 19² − 2. -/
theorem repeated_marker_example :
    200+200/2 < (376:ℕ) ∧ 376 ≤ 2*200 ∧ 376%30=16 ∧
    359+17=376 ∧ 359+2=19^2 ∧ 17 ≡ 376+2 [MOD 19^2] ∧
    Sol39Chen.ChenPrime 359 ∧ Sol39Chen.HasRepresentation 376 := by
  have h19 : Nat.Prime 19 := by norm_num
  have hp : Sol39Chen.ChenPrime 359 := by
    refine ⟨by norm_num, ?_⟩
    rw [show 359+2=19*19 by decide]
    exact (h19.mul_isAlmostPrime_two h19).2.le
  have hPair : Sol39Chen.ChenPrime 17 ∧ Sol39Chen.ChenPrime (17+6) := by
    apply Chen39BareTripleSieve.branch_A (j := 0) <;> norm_num [Nat.primeFactorsList_prime h19]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hp, ?_⟩
  exact ⟨359, Finset.mem_range.mpr (by decide), hp, hPair⟩

/-- A separate larger guard modulus for each possible small left prime
removes even those endpoint exceptions from the selected progression. -/
theorem guard_excludes_prime_right {n q z : ℕ} (hq : q ≤ n) (hz : 1 ≤ z)
    (hn : 5*z^2 < n) (hp : Sol39Chen.ChenPrime (n-q))
    (hit : (∃ l ≤ z, l.Prime ∧ q ≡ n [MOD l]) ∨
      (∃ r ≤ z, ∃ s ≤ z, r.Prime ∧ s.Prime ∧ r ≠ s ∧
        q ≡ n+2 [MOD r] ∧ q ≡ n+2 [MOD s]))
    (guards : ∀ p ≤ z^2, p.Prime →
      ∃ s ≤ 4*z^2, s.Prime ∧ n ≡ p [MOD s]) : ¬ q.Prime := by
  intro hprime
  have hsmall := chen_left_small hq hz hp.1 hp.2 hit
  obtain ⟨s, hs, hsp, hrow⟩ := guards (n-q) hsmall hp.1
  have hd := (Nat.modEq_iff_dvd' (Nat.sub_le n q)).mp hrow.symm
  rw [show n-(n-q)=q by omega] at hd
  have heq := (Nat.prime_dvd_prime_iff_eq hsp hprime).mp hd
  omega

/-- At cutoff 17 the target is 1 modulo both marker primes and has an
actual four-prime right witness with its left endpoint equal to 17. -/
theorem small_endpoint_example :
    24000 + 24000/2 < (40444:ℕ) ∧ 40444 ≤ 2*24000 ∧ 40444%6=4 ∧
    40444%(13*17)=1 ∧ 40427%17=1 ∧ 17+40427=40444 ∧
    Sol39Chen.ChenPrime 17 ∧ Sol39Chen.ChenPrime 40427 ∧
    Sol39Chen.ChenPrime (40427+6) ∧ Sol39Chen.HasRepresentation 40444 := by
  have hp : Sol39Chen.ChenPrime 17 := by
    refine ⟨by norm_num, ?_⟩
    rw [show 17+2=19 by decide,Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19)]
    decide
  have hPair : Sol39Chen.ChenPrime 40427 ∧ Sol39Chen.ChenPrime (40427+6) := by
    apply Chen39BareTripleSieve.branch_A (j := 1347)
    · norm_num
    · norm_num
    · norm_num
    · rw [show 30*1347+19=40429 by decide,Nat.primeFactorsList_prime (by norm_num : Nat.Prime 40429)]
      decide
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,hp,hPair.1,hPair.2,?_⟩
  exact ⟨17,Finset.mem_range.mpr (by decide),hp,hPair⟩

#print axioms product_norm
#print axioms lower_sieve_stable
#print axioms chen_left_small
#print axioms residues_of_large_chen
#print axioms repeated_marker_example
#print axioms guard_excludes_prime_right
#print axioms small_endpoint_example

end Chen39WheelPrecision
