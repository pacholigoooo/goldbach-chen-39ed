import Chen39PrimeQSelbergFinite

/-! Positive divisor compression at the shortest three-color Selberg levels. -/

namespace Chen39PrimeQSelbergHarmonic

open Finset ArithmeticFunction Chen39PrimeQSelbergFinite
open scoped BigOperators ArithmeticFunction.zeta Classical
noncomputable section

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- The number of ordered three-factor decompositions. -/
def tripleDivisors : ArithmeticFunction ℕ := ζ * ζ * ζ

theorem tripleDivisors_multiplicative : tripleDivisors.IsMultiplicative :=
  (isMultiplicative_zeta.mul isMultiplicative_zeta).mul isMultiplicative_zeta

theorem tripleDivisors_prime {p : ℕ} (hp : p.Prime) : tripleDivisors p = 3 := by
  rw [tripleDivisors, mul_zeta_apply, hp.divisors]
  have hmem : 1 ∉ ({p} : Finset ℕ) := fun h => hp.ne_one (mem_singleton.mp h).symm
  have hζ₁ : (ζ * ζ : ArithmeticFunction ℕ) 1 = 1 :=
    (isMultiplicative_zeta.mul isMultiplicative_zeta).1
  have hζp : (ζ * ζ : ArithmeticFunction ℕ) p = 2 := by
    rw [mul_zeta_apply, hp.divisors, sum_insert hmem, sum_singleton,
      zeta_apply_ne (by decide), zeta_apply_ne hp.ne_zero]
  rw [sum_insert hmem, sum_singleton, hζ₁, hζp]

def singleHighPrimes (Z n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => Z < p ∧ n.factorization p = 1

def squarefreePart (Z n : ℕ) : ℕ := ∏ p ∈ singleHighPrimes Z n, p

def repeatedHigh (Z n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, Z < p → 2 ≤ n.factorization p

def harmonicMoment (R : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 R, (tripleDivisors n : ℝ) / n

def correctionMoment (Z R : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 R).filter (repeatedHigh Z), (tripleDivisors n : ℝ) / n

theorem squarefreePart_dvd (Z n : ℕ) : squarefreePart Z n ∣ n :=
  (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

theorem squarefreePart_primeFactors (Z n : ℕ) :
    (squarefreePart Z n).primeFactors = singleHighPrimes Z n :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)

theorem squarefree_squarefreePart (Z n : ℕ) : Squarefree (squarefreePart Z n) := by
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq h
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
        (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr h)
  · exact fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).squarefree

theorem squarefreePart_coprime (Z n : ℕ) :
    (squarefreePart Z n).Coprime (n / squarefreePart Z n) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hg
  obtain ⟨p, hP, hp⟩ := Nat.exists_prime_and_dvd hg
  have hpd := hp.trans (Nat.gcd_dvd_left (squarefreePart Z n) (n / squarefreePart Z n))
  have hdpos := (squarefree_squarefreePart Z n).ne_zero
  have hmem := (Nat.mem_primeFactors_of_ne_zero hdpos).2 ⟨hP,hpd⟩
  rw [squarefreePart_primeFactors] at hmem
  have hpLeft := Nat.factorization_eq_one_of_squarefree (squarefree_squarefreePart Z n) hP hpd
  have hpRight : (n / squarefreePart Z n).factorization p = 0 := by
    rw [Nat.factorization_div (squarefreePart_dvd Z n), Finsupp.tsub_apply, hpLeft,
      (mem_filter.mp hmem).2.2, tsub_self]
  have hn : n ≠ 0 := (Nat.mem_primeFactors.mp (mem_filter.mp hmem).1).2.2
  have hk : n / squarefreePart Z n ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (squarefreePart_dvd Z n))
      (Nat.pos_of_ne_zero hdpos)).ne'
  exact (hP.factorization_pos_of_dvd hk
    (hp.trans (Nat.gcd_dvd_right (squarefreePart Z n) (n / squarefreePart Z n)))).ne' hpRight

theorem repeatedHigh_quotient (Z n : ℕ) : repeatedHigh Z (n / squarefreePart Z n) := by
  intro p hp hZ
  obtain ⟨hP,hpk,hk⟩ := Nat.mem_primeFactors.mp hp
  have hpn := hpk.trans (Nat.div_dvd_of_dvd (squarefreePart_dvd Z n))
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  have hpd : ¬p ∣ squarefreePart Z n := fun h =>
    hP.not_dvd_one ((Nat.dvd_gcd h hpk).trans
      (by rw [(squarefreePart_coprime Z n).gcd_eq_one]))
  have hne : n.factorization p ≠ 1 := by
    intro h
    apply hpd
    apply Nat.dvd_of_mem_primeFactors
    rw [squarefreePart_primeFactors]
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP,hpn,hn⟩,hZ,h⟩
  have hpos := hP.factorization_pos_of_dvd hn hpn
  rw [Nat.factorization_div (squarefreePart_dvd Z n), Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hpd, tsub_zero]
  omega

private theorem power_decomposition (Z n : ℕ) :
    (tripleDivisors n : ℝ) / n =
      (∏ p ∈ singleHighPrimes Z n, (3 : ℝ) / p) *
      ((tripleDivisors (n / squarefreePart Z n) : ℝ) / (n / squarefreePart Z n : ℕ)) := by
  have hfact : squarefreePart Z n * (n / squarefreePart Z n) = n :=
    Nat.mul_div_cancel' (squarefreePart_dvd Z n)
  have hnval : (tripleDivisors n : ℝ) =
      (tripleDivisors (squarefreePart Z n) : ℝ) *
      (tripleDivisors (n / squarefreePart Z n) : ℝ) := by
    rw [← Nat.cast_mul,
      ← tripleDivisors_multiplicative.map_mul_of_coprime (squarefreePart_coprime Z n), hfact]
  have hτ : (tripleDivisors (squarefreePart Z n) : ℝ) =
      ∏ _p ∈ singleHighPrimes Z n, (3 : ℝ) := by
    rw [←tripleDivisors_multiplicative.prod_primeFactors (squarefree_squarefreePart Z n),
      squarefreePart_primeFactors, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => by rw [tripleDivisors_prime
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]; norm_num)
  have hncast : (n : ℝ) =
      (squarefreePart Z n : ℝ) * (n / squarefreePart Z n : ℕ) := by
    exact_mod_cast hfact.symm
  rw [prod_div_distrib, ← Nat.cast_prod, ← squarefreePart, ← hτ, div_mul_div_comm, ← hncast, ← hnval]

/-- If every prime up to the Selberg radius belongs to the common three-color
band after the low cutoff, the ordered three-factor harmonic moment factors
through the actual Selberg normalizer. No limiting distribution is assumed. -/
theorem harmonicMoment_le_normalizer_mul_correction (s : BoundingSieve) (Z R : ℕ)
    (hhigh : ∀ p : ℕ, p.Prime → Z < p → p ≤ R →
      p ∈ s.prodPrimes.primeFactors ∧ (3 : ℝ) / p ≤ odds (fun p => s.nu p) p) :
    harmonicMoment R ≤ normalizer s R * correctionMoment Z R := by
  let A := s.prodPrimes.primeFactors.powerset.filter fun A => (∏ p ∈ A, p) ≤ R
  let B := (Icc 1 R).filter (repeatedHigh Z)
  let f : Finset ℕ → ℝ := fun A => ∏ p ∈ A, odds (fun p => s.nu p) p
  let w : ℕ → ℝ := fun n => (tripleDivisors n : ℝ) / n
  let idx : ℕ → Finset ℕ × ℕ := fun n => (singleHighPrimes Z n, n / squarefreePart Z n)
  have himage : ∀ n ∈ Icc 1 R, idx n ∈ A ×ˢ B := by
    intro n hn
    have hnpos : 0 < n := (mem_Icc.mp hn).1
    have hnr := (mem_Icc.mp hn).2
    have hd := squarefreePart_dvd Z n
    have hdpos := Nat.pos_of_ne_zero (squarefree_squarefreePart Z n).ne_zero
    have hdle := Nat.le_of_dvd hnpos hd
    apply mem_product.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, hdle.trans hnr⟩
      intro p hp
      have h := mem_filter.mp hp
      exact (hhigh p (Nat.prime_of_mem_primeFactors h.1) h.2.1
        ((Nat.le_of_dvd hnpos (Nat.dvd_of_mem_primeFactors h.1)).trans hnr)).1
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdle hdpos, ?_⟩, repeatedHigh_quotient Z n⟩
      exact (Nat.div_le_self _ _).trans hnr
  have hinj : Set.InjOn idx (Icc 1 R : Set ℕ) := by
    intro n _ m _ he
    have ha : singleHighPrimes Z n = singleHighPrimes Z m := congrArg Prod.fst he
    have hb : n / squarefreePart Z n = m / squarefreePart Z m := congrArg Prod.snd he
    calc
      n = squarefreePart Z n * (n / squarefreePart Z n) :=
        (Nat.mul_div_cancel' (squarefreePart_dvd Z n)).symm
      _ = squarefreePart Z m * (m / squarefreePart Z m) := by
        rw [hb, squarefreePart, ha, ← squarefreePart]
      _ = m := Nat.mul_div_cancel' (squarefreePart_dvd Z m)
  have hf : ∀ S ∈ A, 0 ≤ f S := by
    intro S hS
    apply prod_nonneg
    intro p hp
    have i := mem_powerset.mp (mem_filter.mp hS).1 hp
    exact div_nonneg (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_primeFactors i)).le
      (sub_pos.mpr (sieve_prime_lt_one s p i)).le
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  calc
    harmonicMoment R ≤ ∑ n ∈ Icc 1 R, f (idx n).1 * w (idx n).2 := by
      apply sum_le_sum
      intro n hn
      rw [power_decomposition Z n]
      apply mul_le_mul_of_nonneg_right _ (hw (idx n).2)
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have h := mem_filter.mp hp
      exact (hhigh p (Nat.prime_of_mem_primeFactors h.1) h.2.1
        ((Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors h.1)).trans
          (mem_Icc.mp hn).2)).2
    _ = ∑ z ∈ (Icc 1 R).image idx, f z.1 * w z.2 :=
      (sum_image (f := fun z : Finset ℕ × ℕ => f z.1 * w z.2) hinj).symm
    _ ≤ ∑ z ∈ A ×ˢ B, f z.1 * w z.2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
        exact himage n hn
      · intro z hz _
        exact mul_nonneg (hf z.1 (mem_product.mp hz).1) (hw z.2)
    _ = _ := by
      rw [sum_product, normalizer_eq_odds_sum, correctionMoment, sum_mul]
      apply sum_congr rfl
      intro S _
      change (∑ z ∈ B, f S * w z) = f S * ∑ z ∈ B, w z
      rw [mul_sum]

def localCorrection (Z R p : ℕ) : ℝ :=
  ∑ j ∈ (range (R+1)).filter (fun j => Z < p → j ≠ 1),
    (tripleDivisors (p^j) : ℝ) / ((p^j : ℕ) : ℝ)

private theorem primeFactors_subset_primesLE {n R : ℕ} (hn : 0 < n) (hnR : n ≤ R) :
    n.primeFactors ⊆ R.primesLE := by
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)).trans hnR,
    Nat.prime_of_mem_primeFactors hp⟩

private theorem local_weight_product {n R : ℕ} (hn : 0 < n) (hnR : n ≤ R) :
    (tripleDivisors n : ℝ)/n = ∏ p ∈ R.primesLE,
      (tripleDivisors (p^n.factorization p) : ℝ) / ((p^n.factorization p : ℕ) : ℝ) := by
  have hsub := primeFactors_subset_primesLE hn hnR
  have hnprod := Nat.prod_primeFactors_pow_factorization hn.ne'
  have hτ : tripleDivisors n = ∏ p ∈ n.primeFactors, tripleDivisors (p^n.factorization p) := by
    nth_rw 1 [hnprod]
    apply tripleDivisors_multiplicative.map_prod
    intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have hprod : (∏ p ∈ n.primeFactors,
      (tripleDivisors (p^n.factorization p) : ℝ) / ((p^n.factorization p : ℕ) : ℝ)) =
      ∏ p ∈ R.primesLE,
      (tripleDivisors (p^n.factorization p) : ℝ) / ((p^n.factorization p : ℕ) : ℝ) := by
    apply prod_subset hsub
    intro p _ hp
    rw [← Nat.support_factorization] at hp
    have hz := Finsupp.notMem_support_iff.mp hp
    rw [hz, pow_zero, tripleDivisors_multiplicative.1]
    norm_num
  rw [← hprod, prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hτ, ← hnprod]

/-- A finite Euler bound for the correction. A high prime has exponent zero
or at least two. The finite exponent parameter can be taken to the full
geometric series independently at each prime. -/
theorem correctionMoment_le_euler (Z R : ℕ) :
    correctionMoment Z R ≤ ∏ p ∈ R.primesLE, localCorrection Z R p := by
  let P := R.primesLE
  let B := (Icc 1 R).filter (repeatedHigh Z)
  let E : P → Finset ℕ := fun p => (range (R+1)).filter (fun j => Z < (p:ℕ) → j ≠ 1)
  let f : P → ℕ → ℝ := fun p j =>
    (tripleDivisors ((p:ℕ)^j) : ℝ) / ((((p:ℕ)^j : ℕ) : ℝ))
  let idx : ℕ → P → ℕ := fun n p => n.factorization p
  have hB : ∀ n ∈ B, 0 < n ∧ n ≤ R := fun n hn => mem_Icc.mp (mem_filter.mp hn).1
  have himage : ∀ n ∈ B, idx n ∈ Fintype.piFinset E := by
    intro n hn
    apply Fintype.mem_piFinset.mpr
    intro p
    have hp := (Nat.mem_primesLE.mp p.2).2
    have hexp : n.factorization p ≤ n := by
      rw [Nat.factorization_def n hp]
      exact Nat.multiplicity_le_self n
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hexp.trans (hB n hn).2)), ?_⟩
    intro hZ he
    change n.factorization (p:ℕ) = 1 at he
    have hmem : (p:ℕ) ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
      decide
    have hlarge := (mem_filter.mp hn).2 p hmem hZ
    rw [he] at hlarge
    omega
  have hinj : Set.InjOn idx (B : Set ℕ) := by
    intro m hm n hn h
    have hmp := primeFactors_subset_primesLE (hB m hm).1 (hB m hm).2
    have hnp := primeFactors_subset_primesLE (hB n hn).1 (hB n hn).2
    apply Nat.eq_of_factorization_eq (hB m hm).1.ne' (hB n hn).1.ne'
    intro p
    by_cases hp : p ∈ P
    · exact congrFun h ⟨p,hp⟩
    · have hmz : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (fun hpm => hp (hmp hpm))
      have hnz : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (fun hpn => hp (hnp hpn))
      rw [hmz, hnz]
  calc
    correctionMoment Z R = ∑ n ∈ B, ∏ p : P, f p (idx n p) := by
      apply sum_congr rfl
      intro n hn
      change (tripleDivisors n : ℝ)/n = ∏ p : P,
        (tripleDivisors ((p:ℕ)^n.factorization p) : ℝ) / (((p:ℕ)^n.factorization p : ℕ) : ℝ)
      rw [prod_coe_sort (s := P) (f := fun p : ℕ =>
        (tripleDivisors (p^n.factorization p) : ℝ) / ((p^n.factorization p : ℕ) : ℝ))]
      exact local_weight_product (hB n hn).1 (hB n hn).2
    _ = ∑ J ∈ B.image idx, ∏ p : P, f p (J p) :=
      (sum_image (f := fun J : P → ℕ => ∏ p : P, f p (J p)) hinj).symm
    _ ≤ ∑ J ∈ Fintype.piFinset E, ∏ p : P, f p (J p) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro J hJ
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hJ
        exact himage n hn
      · intro J _ _
        exact prod_nonneg (fun p _ => by dsimp [f]; positivity)
    _ = _ := by
      rw [← prod_univ_sum]
      change (∏ p : P, localCorrection Z R p) = _
      rw [prod_coe_sort]

theorem tripleDivisors_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    tripleDivisors (p^j) = (j+2).choose 2 := by
  have htwo (i : ℕ) : (ζ * ζ : ArithmeticFunction ℕ) (p^i) = i+1 := by
    rw [mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [zeta_apply_ne (pow_ne_zero _ hp.ne_zero), sum_const, card_range, smul_eq_mul, mul_one]
  rw [tripleDivisors, mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [htwo]
  simpa only [Nat.choose_one_right] using Nat.sum_range_add_choose j 1

private theorem one_sub_geometric_tail {t : ℝ} (ht₁ : t ≤ 1/2) :
    1/(1-t)^3 - 3*t ≤ 1+22*t^2 := by
  have hpos : 0 < (1-t)^3 := pow_pos (by linarith) _
  have hpoly := mul_nonneg (sq_nonneg t)
    (mul_nonneg (show 0 ≤ 1-2*t by linarith)
      (show 0 ≤ 16-26*t+11*t^2 by nlinarith only [ht₁, sq_nonneg t]))
  have hh : 1/(1-t)^3 ≤ 1+3*t+22*t^2 := (div_le_iff₀ hpos).2 (by nlinarith only [hpoly])
  linarith

/-- Exact geometric bound, with the first-power term removed at a high prime. -/
theorem localCorrection_le (Z R : ℕ) {p : ℕ} (hp : p.Prime) :
    localCorrection Z R p ≤
      if Z < p then 1+22*(1/(p:ℝ))^2 else 1/(1-1/(p:ℝ))^3 := by
  let t := 1/(p:ℝ)
  let A : ℕ → ℝ := fun j => ((j+2).choose 2 : ℝ) * t^j
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hnorm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht₀]; linarith
  have hS : Summable A := summable_choose_mul_geometric_of_norm_lt_one 2 hnorm
  have hT : (∑' j, A j) = 1/(1-t)^3 := tsum_choose_mul_geometric_of_norm_lt_one 2 hnorm
  have hn (j : ℕ) : 0 ≤ A j := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht₀ _)
  have hE : localCorrection Z R p =
      ∑ j ∈ (range (R+1)).filter (fun j => Z < p → j ≠ 1), A j := by
    unfold localCorrection
    apply sum_congr rfl
    intro j _
    rw [tripleDivisors_prime_pow hp, Nat.cast_pow]
    simp [A, t, div_eq_mul_inv]
  rw [hE]
  by_cases hpZ : Z < p
  · rw [ite_eq_left hpZ]
    let F := (range (R+1)).filter (fun j => Z < p → j ≠ 1)
    have hF : 1 ∉ F := by simp [F, hpZ]
    have hcost := hS.sum_le_tsum (insert 1 F) (fun j _ => hn j)
    rw [sum_insert hF, hT] at hcost
    have h1 : A 1 = 3*t := by norm_num [A]
    rw [h1] at hcost
    have hb : (∑ j ∈ F, A j) ≤ 1/(1-t)^3 - 3*t := by linarith
    exact hb.trans (one_sub_geometric_tail ht₁)
  · rw [ite_eq_right hpZ]
    rw [← hT]
    exact hS.sum_le_tsum _ (fun j _ => hn j)

/-- Explicit Euler correction for the finite harmonic compression. -/
theorem correctionMoment_le_square_tail (Z R : ℕ) :
    correctionMoment Z R ≤ ∏ p ∈ R.primesLE,
      if Z < p then 1+22*(1/(p:ℝ))^2 else 1/(1-1/(p:ℝ))^3 := by
  apply (correctionMoment_le_euler Z R).trans
  apply prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => by positivity)
  intro p hp
  exact localCorrection_le Z R (Nat.mem_primesLE.mp hp).2

private theorem sum_inverse_diff (Z : ℕ) {R : ℕ} (hZR : Z ≤ R) :
    (∑ p ∈ Ioc Z R, (1/((p:ℝ)-1)-1/(p:ℝ))) = 1/(Z:ℝ)-1/(R:ℝ) := by
  induction R, hZR using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hSet : Ioc Z (r+1) = insert (r+1) (Ioc Z r) := by
      ext i
      simp only [mem_insert, mem_Ioc]
      omega
    rw [hSet, sum_insert (by simp), ih]
    push_cast
    ring_nf

private theorem prime_square_tail_le (Z R : ℕ) (hZ : 1 ≤ Z) (hZR : Z ≤ R) :
    (∑ p ∈ R.primesLE.filter (fun p => Z < p), (1/(p:ℝ))^2) ≤ 1/(Z:ℝ) := by
  have hp (p : ℕ) (h : Z < p) : (1/(p:ℝ))^2 ≤ 1/((p:ℝ)-1)-1/(p:ℝ) := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    have hden : 0 < (p:ℝ)-1 := by linarith
    have hval : 1/((p:ℝ)-1)-1/(p:ℝ) = 1/(((p:ℝ)-1)*p) := by
      field_simp [ne_of_gt hden]
      ring
    rw [hval, div_pow, one_pow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc
    _ ≤ ∑ p ∈ R.primesLE.filter (fun p => Z < p), (1/((p:ℝ)-1)-1/(p:ℝ)) :=
      sum_le_sum fun p hp' => hp p (mem_filter.mp hp').2
    _ ≤ ∑ p ∈ Ioc Z R, (1/((p:ℝ)-1)-1/(p:ℝ)) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp'
        exact mem_Ioc.mpr ⟨(mem_filter.mp hp').2,
          (Nat.mem_primesLE.mp (mem_filter.mp hp').1).1⟩
      · intro p hp' _
        exact (sq_nonneg _).trans (hp p (mem_Ioc.mp hp').1)
    _ = 1/(Z:ℝ)-1/(R:ℝ) := sum_inverse_diff Z hZR
    _ ≤ _ := sub_le_self _ (by positivity)

def lowEuler (Z : ℕ) : ℝ := euler Z.primesLE (fun p => 1/(p:ℝ))

theorem lowEuler_pos (Z : ℕ) : 0 < lowEuler Z := by
  unfold lowEuler euler
  apply prod_pos
  intro p hp
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  exact sub_pos.mpr ((one_div_lt_one_div_of_lt (by norm_num) (by linarith : (1:ℝ)<p)).trans_eq
    (div_one 1))

/-- The full correction differs from the inverse cube of the small-prime
Euler product by a factor bounded by `exp (22/Z)`. -/
theorem correctionMoment_le_exp (Z R : ℕ) (hZ : 1 ≤ Z) (hZR : Z ≤ R) :
    correctionMoment Z R ≤ (1/(lowEuler Z)^3) * Real.exp (22/(Z:ℝ)) := by
  let H := R.primesLE.filter (fun p => Z < p)
  let f : ℕ → ℝ := fun p => if Z < p then 1+22*(1/(p:ℝ))^2 else 1/(1-1/(p:ℝ))^3
  have hHs : H ⊆ R.primesLE := filter_subset _ _
  have hLow : R.primesLE \ H = Z.primesLE := by
    ext p
    simp only [H, mem_sdiff, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨not_lt.mp (fun hz => h ⟨hp,hz⟩),hp.2⟩
    · rintro ⟨hp,h⟩
      exact ⟨⟨hp.trans hZR,h⟩, fun hj => (not_lt_of_ge hp) hj.2⟩
  have hHigh : (∏ p ∈ H, f p) = ∏ p ∈ H, (1+22*(1/(p:ℝ))^2) := by
    apply prod_congr rfl
    intro p hp
    exact ite_eq_left (mem_filter.mp hp).2
  have hL : (∏ p ∈ Z.primesLE, f p) = 1/(lowEuler Z)^3 := by
    unfold lowEuler euler
    rw [← prod_pow, one_div, ← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [ite_eq_right (not_lt.mpr (Nat.mem_primesLE.mp hp).1)]
    exact one_div _
  calc
    correctionMoment Z R ≤ ∏ p ∈ R.primesLE, f p := correctionMoment_le_square_tail Z R
    _ = (1/(lowEuler Z)^3) * ∏ p ∈ H, (1+22*(1/(p:ℝ))^2) := by
      rw [← prod_sdiff hHs, hLow, hL, hHigh]
    _ ≤ (1/(lowEuler Z)^3) * Real.exp (22/(Z:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (pow_nonneg (lowEuler_pos Z).le _))
      apply (Real.prod_one_add_le_exp_sum H (fun _ => by positivity)).trans
      apply Real.exp_le_exp.mpr
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (prime_square_tail_le Z R hZ hZR) (by norm_num)

/-- A distribution-free lower bound for the actual truncated Bernoulli mass.
For the three-color window this applies whenever the radius lies in the
common band and all removed marks lie above the radius. -/
theorem probability_ge_harmonic (s : BoundingSieve) {Z R : ℕ} (hZ : 1 ≤ Z) (hZR : Z ≤ R)
    (hhigh : ∀ p : ℕ, p.Prime → Z < p → p ≤ R →
      p ∈ s.prodPrimes.primeFactors ∧ (3 : ℝ) / p ≤ odds (fun p => s.nu p) p) :
    euler s.prodPrimes.primeFactors (fun p => s.nu p) * harmonicMoment R * (lowEuler Z)^3 /
        Real.exp (22/(Z:ℝ)) ≤
      probability s.prodPrimes.primeFactors (fun p => s.nu p)
        (fun A => (∏ p ∈ A, p) ≤ R) := by
  have hG := (normalizer_pos s (hZ.trans hZR)).le
  have hV : 0 ≤ euler s.prodPrimes.primeFactors (fun p => s.nu p) :=
    prod_nonneg fun p hp => (sub_pos.mpr (sieve_prime_lt_one s p hp)).le
  have h := (harmonicMoment_le_normalizer_mul_correction s Z R hhigh).trans
    (mul_le_mul_of_nonneg_left (correctionMoment_le_exp Z R hZ hZR) hG)
  rw [← euler_mul_normalizer_eq_probability]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ (euler s.prodPrimes.primeFactors (fun p => s.nu p) *
      (normalizer s R * ((1/(lowEuler Z)^3) * Real.exp (22/(Z:ℝ))))) * (lowEuler Z)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hV)
        (pow_nonneg (lowEuler_pos Z).le _)
    _ = _ := by
      field_simp [(lowEuler_pos Z).ne']

#print axioms harmonicMoment_le_normalizer_mul_correction
#print axioms correctionMoment_le_euler
#print axioms correctionMoment_le_square_tail
#print axioms probability_ge_harmonic

end
end Chen39PrimeQSelbergHarmonic
