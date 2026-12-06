import Chen39SymmetricSquareSieve

/-!
# Support and pointwise cost of the small positive cofactor labels

The four original forms stay clean. Each of the two additional forms
has at most one prime factor at the cutoff on the nonzero support.
-/

namespace Chen39SmallCofactorSupport

open Finset ArithmeticFunction
open ChenSquareSample.BrunCut Chen39SymmetricSquareSieve
open scoped Classical
noncomputable section

open private Chen39SymmetricSquareSieve.lambda_prime_of_squarefree
  Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_support
  Chen39SymmetricSquareSieve.lambdaTwo_upper Chen39SymmetricSquareSieve.log_mono_nat from
  Chen39SymmetricSquareSieve

def survivesLabels (n w r s q : ℕ) : Prop :=
  q ≤ n ∧ r ∣ q + 6 ∧ s ∣ q + 8 ∧
    ∀ ℓ ∈ w.primesLE, 7 < ℓ → ¬ ℓ ∣ r * s →
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ q + 8 ∧
        ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2

def cofactorLog (n s : ℕ) : ℝ :=
  if s = 1 then Real.log ((n + 8 : ℕ) : ℝ) else Real.log (s : ℝ)

theorem cofactorLog_nonneg (n s : ℕ) : 0 ≤ cofactorLog n s := by
  unfold cofactorLog
  split_ifs <;> exact Real.log_natCast_nonneg _

/-- The squarefree semiprime has exactly two ordered prime-factor
    contributions to the Mangoldt convolution. -/
theorem lambdaTwo_mul_distinct_primes {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hSF : Squarefree (p * r)) :
    lambdaTwo (p * r) = 2 * Real.log (p : ℝ) * Real.log (r : ℝ) := by
  have hne : p ≠ r := by
    intro he
    subst r
    exact hp.ne_one (hSF p (dvd_refl _ ) |> Nat.isUnit_iff.mp)
  have hpr : p * r ≠ 0 := (Nat.mul_pos hp.pos hr.pos).ne'
  have hvm : vonMangoldt (p * r) = 0 := by
    apply le_antisymm (le_of_not_gt ?_) vonMangoldt_nonneg
    exact fun h => Nat.not_prime_mul hp.ne_one hr.ne_one
      (Chen39SymmetricSquareSieve.lambda_prime_of_squarefree hSF h)
  have hpD : p ∈ (p * r).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_right p r, hpr⟩
  have hrD : r ∈ (p * r).divisors := Nat.mem_divisors.mpr ⟨dvd_mul_left r p, hpr⟩
  have hSub : ({p, r} : Finset ℕ) ⊆ (p * r).divisors := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hpD
    · exact (mem_singleton.mp ha).symm ▸ hrD
  have hSum :
      (∑ a ∈ ({p, r} : Finset ℕ), vonMangoldt a * vonMangoldt (p * r / a)) =
        ∑ a ∈ (p * r).divisors, vonMangoldt a * vonMangoldt (p * r / a) := by
    apply sum_subset hSub
    intro a ha hnot
    have had := (Nat.mem_divisors.mp ha).1
    have hv : vonMangoldt a = 0 := by
      apply le_antisymm (le_of_not_gt ?_) vonMangoldt_nonneg
      intro hv
      have hpa := Chen39SymmetricSquareSieve.lambda_prime_of_squarefree
        (hSF.squarefree_of_dvd had) hv
      apply hnot
      rcases hpa.dvd_mul.mp had with h | h
      · exact mem_insert.mpr (Or.inl ((Nat.dvd_prime hp).mp h |>.resolve_left hpa.ne_one))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
          ((Nat.dvd_prime hr).mp h |>.resolve_left hpa.ne_one)))
    rw [hv, zero_mul]
  rw [lambdaTwo, hvm, zero_mul, zero_add, ← hSum, sum_insert
    (show p ∉ ({r} : Finset ℕ) by simpa only [mem_singleton] using hne), sum_singleton]
  have hpdiv : p * r / p = r := by rw [Nat.mul_comm, Nat.mul_div_cancel r hp.pos]
  have hrdiv : p * r / r = p := Nat.mul_div_cancel p hr.pos
  rw [hpdiv, hrdiv, vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hr]
  ring

theorem two_factors_at_prime {t r : ℕ} (ht : 0 < t) (hTwo : t.primeFactorsList.length = 2)
    (hr : r.Prime) (hd : r ∣ t) :
    ∃ P : ℕ, P.Prime ∧ t = r * P := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hTwo
  have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
  have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hab]; simp)
  have ht' : a * b = t := by
    simpa only [hab, List.prod_cons, List.prod_nil, mul_one] using Nat.prod_primeFactorsList ht.ne'
  rw [← ht'] at hd
  rcases hr.dvd_mul.mp hd with h | h
  · have her := ((Nat.dvd_prime ha).mp h).resolve_left hr.ne_one
    exact ⟨b, hb, by rw [← ht', her]⟩
  · have her := ((Nat.dvd_prime hb).mp h).resolve_left hr.ne_one
    exact ⟨a, ha, by rw [← ht', her, Nat.mul_comm]⟩

/-- If the product exceeds the square of the cutoff, the prime complementary
    to a labelled small prime exceeds the cutoff. -/
theorem large_cofactor_of_small_prime {t w r : ℕ} (hSize : w ^ 2 < t)
    (hTwo : t.primeFactorsList.length = 2) (hr : r.Prime) (hrw : r ≤ w) (hd : r ∣ t) :
    ∃ P : ℕ, P.Prime ∧ t = r * P ∧ w < P := by
  obtain ⟨P, hP, hProd⟩ := two_factors_at_prime ((Nat.zero_le _).trans_lt hSize) hTwo hr hd
  refine ⟨P, hP, hProd, ?_⟩
  by_contra! hSmall
  apply hSize.not_ge
  rw [hProd, pow_two]
  exact Nat.mul_le_mul hrw hSmall

private theorem clean_except_prime {t w r P : ℕ} (hProd : t = r * P)
    (hP : P.Prime) (hLarge : w < P) :
    ∀ ℓ ∈ w.primesLE, ¬ ℓ ∣ r → ¬ ℓ ∣ t := by
  intro ℓ hℓ hNo hD
  obtain ⟨hℓw, hℓp⟩ := Nat.mem_primesLE.mp hℓ
  rw [hProd] at hD
  have hPdiv := (hℓp.dvd_mul.mp hD).resolve_left hNo
  exact hLarge.not_ge (((Nat.dvd_prime hP).mp hPdiv).resolve_left hℓp.ne_one ▸ hℓw)

/-- Positive weight and a least factor within the cutoff force a prime
    complementary factor above it. -/
theorem lambdaTwo_minFac_label {n w : ℕ} (hSize : w ^ 2 < n)
    (hN : 1 < n) (hSF : Squarefree n) (hW : 0 < lambdaTwo n) (hSmall : n.minFac ≤ w) :
    ∃ P : ℕ, P.Prime ∧ n = n.minFac * P ∧ w < P := by
  have hf : n.primeFactorsList.length ≤ 2 := Chen39SymmetricSquareSieve.lambdaTwo_support hSF hW
  have hlo : 0 < n.primeFactorsList.length := by
    rw [← cardFactors_apply]
    exact cardFactors_pos_iff_one_lt.mpr hN
  have hr := Nat.minFac_prime (by omega : n ≠ 1)
  have hlen : n.primeFactorsList.length = 2 := by
    by_contra h
    have hOne : n.primeFactorsList.length = 1 := by omega
    have hnP : n.Prime := cardFactors_eq_one_iff_prime.mp (by rwa [cardFactors_apply])
    have hnLe : n ≤ w := by simpa only [hnP.minFac_eq] using hSmall
    have hww : w ≤ w ^ 2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by omega : 0 < n) hnLe)
    exact hSize.not_ge (hnLe.trans hww)
  exact large_cofactor_of_small_prime hSize hlen hr hSmall (Nat.minFac_dvd n)

/-- On the positive support of the second weight, either it is clean at the
    cutoff and carries label one, or its only small prime carries the label. -/
theorem eighth_form_label {n q w : ℕ} (hq : q ≤ n) (hSize : w ^ 2 < q + 8)
    (hSF : Squarefree (q + 8)) (hW : 0 < lambdaTwo (q + 8)) :
    ∃ s ∈ insert 1 w.primesLE, s ∣ q + 8 ∧
      (∀ ℓ ∈ w.primesLE, ¬ ℓ ∣ s → ¬ ℓ ∣ q + 8) ∧
      lambdaTwo (q + 8) ≤ 2 * Real.log ((n + 8 : ℕ) : ℝ) * cofactorLog n s := by
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  by_cases hs : (q + 8).minFac ≤ w
  · let s := (q + 8).minFac
    have hsP : s.Prime := Nat.minFac_prime (by omega)
    have hsD : s ∣ q + 8 := Nat.minFac_dvd _
    obtain ⟨P, hP, hProd, hLarge⟩ := lambdaTwo_minFac_label hSize (by omega) hSF hW hs
    refine ⟨s, mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hs, hsP⟩), hsD,
      clean_except_prime hProd hP hLarge, ?_⟩
    have hPBound : P ≤ n + 8 := (Nat.le_of_dvd (by omega : 0 < q + 8)
      ⟨s, hProd.trans (Nat.mul_comm s P)⟩).trans (by omega)
    have hlog := Chen39SymmetricSquareSieve.log_mono_nat hPBound
    have hEqu := lambdaTwo_mul_distinct_primes hsP hP (hProd ▸ hSF)
    rw [show lambdaTwo (q + 8) = lambdaTwo (s * P) from congrArg _ hProd, hEqu,
      cofactorLog, ite_eq_right hsP.ne_one]
    calc
      _ ≤ (2 * Real.log (s : ℝ)) * L := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by unfold L; ring
  · refine ⟨1, mem_insert_self _ _, one_dvd _, ?_, ?_⟩
    · intro ℓ hℓ _ hD
      have hℓp := Nat.prime_of_mem_primesLE hℓ
      exact hs ((Nat.minFac_le_of_dvd hℓp.two_le hD).trans (Nat.mem_primesLE.mp hℓ).1)
    · calc
        _ ≤ 2 * L ^ 2 := Chen39SymmetricSquareSieve.lambdaTwo_upper (by omega : q + 8 ≤ n + 8)
        _ = _ := by rw [cofactorLog, ite_eq_left rfl]; unfold L; ring

private theorem labels_coprime {q r s : ℕ} (hMod : q % 6 = 5) (hr : r.Prime)
    (hrD : r ∣ q + 6) (hsD : s ∣ q + 8) : r.Coprime s := by
  apply hr.coprime_iff_not_dvd.mpr
  intro hrs
  have hTwo : r ∣ 2 := by
    simpa only [show q + 8 - (q + 6) = 2 by omega] using Nat.dvd_sub (hrs.trans hsD) hrD
  have he : r = 2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hTwo |>.resolve_left hr.ne_one
  rw [he] at hrD
  omega

/-- A genuine pair of original Chen anchors with a small factor of the sixth
    form lies on a labelled six-root row whenever the other weight is nonzero. -/
theorem small_cofactor_pointwise {n w Y q : ℕ} (hqn : q ≤ n) (hY : Y ≤ w)
    (hMod : q % 6 = 5) (hSize : w ^ 2 < q + 6)
    (hAnchor : Clean w (n - q) ∧ Clean w (n - q + 2) ∧ Clean w q ∧ Clean w (q + 2))
    (hSixSF : Squarefree (q + 6)) (hEightSF : Squarefree (q + 8))
    (hSixTwo : (q + 6).primeFactorsList.length = 2) (hSmall : (q + 6).minFac ≤ Y) :
    lambdaTwo (q + 8) = 0 ∨
      ∃ r ∈ Y.primesLE, ∃ s ∈ insert 1 w.primesLE,
        r.Coprime s ∧ survivesLabels n w r s q ∧
          lambdaTwo (q + 6) * lambdaTwo (q + 8) ≤
            4 * Real.log ((n + 8 : ℕ) : ℝ)^2 * Real.log (r : ℝ) * cofactorLog n s := by
  by_cases hZero : lambdaTwo (q + 8) = 0
  · exact Or.inl hZero
  right
  let r := (q + 6).minFac
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrD : r ∣ q + 6 := Nat.minFac_dvd _
  have hrw : r ≤ w := hSmall.trans hY
  obtain ⟨P, hP, hProd, hLarge⟩ := large_cofactor_of_small_prime hSize hSixTwo hr hrw hrD
  have hSizeEight : w ^ 2 < q + 8 := by omega
  have hEightPos : 0 < lambdaTwo (q + 8) := lt_of_le_of_ne
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (Ne.symm hZero)
  obtain ⟨s, hsMem, hsD, hEightClean, hsBound⟩ := eighth_form_label hqn hSizeEight hEightSF hEightPos
  have hSixClean := clean_except_prime hProd hP hLarge
  refine ⟨r, Nat.mem_primesLE.mpr ⟨hSmall, hr⟩, s, hsMem, labels_coprime hMod hr hrD hsD, ?_, ?_⟩
  · refine ⟨hqn, hrD, hsD, fun ℓ hℓ _ hNot => ?_⟩
    have hrNo : ¬ ℓ ∣ r := fun hd => hNot (dvd_mul_of_dvd_left hd s)
    have hsNo : ¬ ℓ ∣ s := fun hd => hNot (dvd_mul_of_dvd_right hd r)
    exact ⟨hAnchor.2.2.1 ℓ hℓ, hAnchor.2.2.2 ℓ hℓ, hSixClean ℓ hℓ hrNo,
      hEightClean ℓ hℓ hsNo, hAnchor.1 ℓ hℓ, hAnchor.2.1 ℓ hℓ⟩
  · have hPBound : P ≤ n + 8 := (Nat.le_of_dvd (by omega : 0 < q + 6)
      ⟨r, hProd.trans (Nat.mul_comm r P)⟩).trans (by omega)
    have hlog := Chen39SymmetricSquareSieve.log_mono_nat hPBound
    have hEqu := lambdaTwo_mul_distinct_primes hr hP (hProd ▸ hSixSF)
    have hrBound : lambdaTwo (q + 6) ≤ 2 * Real.log (r : ℝ) * L := by
      rw [show lambdaTwo (q + 6) = lambdaTwo (r * P) from congrArg _ hProd, hEqu]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul hrBound hsBound hEightPos.le (by positivity)).trans_eq (by unfold L; ring)

#print axioms lambdaTwo_mul_distinct_primes
#print axioms large_cofactor_of_small_prime
#print axioms lambdaTwo_minFac_label
#print axioms eighth_form_label
#print axioms small_cofactor_pointwise

end
end Chen39SmallCofactorSupport
