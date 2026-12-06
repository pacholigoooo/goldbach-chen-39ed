import Chen39BothEndDebits
import ChenHighBandFinite
import Chen39PrimeQEarlyBandTransfer

/-! The genuine companion second moments and their exact short-divisor
values on the true-q carrier. -/

set_option autoImplicit false

namespace Chen39CompanionJ2Moment

open Finset ArithmeticFunction ChenSquareSample.BrunCut
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius Classical

noncomputable section

private def multiplyByLog (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log n * f n, by simp⟩

private theorem multiply_by_log_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    multiplyByLog f n = Real.log n * f n := rfl

private theorem product_log_rule (f g : ArithmeticFunction ℝ) :
    multiplyByLog (f*g) = multiplyByLog f*g+f*multiplyByLog g := by
  ext n
  simp only [multiply_by_log_apply,add_apply,ArithmeticFunction.mul_apply]
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨he,hN⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have h₁ : p.1 ≠ 0 := fun h => hN (by simpa only [h,zero_mul] using he.symm)
  have h₂ : p.2 ≠ 0 := fun h => hN (by simpa only [h,mul_zero] using he.symm)
  have hlog : Real.log (n:ℝ) = Real.log (p.1:ℝ) + Real.log (p.2:ℝ) := by
    rw [←he,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr h₁) (Nat.cast_ne_zero.mpr h₂)]
  rw [hlog]
  ring

private theorem multiply_by_log_zeta :
    multiplyByLog (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases hn : n=0 <;> simp [multiply_by_log_apply,ArithmeticFunction.zeta_apply,hn]

private theorem second_von_mangoldt_convolution :
    (μ : ArithmeticFunction ℝ) * multiplyByLog ArithmeticFunction.log =
      vonMangoldt*vonMangoldt+multiplyByLog vonMangoldt := by
  rw [← ArithmeticFunction.zeta_mul_vonMangoldt, product_log_rule, multiply_by_log_zeta, mul_add,
    ←mul_assoc (μ : ArithmeticFunction ℝ) ArithmeticFunction.log vonMangoldt,
    moebius_mul_log_eq_vonMangoldt,
    ←mul_assoc (μ : ArithmeticFunction ℝ) (ζ : ArithmeticFunction ℝ) (multiplyByLog vonMangoldt),
    coe_moebius_mul_coe_zeta,one_mul]

/-- The square of the ordinary logarithm Möbius-convolves to the exact
second von Mangoldt weight used in the project. -/
theorem all_divisors_eq_lambda_two (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)*Real.log ((n/d:ℕ):ℝ)^2) = lambdaTwo n := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) second_von_mangoldt_convolution
  change ((μ : ArithmeticFunction ℝ) * multiplyByLog ArithmeticFunction.log) n =
    (vonMangoldt*vonMangoldt+multiplyByLog vonMangoldt) n at h
  simp only [ArithmeticFunction.mul_apply,add_apply,
    multiply_by_log_apply,ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => (moebius a : ℝ) * (Real.log (b:ℝ)*Real.log (b:ℝ))),
    Nat.sum_divisorsAntidiagonal (fun a b => vonMangoldt a * vonMangoldt b)] at h
  simpa only [lambdaTwo,pow_two,mul_comm,add_comm] using h

/-- The usual normalized complete second logarithmic moment. -/
def j2 (m : ℕ) : ℝ := lambdaTwo m/Real.log (m:ℝ)^2

/-- The literal truncation on the same divisor expansion and same units. -/
def j2Short (w m : ℕ) : ℝ :=
  (∑ d ∈ m.divisors.filter (· ≤ w), (moebius d : ℝ)*Real.log ((m/d:ℕ):ℝ)^2)/
    Real.log (m:ℝ)^2

private theorem short_clean_divisors {w m : ℕ} (hw : 1 ≤ w) (hm : 0 < m) (hc : Clean w m) :
    m.divisors.filter (· ≤ w) = {1} := by
  ext d
  rw [mem_filter,Nat.mem_divisors,mem_singleton]
  constructor
  · rintro ⟨⟨hd,_⟩,hwD⟩
    by_contra hd₁
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd₁
    have hD0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    exact hc p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hD0 hpd).trans hwD,hp⟩) (hpd.trans hd)
  · rintro rfl
    exact ⟨⟨one_dvd _,hm.ne'⟩,hw⟩

theorem j2_short_of_clean {w m : ℕ} (hw : 1 ≤ w) (hm : 1 < m) (hc : Clean w m) :
    j2Short w m = 1 := by
  have hL : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast hm)
  rw [j2Short,short_clean_divisors hw (zero_lt_one.trans hm) hc,sum_singleton,moebius_apply_one]
  simp [hL.ne']

private theorem short_five_divisors {w u : ℕ} (hw : 5 ≤ w) (hu : 0 < u) (hc : Clean w u) :
    (5*u).divisors.filter (· ≤ w) = {1,5} := by
  ext d
  rw [mem_filter,Nat.mem_divisors,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨hd,_⟩,hwD⟩
    have hD0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hCo : d.Coprime u := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpu
      exact hc p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hD0 hpd).trans hwD,hp⟩) hpu
    exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hCo.dvd_of_dvd_mul_right hd)
  · rintro (rfl | rfl)
    · exact ⟨⟨one_dvd _,by omega⟩,by omega⟩
    · exact ⟨⟨dvd_mul_right 5 u,by omega⟩,hw⟩

/-- Exact truncated five branch, before paying any long-divisor terms. -/
theorem j2_short_of_forced_five {w u : ℕ} (hw : 5 ≤ w) (hu : 0 < u) (hc : Clean w u) :
    j2Short w (5*u) =
      (Real.log (5*u:ℕ)^2-Real.log (u:ℝ)^2)/Real.log (5*u:ℕ)^2 := by
  have hQ : (5*u)/5=u := by omega
  rw [j2Short,short_five_divisors hw hu hc,sum_pair (by decide : (1:ℕ)≠5),moebius_apply_one,
    moebius_apply_prime (by decide : Nat.Prime 5),hQ,Nat.div_one]
  push_cast
  ring

open private Chen39BothEndDebits.lambda_two_eq from Chen39BothEndDebits
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve

theorem j2_nonneg (m : ℕ) : 0 ≤ j2 m :=
  div_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg m) (sq_nonneg _)

theorem j2_le_one {m : ℕ} (hm : 1 < m) (hs : Squarefree m) : j2 m≤1 := by
  have h : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast hm)
  apply (div_le_iff₀ (sq_pos_of_pos h)).mpr
  rw [one_mul,←Chen39BothEndDebits.lambda_two_eq]
  exact ChenHighBandFinite.squarefree_lambdaTwo_le_log_sq hs le_rfl

theorem j2_pos_implies_two {m : ℕ} (hs : Squarefree m) (h : 0 < j2 m) :
    m.primeFactorsList.length≤2 := by
  apply Chen39SymmetricSquareSieve.lambdaTwo_support hs
  by_contra! hNon
  exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hNon (sq_nonneg _))

theorem j2_of_forced_five {q : ℕ} (hq : 2 < q) (h5 : 5∣q+8) (hs : Squarefree (q+8)) :
    j2 (q+8) = (2*Real.log 5*vonMangoldt ((q+8)/5))/Real.log (q+8:ℕ)^2 := by
  rw [j2,←Chen39BothEndDebits.lambda_two_eq,
    ChenForcedFiveLambdaTwo.lambdaTwo_right_of_forced_five hq h5 hs]

/-- The fixed-five short weight is an upper surrogate with an exact deficit.
On a prime quotient the unnormalized deficit is precisely log(5)^2.
On a composite quotient the entire complete weight disappears. -/
theorem forced_five_exact_deficit {w q : ℕ} (hw : 5≤w) (hq : 2<q)
    (h5 : 5∣q+8) (hs : Squarefree (q+8)) (hc : Clean w ((q+8)/5)) :
    let u := (q+8)/5
    j2Short w (q+8) - j2 (q+8) =
      ((Real.log 5)^2 + 2*Real.log 5*(Real.log (u:ℝ)-vonMangoldt u))/Real.log (q+8:ℕ)^2 := by
  intro u
  have he : 5*u=q+8 := Nat.mul_div_cancel' h5
  have hu : 0 < u := by dsimp only [u]; omega
  have hLog : Real.log (q+8:ℕ) = Real.log 5 + Real.log (u:ℝ) := by
    rw [←he,Nat.cast_mul,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hu.ne')]
    norm_num
  have hShort := j2_short_of_forced_five hw hu hc
  rw [he] at hShort
  rw [hShort,j2_of_forced_five hq h5 hs,←sub_div]
  congr 1
  rw [hLog]
  ring

theorem forced_five_short_dominates {w q : ℕ} (hw : 5≤w) (hq : 2<q)
    (h5 : 5∣q+8) (hs : Squarefree (q+8)) (hc : Clean w ((q+8)/5)) :
    j2 (q+8) ≤ j2Short w (q+8) := by
  apply sub_nonneg.mp
  rw [forced_five_exact_deficit hw hq h5 hs hc]
  apply div_nonneg _ (sq_nonneg _)
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (sub_nonneg.mpr vonMangoldt_le_log))

end

end Chen39CompanionJ2Moment

#print axioms Chen39CompanionJ2Moment.all_divisors_eq_lambda_two
#print axioms Chen39CompanionJ2Moment.j2_short_of_clean
#print axioms Chen39CompanionJ2Moment.forced_five_exact_deficit

