import Chen39SymmetricSquareSieve
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Chen39MobiusLogMoments

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.zeta ArithmeticFunction.Moebius
open private Chen39SymmetricSquareSieve.lambdaTwo_support
  Chen39SymmetricSquareSieve.lambdaTwo_nonneg from Chen39SymmetricSquareSieve
noncomputable section

def raw (k n : ℕ) :=
  ∑ d ∈ n.divisors, (moebius d:ℝ)*Real.log ((n/d:ℕ):ℝ)^k

def moment (k n : ℕ) := raw k n / Real.log (n:ℝ)^k

private def logTimes (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log (n:ℝ)*f n,by simp⟩

private theorem logTimes_mul (f g : ArithmeticFunction ℝ) :
    logTimes (f*g)=logTimes f*g+f*logTimes g := by
  ext n
  change Real.log (n:ℝ)*(f*g) n=(logTimes f*g) n+(f*logTimes g) n
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,
    mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ h
  obtain ⟨hab,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*b=n at hab
  have ha : a≠0 := fun h => hn (by simpa [h] using hab.symm)
  have hb : b≠0 := fun h => hn (by simpa [h] using hab.symm)
  change Real.log (n:ℝ)*(f a*g b) = (Real.log a*f a)*g b+f a*(Real.log b*g b)
  rw [←hab,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring

private theorem logTimes_zeta : logTimes (ζ : ArithmeticFunction ℝ)=ArithmeticFunction.log := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  change Real.log (n:ℝ)*(ζ n:ℝ)=Real.log n
  simp [zeta_apply_ne hn]

/-- Selberg's second logarithmic divisor sum in the convention used by
the physical two-almost-prime weights. -/
theorem raw_two (n : ℕ) : raw 2 n = Chen39SymmetricSquareSieve.lambdaTwo n := by
  have h := logTimes_mul vonMangoldt (ζ : ArithmeticFunction ℝ)
  rw [vonMangoldt_mul_zeta,logTimes_zeta] at h
  have h' := congrArg (fun f : ArithmeticFunction ℝ => f*(μ : ArithmeticFunction ℝ)) h
  simp only [add_mul,mul_assoc,coe_zeta_mul_coe_moebius,mul_one,log_mul_moebius_eq_vonMangoldt] at h'
  have H := congrArg (fun f : ArithmeticFunction ℝ => f n) h'
  rw [mul_comm (logTimes ArithmeticFunction.log)] at H
  change ((μ : ArithmeticFunction ℝ)*(logTimes ArithmeticFunction.log)) n =
    logTimes vonMangoldt n + (vonMangoldt*vonMangoldt) n at H
  change (∑ x ∈ n.divisorsAntidiagonal,(moebius x.1:ℝ)*(Real.log x.2*Real.log x.2)) =
    Real.log n*vonMangoldt n + ∑ x ∈ n.divisorsAntidiagonal,vonMangoldt x.1*vonMangoldt x.2 at H
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a:ℝ)*(Real.log b*Real.log b)),
      Nat.sum_divisorsAntidiagonal (fun a b => vonMangoldt a*vonMangoldt b)] at H
  simpa only [raw,Chen39SymmetricSquareSieve.lambdaTwo,pow_two,mul_comm (Real.log (n:ℝ))] using H

private theorem four_divisors {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    (p*r).divisors = {1,p,r,p*r} := by
  ext d
  rw [Nat.mem_divisors,and_iff_left (mul_ne_zero hp.ne_zero hr.ne_zero)]
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rcases (Nat.dvd_prime hp).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime hr).mp hb with rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl) <;> simp

theorem prime_moment {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k≠0) :
    moment k p=1 := by
  have hlog := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  rw [moment,raw,hp.sum_divisors]
  simp [hp.ne_zero,hk,pow_ne_zero k hlog.ne']

private theorem two_raw {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p≠r)
    {k : ℕ} (hk : k≠0) :
    raw k (p*r)=(Real.log p+Real.log r)^k-(Real.log p)^k-(Real.log r)^k := by
  have hrp : r<p*r := by nlinarith [hp.two_le,hr.pos]
  have hpr : p<p*r := by nlinarith [hr.two_le,hp.pos]
  have h₁ : 1<p*r := by omega
  rw [raw,four_divisors hp hr]
  simp [sum_insert, hp.ne_one.symm,hr.ne_one.symm,h₁.ne,hne,hpr.ne,hrp.ne,
    moebius_apply_prime hp,moebius_apply_prime hr,Nat.mul_div_cancel_left _ hp.pos,
    Nat.mul_div_cancel _ hr.pos,hk,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hr.ne_zero)]
  ring

theorem semiprime_cancel {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p≠r) :
    3*moment 2 (p*r) - 2*moment 3 (p*r)=0 := by
  let L := Real.log (p:ℝ)+Real.log (r:ℝ)
  have hL : L≠0 := (add_pos (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt))
    (Real.log_pos (Nat.one_lt_cast.mpr hr.one_lt))).ne'
  rw [moment,moment,two_raw hp hr hne (by decide),two_raw hp hr hne (by decide),
    Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hr.ne_zero)]
  dsimp [L] at hL
  field_simp
  ring

def detector (m : ℕ) := moment 2 m*(3*moment 2 m-2*moment 3 m)

/-- The same-point quadratic/cubic logarithmic divisor moments detect
a genuine prime exactly on every squarefree integer greater than one. -/
theorem detector_exact {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    detector m = if m.Prime then 1 else 0 := by
  by_cases hp : m.Prime
  · rw [ite_eq_left hp,detector,prime_moment hp (by decide),prime_moment hp (by decide)]
    norm_num
  rw [ite_eq_right hp,detector]
  by_cases hz : Chen39SymmetricSquareSieve.lambdaTwo m=0
  · simp [moment,raw_two,hz]
  have hU := Chen39SymmetricSquareSieve.lambdaTwo_support hs
    ((Chen39SymmetricSquareSieve.lambdaTwo_nonneg m).lt_of_ne (fun h => hz h.symm))
  have hpos : 0 < m.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hm
  have hnot : m.primeFactorsList.length≠1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
  obtain ⟨p,r,hl⟩ := List.length_eq_two.mp (show m.primeFactorsList.length=2 by omega)
  have hprod := Nat.prod_primeFactorsList hs.ne_zero
  rw [hl] at hprod
  simp only [List.prod_cons,List.prod_nil,mul_one] at hprod
  have hp' := Nat.prime_of_mem_primeFactorsList (n:=m) (p:=p) (by simp [hl])
  have hr' := Nat.prime_of_mem_primeFactorsList (n:=m) (p:=r) (by simp [hl])
  subst m
  have hc := Nat.coprime_of_squarefree_mul hs
  have hne : p≠r := by
    rintro rfl
    exact hp'.ne_one (by simpa only [Nat.Coprime,Nat.gcd_self] using hc)
  rw [semiprime_cancel hp' hr' hne,mul_zero]

#print axioms raw_two
#print axioms semiprime_cancel
#print axioms detector_exact

end
end Chen39MobiusLogMoments
