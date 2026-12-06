import Chen39ActualSecondMoment
import GapSixNecessary

namespace Chen39PositiveMomentDetector

open Finset Sol39Chen Chen39MobiusLogMoments Chen39PhysicalLogMoment
open private Chen39ActualSecondMoment.two_value from Chen39ActualSecondMoment
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve
open scoped Classical
noncomputable section

private theorem pair_of_length {m : ℕ} (hs : Squarefree m) (h : m.primeFactorsList.length=2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ m=r*s := by
  obtain ⟨r,s,hh⟩ := List.length_eq_two.mp h
  have H := Nat.prod_primeFactorsList hs.ne_zero
  rw [hh] at H
  simp only [List.prod_cons,List.prod_nil,mul_one] at H
  have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n:=m) (p:=r) (by simp [hh])
  have hS : s.Prime := Nat.prime_of_mem_primeFactorsList (n:=m) (p:=s) (by simp [hh])
  have hc := Nat.coprime_of_squarefree_mul (H ▸ hs : Squarefree (r*s))
  refine ⟨r,s,hr,hS,?_,H.symm⟩
  rintro rfl
  exact hr.ne_one (by simpa only [Nat.Coprime,Nat.gcd_self] using hc)

theorem moment_nonneg (m : ℕ) : 0 ≤ moment 2 m := by
  rw [moment,raw_two]
  exact div_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg m) (sq_nonneg _)

private theorem pair_range {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hd : r≠s) :
    Real.log 2/Real.log ((r*s:ℕ):ℝ) ≤ moment 2 (r*s) ∧ moment 2 (r*s)≤1/2 := by
  have hr₀ := Real.log_pos (Nat.one_lt_cast.mpr hr.one_lt)
  have hs₀ := Real.log_pos (Nat.one_lt_cast.mpr hs.one_lt)
  have h₂r := Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr hr.two_le)
  have h₂s := Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr hs.two_le)
  rw [Chen39ActualSecondMoment.two_value hr hs hd]
  simp only [weight,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne_zero)
    (Nat.cast_ne_zero.mpr hs.ne_zero)]
  have H := add_pos hr₀ hs₀
  constructor
  · apply (div_le_div_iff₀ H (sq_pos_of_pos H)).mpr
    have ht : Real.log 2*(Real.log r+Real.log s)≤2*(Real.log r*Real.log s) := by
      nlinarith only [mul_le_mul_of_nonneg_right h₂r hs₀.le,mul_le_mul_of_nonneg_left h₂s hr₀.le]
    nlinarith only [mul_le_mul_of_nonneg_right ht H.le]
  · apply (div_le_iff₀ (sq_pos_of_pos H)).mpr
    nlinarith only [sq_nonneg (Real.log r-Real.log s)]

theorem moment_support {m : ℕ} (hs : Squarefree m) (ht : 0 < moment 2 m) :
    m.primeFactorsList.length≤2 := by
  apply Chen39SymmetricSquareSieve.lambdaTwo_support hs
  rw [moment,raw_two] at ht
  by_contra! hh
  exact ht.not_ge (div_nonpos_of_nonpos_of_nonneg hh (sq_nonneg _))

theorem composite_half {m : ℕ} (hm : 1 < m) (hs : Squarefree m) (hp : ¬m.Prime) :
    moment 2 m ≤ 1/2 := by
  rcases (moment_nonneg m).eq_or_lt with hz|ht
  · rw [←hz]
    norm_num
  have hu := moment_support hs ht
  have hl : 0 < m.primeFactorsList.length := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
  have hn : m.primeFactorsList.length≠1 := fun h => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  obtain ⟨r,s,hr,hS,hrS,he⟩ := pair_of_length hs (by omega)
  rw [he]
  exact (pair_range hr hS hrS).2

theorem moment_le_one {m : ℕ} (hm : 1 < m) (hs : Squarefree m) : moment 2 m≤1 := by
  by_cases hp : m.Prime
  · exact (prime_moment hp (by decide)).le
  · exact (composite_half hm hs hp).trans (by norm_num)

def floorMass (N : ℕ) : ℝ := Real.log 2/(1+Real.log N)

theorem true_lower {m N : ℕ} (hm : 1 < m) (hN : m≤N) (hs : Squarefree m)
    (hΩ : m.primeFactorsList.length≤2) : floorMass N ≤ moment 2 m := by
  have hx := Real.log_pos (Nat.one_lt_cast.mpr hm)
  have hmono := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < m)) (Nat.cast_le.mpr hN)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (Nat.cast_le.mpr (show 2 ≤ m by omega))
  have hxN : 0<1+Real.log N := by linarith only [hx,hmono]
  by_cases hp : m.Prime
  · rw [prime_moment hp (by decide)]
    exact (div_le_one hxN).mpr (by linarith only [h₂,hmono])
  have hl : 0 < m.primeFactorsList.length := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hm
  have hn : m.primeFactorsList.length≠1 := fun h => hp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
  obtain ⟨r,s,hr,hS,hrs,he⟩ := pair_of_length hs (by omega)
  calc floorMass N ≤ Real.log 2/Real.log m := div_le_div_of_nonneg_left
          (Real.log_natCast_nonneg 2) hx (by linarith only [hmono])
    _ ≤ _ := he ▸ (pair_range hr hS hrs).1

/-- The square of the normalized degree-two Chebyshev polynomial on [0,1/2].
Its value at one is one. Its leakage on this interval is at most 1/289. -/
def boost (x : ℝ) : ℝ := (2*(4*x-1)^2-1)^2/289

theorem boost_nonneg (x : ℝ) : 0 ≤ boost x := div_nonneg (sq_nonneg _) (by norm_num)

theorem boost_composite {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : boost x ≤ 1/289 := by
  have ha : 0 ≤ 4*x := by linarith
  have hb : 0 ≤ 2-4*x := by linarith
  have hw : (4*x-1)^2 ≤ 1 := by nlinarith only [mul_nonneg ha hb]
  have hc : 0 ≤ 2*(4*x-1)^2 := by positivity
  have hd : 0 ≤ 2-2*(4*x-1)^2 := by linarith only [hw]
  unfold boost
  nlinarith only [mul_nonneg hc hd]

/-- The two companion moments enforce the P₂ conditions on the same point.
The fixed factor five, when present, stays inside the last argument. -/
def score (k q : ℕ) : ℝ := boost (moment 2 (q+6))^k*moment 2 (q+2)*moment 2 (q+8)

theorem score_nonneg (k q : ℕ) : 0 ≤ score k q :=
  mul_nonneg (mul_nonneg (pow_nonneg (boost_nonneg _) k) (moment_nonneg _)) (moment_nonneg _)

def live (q : ℕ) : Prop := (q+6).Prime ∧ (q+2).primeFactorsList.length≤2 ∧
  (q+8).primeFactorsList.length≤2

theorem score_leak {q : ℕ} (k : ℕ) (ht : Squarefree (q+6)) (hv : Squarefree (q+2))
    (hu : Squarefree (q+8)) (hf : ¬live q) : score k q ≤ (1/289:ℝ)^k := by
  have hv' := moment_le_one (by omega : 1<q+2) hv
  have hu' := moment_le_one (by omega : 1<q+8) hu
  by_cases hp : (q+6).Prime
  · have hz : moment 2 (q+2)=0 ∨ moment 2 (q+8)=0 := by
      by_contra! H
      exact hf ⟨hp,moment_support hv ((moment_nonneg _).lt_of_ne (Ne.symm H.1)),
        moment_support hu ((moment_nonneg _).lt_of_ne (Ne.symm H.2))⟩
    rcases hz with h|h <;> simp only [score,h,mul_zero,zero_mul] <;> positivity
  · have hT := boost_composite (moment_nonneg _) (composite_half (by omega : 1<q+6) ht hp)
    calc _ ≤ (1/289:ℝ)^k*1*1 := mul_le_mul (mul_le_mul
            (pow_le_pow_left₀ (boost_nonneg _) hT k) hv' (moment_nonneg _) (by positivity)) hu'
            (moment_nonneg _) (by positivity)
      _ = _ := by ring

theorem score_true {q N : ℕ} (k : ℕ) (hN : q+8≤N)
    (hv : Squarefree (q+2)) (hu : Squarefree (q+8)) (h : live q) :
    (floorMass N)^2 ≤ score k q := by
  obtain ⟨hp,hv',hu'⟩ := h
  rw [score,prime_moment hp (by decide),show boost 1=1 by norm_num [boost],one_pow,one_mul,pow_two]
  have hL : 0≤floorMass N := div_nonneg (Real.log_natCast_nonneg 2)
    (by linarith only [Real.log_natCast_nonneg N])
  exact mul_le_mul (true_lower (by omega) (show q+2≤N by omega) hv hv')
    (true_lower (by omega) hN hu hu') hL (moment_nonneg _)

theorem exact_test {R : Finset ℕ} {N k : ℕ}
    (hs : ∀ q∈R, q+8≤N ∧ Squarefree (q+2) ∧ Squarefree (q+6) ∧ Squarefree (q+8))
    (hgap : (R.card:ℝ)*(1/289:ℝ)^k < (floorMass N)^2) :
    (∃ q∈R,live q) ↔ (floorMass N)^2 ≤ ∑ q∈R,score k q := by
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨hN,hv,_,hu⟩ := hs q hq
    apply (score_true k hN hv hu h).trans
    exact single_le_sum (f:=score k) (fun i _ => score_nonneg k i) hq
  · intro H
    by_contra! hn
    have hh : (∑ q∈R,score k q) ≤ ∑ _q∈R,(1/289:ℝ)^k := sum_le_sum (fun q hq =>
      score_leak k (hs q hq).2.2.1 (hs q hq).2.1 (hs q hq).2.2.2 (hn q hq))
    rw [sum_const,nsmul_eq_mul] at hh
    exact (H.trans hh).not_gt hgap

#print axioms moment_support
#print axioms true_lower
#print axioms exact_test

end
end Chen39PositiveMomentDetector
