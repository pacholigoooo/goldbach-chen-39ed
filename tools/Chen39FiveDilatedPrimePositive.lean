import Chen39FiveDilatedPrimeDetector
import Chen39MobiusLogMoments

/-! The unsigned short logarithmic score on the actual central $P_2$ layer. -/

namespace Chen39FiveDilatedPrimePositive

open Finset ArithmeticFunction Chen39FiveDilatedPrimeDetector
open scoped Classical BigOperators ArithmeticFunction.Moebius
open private Chen39MobiusLogMoments.four_divisors from Chen39MobiusLogMoments

noncomputable section

theorem score_prime {p : ℕ} {ε : ℝ} (hp : p.Prime) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) :
    shortScore p ε = 1 := by
  have hLog := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have hOne : Real.log ((1 : ℕ) : ℝ) ≤ (1/2-ε)*Real.log (p : ℝ) := by
    simp only [Nat.cast_one,Real.log_one]
    exact mul_nonneg (sub_nonneg.mpr hε') hLog.le
  have hNot : ¬Real.log (p : ℝ) ≤ (1/2-ε)*Real.log (p : ℝ) := by
    exact not_le_of_gt (by nlinarith only [hLog,mul_nonneg hε hLog.le])
  rw [shortScore_eq_sum_divisors hε hp.one_lt hp.squarefree,hp.divisors,sum_filter,
    sum_pair hp.ne_one.symm,ite_eq_left hOne,ite_eq_right hNot]
  simp [shortWeight]

theorem score_two {r s : ℕ} {ε : ℝ} (hr : r.Prime) (hs : s.Prime) (hrs : r<s)
    (hε : 0≤ε) (hε' : ε≤1/2)
    (hCut : Real.log (r:ℝ) ≤ (1/2-ε)*Real.log ((r*s:ℕ):ℝ)) :
    shortScore (r*s) ε = 2*Real.log (r:ℝ)/Real.log ((r*s:ℕ):ℝ) := by
  have hpOne : 1 < r*s := hr.one_lt.trans_le (Nat.le_mul_of_pos_right r hs.pos)
  have hCop : r.Coprime s := hr.coprime_iff_not_dvd.mpr (fun hd =>
    hrs.ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd))
  have hSF : Squarefree (r*s) := (Nat.squarefree_mul hCop).mpr ⟨hr.squarefree,hs.squarefree⟩
  have hlogp := Real.log_pos (Nat.one_lt_cast.mpr hpOne)
  have hR : 0 < Real.log (r:ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hr.one_lt)
  have hRS : Real.log (r:ℝ) < Real.log (s:ℝ) :=
    Real.log_lt_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_lt.mpr hrs)
  have hLog : Real.log ((r*s:ℕ):ℝ) = Real.log (r:ℝ) + Real.log (s:ℝ) := by
    push_cast
    exact Real.log_mul (Nat.cast_ne_zero.mpr hr.ne_zero) (Nat.cast_ne_zero.mpr hs.ne_zero)
  have hOne : Real.log ((1:ℕ):ℝ) ≤ (1/2-ε)*Real.log ((r*s:ℕ):ℝ) := by
    simp only [Nat.cast_one,Real.log_one]
    exact mul_nonneg (sub_nonneg.mpr hε') hlogp.le
  have hNotS : ¬Real.log (s:ℝ) ≤ (1/2-ε)*Real.log ((r*s:ℕ):ℝ) :=
    not_le_of_gt (by nlinarith only [hRS,hLog,mul_nonneg hε hlogp.le])
  have hNotP : ¬Real.log ((r*s:ℕ):ℝ) ≤ (1/2-ε)*Real.log ((r*s:ℕ):ℝ) :=
    not_le_of_gt (by nlinarith only [hlogp,mul_nonneg hε hlogp.le])
  have hrp : r≠r*s := ne_of_lt (by nlinarith only [Nat.mul_le_mul_left r hs.two_le,hr.pos])
  have hsp : s≠r*s := ne_of_lt (by nlinarith only [Nat.mul_le_mul_right s hr.two_le,hs.pos])
  have hN1 : 1 ∉ ({r, s, r*s} : Finset ℕ) := by
    simp [hr.ne_one.symm, hs.ne_one.symm, hpOne.ne]
  have hNR : r ∉ ({s, r*s} : Finset ℕ) := by simp [hrs.ne, hrp]
  have hNS : s ∉ ({r*s} : Finset ℕ) := by simp [hsp]
  rw [shortScore_eq_sum_divisors hε hpOne hSF,Chen39MobiusLogMoments.four_divisors hr hs,
    sum_filter,sum_insert hN1,sum_insert hNR,sum_insert hNS,sum_singleton,
    ite_eq_left hOne,ite_eq_left hCut,ite_eq_right hNotS,ite_eq_right hNotP]
  norm_num [shortWeight,moebius_apply_prime hr]

/-- Both inequalities concern the same members and remain valid after any
nonnegative multiplicative mask. The signed identity is exact on this
squarefree prime-or-semiprime support. -/
theorem masked_stock (A : Finset ℕ) (W : ℕ → ℝ) {a ε : ℝ}
    (hε : 0≤ε) (hε' : ε≤1/2) (ha : 2*a≤1) (hW : ∀ t ∈ A, 0≤W t)
    (hShape : ∀ t ∈ A, t.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r<s ∧ t=r*s ∧
      a*Real.log (t:ℝ) ≤ Real.log (r:ℝ) ∧
      Real.log (r:ℝ) ≤ (1/2-ε)*Real.log (t:ℝ)) :
    2*a*(∑ t∈A,W t) ≤ ∑ t∈A,W t* shortScore t ε ∧
    (∑ t∈A,W t* shortScore t ε) - (∑ t∈A,W t*(μ t:ℝ)* shortScore t ε) =
      2*∑ t∈A.filter Nat.Prime,W t := by
  have point : ∀ t∈A, 2*a≤ shortScore t ε ∧
      W t* shortScore t ε - W t*(μ t:ℝ)* shortScore t ε=
        2*(if t.Prime then W t else 0) := by
    intro t ht
    rcases hShape t ht with hp | ⟨r,s,hr,hs,hrs,rfl,hLow,hCut⟩
    · rw [score_prime hp hε hε',ite_eq_left hp,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
      exact ⟨ha, by ring⟩
    · rw [score_two hr hs hrs hε hε' hCut,ite_eq_right (Nat.not_prime_mul hr.ne_one hs.ne_one)]
      have hLog : 0<Real.log ((r*s:ℕ):ℝ) :=
        Real.log_pos (Nat.one_lt_cast.mpr (hr.one_lt.trans_le (Nat.le_mul_of_pos_right r hs.pos)))
      have hCop : r.Coprime s := hr.coprime_iff_not_dvd.mpr (fun hd =>
        hrs.ne ((Nat.prime_dvd_prime_iff_eq hr hs).mp hd))
      refine ⟨(le_div_iff₀ hLog).mpr (by linarith only [hLow]),?_⟩
      rw [isMultiplicative_moebius.map_mul_of_coprime hCop,moebius_apply_prime hr,moebius_apply_prime hs]
      push_cast
      ring
  constructor
  · rw [mul_sum]
    exact sum_le_sum (fun t ht => (mul_comm (2*a) (W t)).le.trans
      (mul_le_mul_of_nonneg_left (point t ht).1 (hW t ht)))
  · rw [←sum_sub_distrib,mul_sum, sum_filter]
    exact sum_congr rfl (fun t ht => (point t ht).2.trans (by split_ifs <;> ring))

/-- The numerical central bands in the physical window leave a strict
sub-half gap. The stronger cut is checked before applying the score. -/
theorem physical_visibility {X t r : ℕ}
    (hX : 1<X) (hLog : 500*Real.log 2≤Real.log (X:ℝ))
    (hWindow : X≤2*t ∧ t≤X)
    (hBand : (X:ℝ)^(0.105:ℝ)≤r ∧ (r:ℝ)≤(X:ℝ)^(0.491:ℝ)) :
    (0.105:ℝ)*Real.log (t:ℝ)≤Real.log (r:ℝ) ∧
      Real.log (r:ℝ)≤(1/2-(0.008:ℝ))*Real.log (t:ℝ) := by
  have hx : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have ht : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hxd : (X:ℝ)≤2*(t:ℝ) := by exact_mod_cast hWindow.1
  have hxt := Real.log_le_log hx hxd
  rw [Real.log_mul (by norm_num) ht.ne'] at hxt
  have htx := Real.log_le_log ht (Nat.cast_le.mpr hWindow.2)
  have hr : 0<(r:ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hBand.1
  have hLow := Real.log_le_log (Real.rpow_pos_of_pos hx _) hBand.1
  have hHigh := Real.log_le_log hr hBand.2
  rw [Real.log_rpow hx] at hLow hHigh
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  constructor <;> linarith only [hLow,hHigh,hxt,htx,hLog,h2]

/-- The actual $q+6$ input may be weighted by any nonnegative same-point
mask, including a test on the reflected left integer. -/
theorem physical_masked_stock (X : ℕ) (A : Finset ℕ) (W : ℕ → ℝ)
    (hX : 1<X) (hLog : 500*Real.log 2≤Real.log (X:ℝ))
    (hW : ∀ t ∈ A, 0≤W t)
    (hWindow : ∀ t ∈ A, X≤2*t ∧ t≤X)
    (hShape : ∀ t ∈ A, t.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r<s ∧ t=r*s ∧
      (X:ℝ)^(0.105:ℝ)≤r ∧ (r:ℝ)≤(X:ℝ)^(0.491:ℝ)) :
    0.21*(∑ t∈A,W t) ≤ ∑ t∈A,W t * shortScore t 0.008 ∧
    (∑ t∈A,W t * shortScore t 0.008) -
      (∑ t∈A,W t*(μ t:ℝ) * shortScore t 0.008) =
      2*∑ t∈A.filter Nat.Prime,W t := by
  have hLower := masked_stock A W (a:=0.105) (ε:=0.008) (by norm_num) (by norm_num)
    (by norm_num) hW (fun t ht => by
      rcases hShape t ht with hp | ⟨r,s,hr,hs,hrs,he,hB⟩
      · exact Or.inl hp
      · refine Or.inr ⟨r,s,hr,hs,hrs,he,?_⟩
        exact physical_visibility hX hLog (hWindow t ht) hB)
  norm_num at hLower ⊢
  exact hLower

#print axioms physical_masked_stock
#print axioms masked_stock
#print axioms physical_visibility

end

end Chen39FiveDilatedPrimePositive

