import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Chen39FiveDilatedFourDivisors

/-! Quantitative prime detection from divisors strictly below one half of the log scale. -/

namespace Chen39FiveDilatedPrimeDetector

open Finset ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius

open private ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega from ChenSquarefreeOmegaBound

noncomputable def shortPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  n.divisorsAntidiagonal.filter fun p => p.1 < p.2

noncomputable def shortWeight (n d : ℕ) : ℝ := (μ d : ℝ)*(1-2*Real.log (d : ℝ)/Real.log (n : ℝ))

noncomputable def shortScore (n : ℕ) (ε : ℝ) : ℝ :=
  ∑ p ∈ (shortPairs n).filter (fun p => Real.log (p.1 : ℝ) ≤ (1/2-ε)*Real.log (n : ℝ)), shortWeight n p.1

private theorem pair_data {n : ℕ} (hn : 1<n) (hsf : Squarefree n) {p : ℕ × ℕ}
    (h : p ∈ n.divisorsAntidiagonal) :
    p.1*p.2=n ∧ 0<p.1 ∧ 0<p.2 ∧ p.1.Coprime p.2 ∧ p.1≠p.2 := by
  have hm := (Nat.mem_divisorsAntidiagonal.mp h).1
  have h₁ : 0 < p.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : p.1*p.2 ≠ 0))
  have h₂ : 0 < p.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : p.1*p.2 ≠ 0))
  have hc := Nat.coprime_of_squarefree_mul (hm.symm ▸ hsf)
  refine ⟨hm,h₁,h₂,hc,?_⟩
  intro he
  rw [he,Nat.coprime_self] at hc
  rw [he,hc] at hm
  omega

private theorem pair_sum {n : ℕ} (hn : 1<n) (hsf : Squarefree n) (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, f d) = ∑ p ∈ shortPairs n, (f p.1 + f p.2) := by
  let D := n.divisorsAntidiagonal
  let L := shortPairs n
  let H := D.filter fun p => p.2 < p.1
  have hMap : L.map (Equiv.prodComm ℕ ℕ).toEmbedding = H := by
    ext p
    simp only [L,H,shortPairs,D,Finset.mem_map_equiv,mem_filter,Equiv.prodComm_symm,
      Equiv.prodComm_apply,Nat.swap_mem_divisorsAntidiagonal,Prod.fst_swap,Prod.snd_swap]
  have hSplit : L∪H=D := by
    ext p
    simp only [mem_union,L,H,shortPairs,mem_filter]
    constructor
    · rintro (⟨hp,_⟩ | ⟨hp,_⟩) <;> exact hp
    · intro hp
      rcases lt_or_gt_of_ne (pair_data hn hsf hp).2.2.2.2 with hh | hh
      · exact Or.inl ⟨hp,hh⟩
      · exact Or.inr ⟨hp,hh⟩
  have hDis : Disjoint L H := disjoint_left.mpr fun p hL hH =>
    (not_lt_of_gt (mem_filter.mp hL).2) (mem_filter.mp hH).2
  calc
    _ = ∑ p ∈ D, f p.1 := by
      change _ = ∑ p ∈ n.divisorsAntidiagonal, f p.1
      rw [← Nat.map_div_right_divisors,sum_map]
      rfl
    _ = (∑ p ∈ L, f p.1) + (∑ p ∈ H, f p.1) := by rw [← hSplit,sum_union hDis]
    _ = _ := by rw [← hMap,sum_map,← sum_add_distrib]; rfl

private theorem paired_log {n : ℕ} (hn : 1<n) (hsf : Squarefree n) (hm : μ n = -1) :
    vonMangoldt n / Real.log (n : ℝ) = ∑ p ∈ shortPairs n, shortWeight n p.1 := by
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have h := sum_moebius_mul_log_eq (n := n)
  simp only [ArithmeticFunction.log_apply] at h
  rw [pair_sum hn hsf] at h
  have hPoint (p : ℕ × ℕ) (hp : p ∈ shortPairs n) :
      (μ p.1 : ℝ)*Real.log (p.1 : ℝ)+(μ p.2 : ℝ)*Real.log (p.2 : ℝ) = -L*shortWeight n p.1 := by
    obtain ⟨hP,h₀,h₁,hC,_⟩ := pair_data hn hsf (mem_filter.mp hp).1
    have hSF₁ : Squarefree p.1 := hsf.squarefree_of_dvd (hP ▸ dvd_mul_right ..)
    have hSq := moebius_sq_eq_one_of_squarefree hSF₁
    have hh : μ p.1 * μ p.2 = -1 := by rw [← isMultiplicative_moebius.map_mul_of_coprime hC,hP,hm]
    have hmu : μ p.2 = -μ p.1 := calc
      _ = (μ p.1)^2 * μ p.2 := by rw [hSq,one_mul]
      _ = (μ p.1*μ p.2)*μ p.1 := by ring
      _ = _ := by rw [hh,neg_one_mul]
    have hsum : L = Real.log (p.1 : ℝ)+Real.log (p.2 : ℝ) := by
      rw [show L=Real.log (n : ℝ) by rfl,← hP,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    rw [hmu,Int.cast_neg,show Real.log (p.2 : ℝ)=L-Real.log (p.1 : ℝ) by linarith only [hsum]]
    change _ = -L*((μ p.1 : ℝ)*(1-2*Real.log (p.1 : ℝ)/L))
    field_simp [hL.ne']
    ring
  rw [sum_congr rfl hPoint,← mul_sum] at h
  apply (div_eq_iff hL.ne').mpr
  linarith only [h]

private theorem weight_tail_le {n : ℕ} {ε : ℝ} {p : ℕ × ℕ} (hn : 1<n) (hsf : Squarefree n)
    (hp : p ∈ shortPairs n) (hTail : ¬ Real.log (p.1 : ℝ) ≤ (1/2-ε)*Real.log (n : ℝ)) :
    |shortWeight n p.1| ≤ 2*ε := by
  obtain ⟨hP,h₀,h₁,_,_⟩ := pair_data hn hsf (mem_filter.mp hp).1
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hsum : Real.log (n : ℝ) = Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by
    rw [← hP,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hLt := Real.log_lt_log (show 0 < (p.1 : ℝ) by positivity)
    (Nat.cast_lt.mpr (mem_filter.mp hp).2)
  have hlo : 0 ≤ 1-2*Real.log (p.1 : ℝ)/Real.log (n : ℝ) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hL).mpr (by linarith only [hsum,hLt])
  have hhi : 1-2*Real.log (p.1 : ℝ)/Real.log (n : ℝ) ≤ 2*ε := by
    have hA := (le_div_iff₀ hL).mpr (le_of_lt (lt_of_not_ge hTail))
    rw [mul_div_assoc]
    linarith only [hA]
  unfold shortWeight
  rw [abs_mul,abs_of_nonneg hlo]
  have hμ : |(μ p.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := p.1)
  exact (mul_le_mul_of_nonneg_right hμ hlo).trans (by simpa only [one_mul] using hhi)

set_option maxHeartbeats 1300000 in
theorem prime_indicator_approx {n : ℕ} {ε : ℝ} (hε : 0≤ε)
    (hn : 1<n) (hsf : Squarefree n) (h11 : n.primeFactorsList.length ≤ 11) :
    |(if n.Prime then (1 : ℝ) else 0) - ((1-(μ n : ℝ))/2)*shortScore n ε| ≤ 4096*ε := by
  rcases (moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr hsf)) with hm | hm
  · have hComp : ¬n.Prime := fun hp => by have h := moebius_apply_prime hp; omega
    simp only [ite_eq_right hComp,hm,Int.cast_one,sub_self,zero_div,zero_mul,abs_zero]
    positivity
  have hm' : (μ n : ℝ) = -1 := by exact_mod_cast hm
  have hI : (if n.Prime then (1 : ℝ) else 0) = vonMangoldt n / Real.log (n : ℝ) := by
    have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    by_cases hp : n.Prime
    · rw [ite_eq_left hp,vonMangoldt_apply_prime hp,div_self hL.ne']
    · rw [ite_eq_right hp,vonMangoldt_eq_zero_iff.mpr (fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsf,h⟩)),zero_div]
  rw [hI,paired_log hn hsf hm,hm',show (1-(-1 : ℝ))/2=1 by norm_num,one_mul]
  let F := shortPairs n
  let test (p : ℕ × ℕ) := Real.log (p.1 : ℝ) ≤ (1/2-ε)*Real.log (n : ℝ)
  let B := F.filter (fun p => ¬test p)
  let f (p : ℕ × ℕ) := shortWeight n p.1
  have hSplit : (∑ p ∈ F, f p) = (∑ p ∈ F.filter test, f p) + ∑ p ∈ B, f p :=
    (sum_filter_add_sum_filter_not F test f).symm
  change |(∑ p ∈ F, f p) - (∑ p ∈ F.filter test, f p)|≤_
  rw [hSplit,add_sub_cancel_left]
  have hC : B.card ≤ 2048 := calc
    _ ≤ F.card := card_filter_le ..
    _ ≤ n.divisorsAntidiagonal.card := card_filter_le ..
    _ = n.divisors.card := by rw [← Nat.map_div_right_divisors,card_map]
    _ = 2^n.primeFactorsList.length := ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega hsf
    _ ≤ 2^11 := Nat.pow_le_pow_right (by decide) h11
  calc
    _ ≤ ∑ p ∈ B, |f p| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _p ∈ B, 2*ε := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hF,hNo⟩ := mem_filter.mp hp
      exact weight_tail_le hn hsf hF hNo
    _ = (B.card : ℝ)*(2*ε) := by simp
    _ ≤ 4096*ε := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (by positivity)).trans_eq (by ring)

/-- `shortScore` only uses divisor rows whose modulus is at the specified strict
sub-half bound. The second coordinate merely records the complement. -/
theorem shortScore_eq_sum_divisors {n : ℕ} {ε : ℝ} (hε : 0≤ε) (hn : 1<n) (hsf : Squarefree n) :
    shortScore n ε = ∑ d ∈ n.divisors.filter (fun (d : ℕ) => Real.log (d : ℝ) ≤ (1/2-ε)*Real.log (n : ℝ)),
      shortWeight n d := by
  rw [shortScore,sum_filter,shortPairs,sum_filter,← Nat.map_div_right_divisors,sum_map,sum_filter]
  apply sum_congr rfl
  intro d hd
  let p := (d,n/d)
  have hp : p ∈ n.divisorsAntidiagonal := by
    have h := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp only [p]; rw [mul_comm,Nat.div_mul_cancel h],hsf.ne_zero⟩
  change (if d<n/d then
    (if Real.log (d : ℝ)≤(1/2-ε)*Real.log (n : ℝ) then shortWeight n d else 0) else 0)=_
  by_cases hCut : Real.log (d : ℝ)≤(1/2-ε)*Real.log (n : ℝ)
  · obtain ⟨hP,h₀,h₁,_,hNe⟩ := pair_data hn hsf hp
    have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hsum : Real.log (n : ℝ) = Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by
      rw [← hP,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    have hle : Real.log (p.1 : ℝ) ≤ Real.log (p.2 : ℝ) := by
      change Real.log (p.1 : ℝ)≤_ at hCut
      linarith only [hCut,hsum,mul_nonneg hε hL.le]
    have hLt : d < n/d :=
      lt_of_le_of_ne (Nat.cast_le.mp ((Real.log_le_log_iff (by positivity) (by positivity)).mp hle)) hNe
    rw [ite_eq_left hLt]
  · rw [ite_eq_right hCut]
    split_ifs <;> rfl

theorem card_prime_of_short_score (A : Finset ℕ) {ε η : ℝ} (hε : 0≤ε)
    (hA : ∀ n ∈ A, 1<n ∧ Squarefree n ∧ n.primeFactorsList.length ≤ 11)
    (hMean : η*(A.card : ℝ) ≤ (∑ n ∈ A, shortScore n ε) - ∑ n ∈ A, (μ n : ℝ)*shortScore n ε) :
    (η/2-4096*ε)*(A.card : ℝ) ≤ ((A.filter Nat.Prime).card : ℝ) := by
  have hPoint (n : ℕ) (hn : n ∈ A) :
      ((1-(μ n : ℝ))/2)*shortScore n ε-4096*ε ≤ (if n.Prime then (1 : ℝ) else 0) := by
    obtain ⟨hN,hSF,hK⟩ := hA n hn
    have h := (abs_le.mp (prime_indicator_approx hε hN hSF hK)).1
    linarith only [h]
  have H := sum_le_sum hPoint
  have hCard : (∑ n ∈ A, if n.Prime then (1 : ℝ) else 0) = ((A.filter Nat.Prime).card : ℝ) := by
    rw [← sum_filter]
    simp
  rw [hCard,sum_sub_distrib,sum_const,nsmul_eq_mul] at H
  have hSum : (∑ n ∈ A, ((1-(μ n : ℝ))/2)*shortScore n ε) =
      ((∑ n ∈ A, shortScore n ε) - ∑ n ∈ A, (μ n : ℝ)*shortScore n ε)/2 := by
    rw [← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun n _ => by ring
  rw [hSum] at H
  linarith only [H,hMean]

#print axioms prime_indicator_approx
#print axioms shortScore_eq_sum_divisors
#print axioms card_prime_of_short_score

end Chen39FiveDilatedPrimeDetector
