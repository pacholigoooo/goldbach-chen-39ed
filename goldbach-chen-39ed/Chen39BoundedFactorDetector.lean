import Chen39PrimeDegreeCorrection

namespace Chen39BoundedFactorDetector

open Finset ArithmeticFunction Sol39Chen Chen39FilteredEndpoint Chen39FilteredHyperbola
  Chen39HyperbolaWeights
open private Chen39HyperbolaWeights.chenLog_prime_pos Chen39HyperbolaWeights.chenLog_nonneg
  Chen39HyperbolaWeights.primeLog_nonneg from Chen39HyperbolaWeights
open scoped Classical
noncomputable section

theorem removed_iff_prime_degree (r t : ℕ) :
    removed r t ↔ ∃ e ∈ Ico 2 r, e.Prime ∧ ∃ b ∈ Icc 2 t, b^e=t := by
  constructor
  · rintro ⟨e,he,b,hb,ht⟩
    have he₂ := (mem_Ico.mp he).1
    obtain ⟨j,hj,hje⟩ := Nat.exists_prime_and_dvd (show e≠1 by omega)
    have hjle := Nat.le_of_dvd (by omega : 0<e) hje
    have hk : 0<e/j := Nat.div_pos hjle hj.pos
    have hsplit : (b^(e/j))^j=t := by rw [←pow_mul,Nat.div_mul_cancel hje,ht]
    exact ⟨j,mem_Ico.mpr ⟨hj.two_le,hjle.trans_lt (mem_Ico.mp he).2⟩,hj,b^(e/j),
      mem_Icc.mpr ⟨(mem_Icc.mp hb).1.trans (Nat.le_pow hk),hsplit ▸ Nat.le_pow hj.pos⟩,hsplit⟩
  · rintro ⟨e,he,_,b,hb,ht⟩
    exact ⟨e,he,b,hb,ht⟩

private theorem not_high {r m : ℕ} (hΩ : cardFactors m < r) : ¬high r m := by
  rintro ⟨p,e,hp,_,he,rfl⟩
  rw [cardFactors_apply_prime_pow hp] at hΩ
  omega

theorem chen_eq_of_bounded {r t : ℕ}
    (ht : cardFactors t < r) (ht₂ : cardFactors (t+2) < r) :
    chenLog (filtered r) t=chenLog primeLog t := by
  apply chen_eq (not_high ht) (not_high ht₂)
  intro a ha
  obtain ⟨hd,haP,_⟩ := mem_filter.mp ha
  have hdiv := (Nat.mem_divisors.mp hd).1
  have hk : 0<(t+2)/a := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) haP.pos
  have hm := Nat.mul_div_cancel' hdiv
  have hsum : cardFactors a+cardFactors ((t+2)/a)=cardFactors (t+2) := calc
    _ = cardFactors (a*((t+2)/a)) := (cardFactors_mul haP.ne_zero hk.ne').symm
    _ = _ := congrArg cardFactors hm
  exact not_high (by omega)

theorem exact_on_bounded {r n q : ℕ}
    (hp : cardFactors (n-q)<r ∧ cardFactors (n-q+2)<r)
    (hq : cardFactors q<r ∧ cardFactors (q+2)<r)
    (h6 : cardFactors (q+6)<r ∧ cardFactors (q+8)<r) :
    term (filtered r) n q=term primeLog n q := by
  unfold term
  rw [chen_eq_of_bounded hp.1 hp.2,chen_eq_of_bounded hq.1 hq.2,chen_eq_of_bounded h6.1 h6.2]

private theorem exact_pos_iff (n q : ℕ) :
    0<term primeLog n q ↔ ChenPrime (n-q) ∧ ChenPrime q ∧ ChenPrime (q+6) := by
  have hn := Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.primeLog_nonneg
  have hm {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : 0<a*b ↔ 0<a ∧ 0<b :=
    ⟨fun h => ⟨pos_of_mul_pos_left h hb,pos_of_mul_pos_right h ha⟩,fun h => mul_pos h.1 h.2⟩
  rw [term,hm (mul_nonneg (hn _) (hn _)) (hn _),hm (hn _) (hn _)]
  simp only [Chen39HyperbolaWeights.chenLog_prime_pos,and_assoc]

/-- On the bounded-factor stock the exact positive detector uses only the
six prime degrees at most 14. The companion factors may repeat. -/
theorem p13_exact {n q : ℕ} (hp : ChenPrime (n-q)) (hq : q.Prime)
    (hT : cardFactors (q+6) ≤ 2) (hV : cardFactors (q+2) ≤ 13)
    (hW : cardFactors (q+8) ≤ 14) :
    term (filtered 15) n q=term primeLog n q := by
  have hp₁ := cardFactors_apply_prime hp.1
  have hp₂ : cardFactors (n-q+2)≤2 := hp.2
  have hq₁ := cardFactors_apply_prime hq
  exact exact_on_bounded ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩

theorem p13_stock {n q : ℕ} (hp : ChenPrime (n-q)) (hq : q.Prime)
    (hT : cardFactors (q+6) ≤ 2) (hV : cardFactors (q+2) ≤ 13)
    (hW : cardFactors (q+8) ≤ 14) :
    0<term (filtered 15) n q ↔ ChenPrime q ∧ ChenPrime (q+6) := by
  rw [p13_exact hp hq hT hV hW,exact_pos_iff]
  exact ⟨And.right,fun h => ⟨hp,h⟩⟩

theorem hard_companion_bound {u q : ℕ} (hu : 0<u) (hw : q+8=5*u)
    (hU : cardFactors u ≤ 13) : cardFactors (q+8)≤14 := by
  rw [hw,cardFactors_mul (by decide) hu.ne',cardFactors_apply_prime (by decide : Nat.Prime 5)]
  omega

theorem prime_degrees_fifteen :
    ((Ico 2 15).filter Nat.Prime)={2,3,5,7,11,13} := by decide +kernel

def bandUnit (L : ℕ) : ℝ := (Real.log 2/2)*Real.log L^2

private theorem band_lower {L t : ℕ} (hL : 2 ≤ L) (hlt : L ≤ t) (ht : ChenPrime t) :
    bandUnit L ≤ chenLog primeLog t := by
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<L by omega)) (Nat.cast_le.mpr hlt : (L:ℝ)≤t)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg L) hlog 2)
    (by positivity)).trans (Chen39TrueMassGap.chen_min ht)

/-- On any actual candidate subset with both summands at least L, one
genuine witness already pays a positive threshold of order log(L)^6. -/
theorem stock_band_iff {n L : ℕ} (hL : 2 ≤ L) (S : Finset ℕ)
    (hS : ∀ q ∈ S, ChenPrime (n-q) ∧ q.Prime ∧ cardFactors (q+6) ≤ 2 ∧
      cardFactors (q+2) ≤ 13 ∧ cardFactors (q+8) ≤ 14 ∧ L ≤ n-q ∧ L ≤ q) :
    (∃ q ∈ S, ChenPrime q ∧ ChenPrime (q+6)) ↔
      bandUnit L^3 ≤ ∑ q ∈ S,term (filtered 15) n q := by
  have hlog := Real.log_pos (by exact_mod_cast (show 1<L by omega) : 1<(L:ℝ))
  have hU : 0<bandUnit L := by unfold bandUnit; positivity
  have hn := Chen39HyperbolaWeights.chenLog_nonneg (filtered_nonneg 15)
  have hP (q : ℕ) : 0≤term (filtered 15) n q := mul_nonneg (mul_nonneg (hn _) (hn _)) (hn _)
  constructor
  · rintro ⟨q,hq,hQ,h₆⟩
    obtain ⟨hp,hqP,hT,hV,hW,hpL,hqL⟩ := hS q hq
    apply le_trans _ (single_le_sum (fun i (_ : i ∈ S) => hP i) hq)
    rw [p13_exact hp hqP hT hV hW]
    have ha := band_lower hL hpL hp
    have hb := band_lower hL hqL hQ
    have hc := band_lower hL (by omega : L≤q+6) h₆
    calc _ = bandUnit L*bandUnit L*bandUnit L := by ring
         _ ≤ _ := mul_le_mul (mul_le_mul ha hb hU.le (hU.le.trans ha)) hc hU.le
           (mul_nonneg (hU.le.trans ha) (hU.le.trans hb))
  · intro h
    obtain ⟨q,hq,hpos⟩ := (sum_pos_iff_of_nonneg (fun i (_ : i∈S) => hP i)).mp
      ((pow_pos hU 3).trans_le h)
    obtain ⟨hp,hqP,hT,hV,hW,_,_⟩ := hS q hq
    exact ⟨q,hq,(p13_stock hp hqP hT hV hW).mp hpos⟩

#print axioms removed_iff_prime_degree
#print axioms p13_stock
#print axioms hard_companion_bound
#print axioms stock_band_iff

end
end Chen39BoundedFactorDetector
