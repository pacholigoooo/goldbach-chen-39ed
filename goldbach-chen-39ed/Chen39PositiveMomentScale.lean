import Chen39PositiveMomentDetector

namespace Chen39PositiveMomentScale

open Finset Filter Sol39Chen Chen39PositiveMomentDetector
open Chen39MobiusLogMoments
open scoped Classical
noncomputable section

def depth (N : ℕ) : ℕ := Nat.log 6 (2*N)+1

def genuine (q : ℕ) : ℝ :=
  if live q then moment 2 (q+2)*moment 2 (q+8) else 0

theorem uniform_error (k : ℕ) (R : Finset ℕ) (W : ℕ→ℝ)
    (hw : ∀ q∈R, 0 ≤ W q ∧ W q ≤ 1)
    (hs : ∀ q∈R, Squarefree (q+2) ∧ Squarefree (q+6) ∧ Squarefree (q+8)) :
    0 ≤ (∑ q∈R,W q*score k q) - (∑ q∈R,W q*genuine q) ∧
    (∑ q∈R,W q*score k q) - (∑ q∈R,W q*genuine q) ≤ R.card*(1/289:ℝ)^k := by
  classical
  have hpoint (q : ℕ) (hq : q∈R) :
      0 ≤ W q*score k q-W q*genuine q ∧
      W q*score k q-W q*genuine q ≤ (1/289:ℝ)^k := by
    by_cases h : live q
    · have hp : (q+6).Prime := h.1
      rw [genuine,ite_eq_left h,score,prime_moment hp (by decide),
        show boost 1=1 by norm_num [boost],one_pow,one_mul,sub_self]
      exact ⟨le_rfl,by positivity⟩
    · rw [genuine,ite_eq_right h,mul_zero,sub_zero]
      have he := score_leak k (hs q hq).2.1 (hs q hq).1 (hs q hq).2.2 h
      refine ⟨mul_nonneg (hw q hq).1 (score_nonneg _ _),?_⟩
      exact (mul_le_mul_of_nonneg_right (hw q hq).2 (score_nonneg _ _)).trans
        (by simpa only [one_mul] using he)
  rw [←sum_sub_distrib]
  refine ⟨sum_nonneg (fun q hq => (hpoint q hq).1),?_⟩
  exact (sum_le_sum (fun q hq => (hpoint q hq).2)).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem leak_below_inverse_square {N M : ℕ} (hN : 0<N) (hM : M≤N) :
    (M:ℝ)*(1/289:ℝ)^depth N < (1/(2*(N:ℝ)))^2 := by
  have hx : (0:ℝ)<N := by exact_mod_cast hN
  have hm : (M:ℝ)≤N := by exact_mod_cast hM
  have hbase : 2*(N:ℝ)<(6:ℝ)^depth N := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<(6:ℕ)) (2*N)
  have hpow : (2*(N:ℝ))^3 < (289:ℝ)^depth N := calc
    _ < ((6:ℝ)^depth N)^3 := pow_lt_pow_left₀ hbase (by positivity) (by decide)
    _ = (216:ℝ)^depth N := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [one_div_pow]
  calc (M:ℝ)*(1/(289:ℝ)^depth N) = (M:ℝ)/(289:ℝ)^depth N := by ring
    _ < (1/(2*(N:ℝ)))^2 := by
      rw [div_pow,one_pow]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [hpow,mul_le_mul_of_nonneg_right hm (sq_nonneg (2*(N:ℝ))),
        pow_nonneg hx.le 3]

theorem inverse_square_le_mass {N : ℕ} (hN : 0<N) :
    (1/(2*(N:ℝ)))^2 ≤ (floorMass N)^2 := by
  have hx : (0:ℝ)<N := by exact_mod_cast hN
  have hlog := Real.log_le_sub_one_of_pos hx
  have htwo : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hd : 0<1+Real.log N := by linarith only [Real.log_natCast_nonneg N]
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  nlinarith only [hlog,mul_le_mul_of_nonneg_right htwo hx.le]

theorem gap_at_depth {N M : ℕ} (hN : 0<N) (hM : M≤N) :
    (M:ℝ)*(1/289:ℝ)^depth N < (floorMass N)^2 :=
  (leak_below_inverse_square hN hM).trans_le (inverse_square_le_mass hN)

theorem tiny_test {R : Finset ℕ} {N : ℕ} (hN : 0<N) (hc : R.card≤N)
    (hs : ∀ q∈R, q+8≤N ∧ Squarefree (q+2) ∧ Squarefree (q+6) ∧ Squarefree (q+8)) :
    (∃ q∈R,live q) ↔ (1/(2*(N:ℝ)))^2 ≤ ∑ q∈R,score (depth N) q := by
  constructor
  · intro h
    exact (inverse_square_le_mass hN).trans ((exact_test hs (gap_at_depth hN hc)).mp h)
  · intro H
    by_contra! hn
    have hh : (∑ q∈R,score (depth N) q) ≤ ∑ _q∈R,(1/289:ℝ)^depth N :=
      sum_le_sum (fun q hq =>
        score_leak (depth N) (hs q hq).2.2.1 (hs q hq).2.1 (hs q hq).2.2.2 (hn q hq))
    rw [sum_const,nsmul_eq_mul] at hh
    exact (leak_below_inverse_square hN hc).not_ge (H.trans hh)

def carrier (n N : ℕ) (R : Finset ℕ) : Prop :=
  ∀ q∈R, q≤n ∧ ChenPrime (n-q) ∧ q.Prime ∧ q+8≤N ∧
    Squarefree (q+2) ∧ Squarefree (q+6) ∧ Squarefree (q+8)

theorem original_of_moment {n N : ℕ} {R : Finset ℕ} (hN : 0<N) (hc : carrier n N R)
    (H : (1/(2*(N:ℝ)))^2 ≤ ∑ q∈R,score (depth N) q) : HasRepresentation n := by
  have hs := fun q hq => (hc q hq).2.2.2
  have hcard : R.card ≤ N := calc
    _ ≤ (range N).card := card_le_card (fun q hq => mem_range.mpr (by
      have := (hs q hq).1
      omega))
    _ = N := card_range _
  obtain ⟨q,hq,hp,hv,hu⟩ := (tiny_test hN hcard hs).mpr H
  obtain ⟨hqn,hl,hQ,_⟩ := hc q hq
  refine ⟨n-q,mem_range.mpr (by omega),hl,?_⟩
  rw [Nat.sub_sub_self hqn]
  exact ⟨⟨hQ,hv⟩,hp,hu⟩

theorem frozen_of_moment {δ C : ℝ} (hδ : 0<δ) (hδ' : δ<1) (hC : 0<C)
    (h : ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤C*(X:ℝ)^(1-δ) ∧
      ∀ n∈Icc (X+X/2+1) (2*X), n%6=4 → n∉E → ∃ (N : ℕ) (R : Finset ℕ),
        0<N ∧ carrier n N R ∧ (1/(2*(N:ℝ)))^2 ≤ ∑ q∈R,score (depth N) q) : FrozenRightBound := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨δ,C,hδ,hδ',hC,T,?_⟩
  intro X hX
  obtain ⟨E,hE,he⟩ := hT X hX
  refine le_trans (Nat.cast_le.mpr (card_le_card (t:=E) ?_)) hE
  intro n hn
  obtain ⟨hnI,h₆,hbad⟩ := mem_filter.mp hn
  by_contra hx
  obtain ⟨N,R,hN,hc,H⟩ := he n hnI h₆ hx
  exact hbad (original_of_moment hN hc H)

#print axioms gap_at_depth
#print axioms tiny_test
#print axioms uniform_error
#print axioms original_of_moment
#print axioms frozen_of_moment

end
end Chen39PositiveMomentScale
