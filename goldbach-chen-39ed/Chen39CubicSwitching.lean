import Chen39OfficialSwitching
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Batteries.Tactic.OpenPrivate

/-! A nonnegative three-companion switching weight. At a common cube-root
cutoff it has the exact support of the original representations in the bulk. -/
namespace Chen39CubicSwitching

open Finset Chen39OfficialSwitching
open scoped Classical
noncomputable section
open private chenFactorCover chenTriple from Conjectures.TwinPrimes.ShiftedChenSwitching

def mid (y t : ℕ) : Finset ℕ := ((Ico 2 y).filter Nat.Prime).filter (· ∣ t)
def primeSquare (t : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ t=r^2

def score (y t : ℕ) : ℝ :=
  if primeSquare t then 1 else if Squarefree t then
    max 0 (1 - ((mid y t).card:ℝ)/2 - (if threeFactors 2 y t then (1/2:ℝ) else 0))
  else 0

private theorem len_mul {a b : ℕ} (ha : a≠0) (hb : b≠0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem shape {t : ℕ} (ht : 1<t) (hlen : t.primeFactorsList.length≤2) :
    t.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ t=a*b := by
  have hprod := Nat.prod_primeFactorsList (show t≠0 by omega)
  match h : t.primeFactorsList with
  | [] => simp [h] at hprod; omega
  | [a] =>
    have ha := Nat.prime_of_mem_primeFactorsList (show a∈t.primeFactorsList by simp [h])
    simp [h] at hprod
    exact Or.inl (hprod ▸ ha)
  | [a,b] =>
    have ha := Nat.prime_of_mem_primeFactorsList (show a∈t.primeFactorsList by simp [h])
    have hb := Nat.prime_of_mem_primeFactorsList (show b∈t.primeFactorsList by simp [h])
    exact Or.inr ⟨a,b,ha,hb,by simpa [h] using hprod.symm⟩
  | _ :: _ :: _ :: _ => simp [h] at hlen

private theorem square_for_P2 {t : ℕ} (ht : 1<t) (hlen : t.primeFactorsList.length≤2)
    (hs : ¬ Squarefree t) : primeSquare t := by
  rcases shape ht hlen with hp|⟨a,b,ha,hb,rfl⟩
  · exact False.elim (hs hp.squarefree)
  · by_cases he : a=b
    · exact ⟨a,ha,by rw [he,pow_two]⟩
    · exact False.elim (hs ((Nat.squarefree_mul ((Nat.coprime_primes ha hb).mpr he)).mpr
        ⟨ha.squarefree,hb.squarefree⟩))

private theorem mid_small {y t : ℕ} (ht : 1<t) (hy : y^2≤t)
    (hlen : t.primeFactorsList.length≤2) : (mid y t).card≤1 := by
  by_contra! hh
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hh
  obtain ⟨hpI,hpd⟩ := mem_filter.mp hp
  obtain ⟨hqI,hqd⟩ := mem_filter.mp hq
  obtain ⟨hpR,hPrime⟩ := mem_filter.mp hpI
  obtain ⟨hqR,qPrime⟩ := mem_filter.mp hqI
  have hpy := (mem_Ico.mp hpR).2
  have hqy := (mem_Ico.mp hqR).2
  rcases shape ht hlen with hprime|⟨a,b,ha,hb,rfl⟩
  · exact hpq (((Nat.prime_dvd_prime_iff_eq hPrime hprime).mp hpd).trans
      ((Nat.prime_dvd_prime_iff_eq qPrime hprime).mp hqd).symm)
  · have identify (r : ℕ) (hr : r.Prime) (hd : r∣a*b) : r=a ∨ r=b :=
      (hr.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hr ha).mp (Nat.prime_dvd_prime_iff_eq hr hb).mp
    have hab : a<y ∧ b<y := by
      rcases identify _ hPrime hpd with h₁|h₁ <;> rcases identify _ qPrime hqd with h₂|h₂ <;> omega
    have hlt : a*b < y*y := by gcongr <;> omega
    rw [pow_two] at hy
    omega

private theorem not_triple {z y t : ℕ} (hlen : t.primeFactorsList.length≤2) :
    ¬threeFactors z y t := by
  rintro ⟨a,b,c,ha,hb,hc,_,_,_,_,rfl⟩
  rw [len_mul (Nat.mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,len_mul ha.ne_zero hb.ne_zero,
    Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb,Nat.primeFactorsList_prime hc] at hlen
  simp at hlen

theorem score_range (y t : ℕ) : 0≤score y t ∧ score y t≤1 := by
  by_cases hs : primeSquare t
  · norm_num [score,hs]
  by_cases hf : Squarefree t
  · rw [score,ite_eq_right hs,ite_eq_left hf]
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    have hn : (0:ℝ)≤(mid y t).card := Nat.cast_nonneg _
    split_ifs <;> linarith
  · norm_num [score,hs,hf]

theorem score_zero_of_many {y t : ℕ} (ht : 0<t) (hlimit : t<y^3)
    (hlen : 2<t.primeFactorsList.length) : score y t=0 := by
  have hsq : ¬primeSquare t := by
    rintro ⟨r,hr,rfl⟩
    simp [hr.primeFactorsList_pow] at hlen
  by_cases hs : Squarefree t
  · have cover := chenFactorCover (mid y t) (fun a => by simp [mid]) ht hlimit
      (fun q hp _ => hp.two_le) hs hlen
    rw [score,ite_eq_right hsq,ite_eq_left hs,max_eq_left]
    rcases cover with hc|⟨hc,hT⟩
    · have hn : (2:ℝ)≤(mid y t).card := by exact_mod_cast hc
      split_ifs <;> linarith
    · have hn : (1:ℝ)≤(mid y t).card := by exact_mod_cast hc
      change threeFactors 2 y t at hT
      rw [ite_eq_left hT]
      linarith
  · simp [score,hsq,hs]

theorem half_le_of_P2 {y t : ℕ} (ht : 1<t) (hy : y^2≤t)
    (hlen : t.primeFactorsList.length≤2) : (1/2:ℝ)≤score y t := by
  by_cases hsq : primeSquare t
  · norm_num [score,hsq]
  have hs : Squarefree t := by
    by_contra hbad
    exact hsq (square_for_P2 ht hlen hbad)
  have hn : ((mid y t).card:ℝ)≤1 := by exact_mod_cast mid_small ht hy hlen
  rw [score,ite_eq_right hsq,ite_eq_left hs,ite_eq_right (not_triple hlen)]
  exact le_max_of_le_right (by linarith)

def joint (n p y : ℕ) : ℝ := if p.Prime ∧ (n-p).Prime ∧ (n-p+6).Prime then
  score y (p+2)*score y (n-p+2)*score y (n-p+8) else 0

/-- The common y may be chosen once per physical window; true squares are kept. -/
theorem bulk_iff_eighth {n p y : ℕ} (hp : p≤n)
    (hbound : ∀ t∈({p+2,n-p+2,n-p+8}:Finset ℕ), y^2≤t ∧ t<y^3) :
    p∈representations n ↔ (1/8:ℝ)≤joint n p y := by
  have h₁ := hbound (p+2) (by simp)
  have h₂ := hbound (n-p+2) (by simp)
  have h₃ := hbound (n-p+8) (by simp)
  have hadd : n-p+6+2 = n-p+8 := by omega
  rw [mem_representations]
  constructor
  · rintro ⟨_,⟨hpp,hpl⟩,⟨hqp,hql⟩,hqr,hqlr⟩
    rw [hadd] at hqlr
    rw [joint,ite_eq_left ⟨hpp,hqp,hqr⟩]
    have ha := half_le_of_P2 (show 1<p+2 by omega) h₁.1 hpl
    have hb := half_le_of_P2 (show 1<n-p+2 by omega) h₂.1 hql
    have hc := half_le_of_P2 (show 1<n-p+8 by omega) h₃.1 hqlr
    calc (1/8:ℝ) = (1/2)*(1/2)*(1/2) := by norm_num
         _ ≤ _ := by gcongr
  · intro h
    by_cases hg : p.Prime ∧ (n-p).Prime ∧ (n-p+6).Prime
    · rw [joint,ite_eq_left hg] at h
      have paid {t : ℕ} (ht : 0<t) (hy : t<y^3) (hne : score y t≠0) :
          t.primeFactorsList.length≤2 := by
        by_contra! hb
        exact hne (score_zero_of_many ht hy hb)
      refine ⟨hp,⟨hg.1,paid (by omega) h₁.2 ?_⟩,⟨hg.2.1,paid (by omega) h₂.2 ?_⟩,hg.2.2,?_⟩
      · intro hz; rw [hz] at h; norm_num at h
      · intro hz; rw [hz] at h; norm_num at h
      · rw [hadd]
        apply paid (by omega) h₃.2
        intro hz; rw [hz] at h; norm_num at h
    · norm_num [joint,hg] at h

def cutoff (X : ℕ) : ℕ := Nat.nthRoot 3 (2*X+8) + 1

theorem cutoff_bounds {X : ℕ} (hX : 256≤X) : 2*(cutoff X)^2≤X ∧ 2*X+8<(cutoff X)^3 := by
  let k := Nat.nthRoot 3 (2*X+8)
  have hlow : k^3≤2*X+8 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hk : 8≤k := (Nat.le_nthRoot_iff (by decide : (3:ℕ)≠0)).mpr (by norm_num; omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  have hp : 4*(k+1)^2+8≤k^3 := by rw [hj]; ring_nf; omega
  exact ⟨by change 2*(k+1)^2≤X; omega,Nat.lt_pow_nthRoot_add_one (by decide) _⟩

theorem physical_iff_eighth {X n q : ℕ} (hX : 256≤X)
    (hn : X+X/2<n ∧ n≤2*X) (hq : q∈Ioc (5*X/6) (7*X/8)) :
    n-q∈representations n ↔ (1/8:ℝ)≤joint n (n-q) (cutoff X) := by
  obtain ⟨hlo,hhi⟩ := cutoff_bounds hX
  obtain ⟨hqL,hqU⟩ := mem_Ioc.mp hq
  apply bulk_iff_eighth (Nat.sub_le n q)
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> constructor <;> omega

private theorem root_bounds {t : ℕ} (ht : 27≤t) :
    (Nat.nthRoot 3 t + 1)^2≤t ∧ t<(Nat.nthRoot 3 t + 1)^3 := by
  let k := Nat.nthRoot 3 t
  have hk : 3≤k := (Nat.le_nthRoot_iff (by decide : (3:ℕ)≠0)).mpr ht
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk
  have hp : (k+1)^2≤k^3 := by rw [hj]; ring_nf; omega
  exact ⟨hp.trans (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))),
    Nat.lt_pow_nthRoot_add_one (by decide) _⟩

/-- The short finite prefix covers every endpoint outside the bulk as well. -/
def localWeight (t : ℕ) : ℝ :=
  if t<27 then (if t.primeFactorsList.length≤2 then 1 else 0)
  else score (Nat.nthRoot 3 t+1) t

private theorem local_range (t : ℕ) : 0≤localWeight t ∧ localWeight t≤1 := by
  by_cases ht : t<27
  · unfold localWeight
    rw [ite_eq_left ht]
    split <;> norm_num
  · simpa only [localWeight,ite_eq_right ht] using score_range (Nat.nthRoot 3 t+1) t

private theorem local_bounds {t : ℕ} (ht : 1<t) :
    (t.primeFactorsList.length≤2 → (1/2:ℝ)≤localWeight t) ∧
    (2<t.primeFactorsList.length → localWeight t=0) := by
  by_cases hs : t<27
  · constructor
    · intro h
      norm_num [localWeight,hs,h]
    · intro h
      simp [localWeight,hs,not_le.mpr h]
  · obtain ⟨hy,hc⟩ := root_bounds (by omega : 27≤t)
    simp only [localWeight,ite_eq_right hs]
    exact ⟨half_le_of_P2 ht hy,score_zero_of_many (by omega) hc⟩

def weight (n p : ℕ) : ℝ := if p.Prime ∧ (n-p).Prime ∧ (n-p+6).Prime then
  localWeight (p+2)*localWeight (n-p+2)*localWeight (n-p+8) else 0

private theorem weight_le_one (n p : ℕ) : weight n p≤1 := by
  unfold weight
  split
  · calc _ ≤ (1:ℝ)*1*1 := by
           exact mul_le_mul (mul_le_mul (local_range _).2 (local_range _).2 (local_range _).1 zero_le_one)
             (local_range _).2 (local_range _).1 (by norm_num)
         _ = _ := by norm_num
  · norm_num

private theorem weight_of_mem {n p : ℕ} (h : p∈representations n) : (1/8:ℝ)≤weight n p := by
  obtain ⟨_,⟨hp,h₁⟩,⟨hq,h₂⟩,hr,h₃⟩ := mem_representations.mp h
  rw [show n-p+6+2=n-p+8 by omega] at h₃
  rw [weight,ite_eq_left ⟨hp,hq,hr⟩]
  have ha := (local_bounds (show 1<p+2 by omega)).1 h₁
  have hb := (local_bounds (show 1<n-p+2 by omega)).1 h₂
  have hc := (local_bounds (show 1<n-p+8 by omega)).1 h₃
  calc (1/8:ℝ) = (1/2)*(1/2)*(1/2) := by norm_num
       _ ≤ _ := by gcongr

private theorem weight_of_not_mem {n p : ℕ} (hp : p≤n) (h : p∉representations n) : weight n p=0 := by
  by_cases hbase : p.Prime ∧ (n-p).Prime ∧ (n-p+6).Prime
  · rw [weight,ite_eq_left hbase]
    by_cases ha : (p+2).primeFactorsList.length≤2
    · by_cases hb : (n-p+2).primeFactorsList.length≤2
      · have hbad : 2<(n-p+8).primeFactorsList.length := by
          by_contra! hh
          apply h
          rw [mem_representations]
          exact ⟨hp,⟨hbase.1,ha⟩,⟨hbase.2.1,hb⟩,hbase.2.2,by simpa [Nat.add_assoc] using hh⟩
        rw [(local_bounds (show 1<n-p+8 by omega)).2 hbad,mul_zero]
      · rw [(local_bounds (show 1<n-p+2 by omega)).2 (lt_of_not_ge hb),mul_zero,zero_mul]
    · rw [(local_bounds (show 1<p+2 by omega)).2 (lt_of_not_ge ha),zero_mul,zero_mul]
  · simp [weight,hbase]

/-- The weight is comparable to the literal representation count on any chosen subset. -/
theorem count_comparison {n : ℕ} (R : Finset ℕ) (hR : R⊆range (n+1)) :
    (((R.filter (·∈representations n)).card):ℝ)/8 ≤ ∑ p∈R, weight n p ∧
      (∑ p∈R, weight n p) ≤ ((R.filter (·∈representations n)).card : ℝ) := by
  let G := R.filter (·∈representations n)
  have hsum : (∑ p∈R, weight n p) = ∑ p∈G, weight n p := by
    rw [show G=R.filter (·∈representations n) by rfl,sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : p∈representations n
    · simp [h]
    · rw [ite_eq_right h,weight_of_not_mem (Nat.le_of_lt_succ (mem_range.mp (hR hp))) h]
  rw [hsum]
  constructor
  · calc (G.card:ℝ)/8 = ∑ _p∈G,(1/8:ℝ) := by simp [div_eq_mul_inv]
         _ ≤ _ := sum_le_sum (fun _ hp => weight_of_mem (mem_filter.mp hp).2)
  · calc (∑ p∈G, weight n p) ≤ ∑ _p∈G,(1:ℝ) := sum_le_sum (fun p _ => weight_le_one n p)
         _ = _ := by simp [G]

theorem full_iff_eighth (n : ℕ) :
    (∃ p≤n, chen p ∧ chen (n-p) ∧ chen (n-p+6)) ↔
      (1/8:ℝ)≤∑ p∈range (n+1),weight n p := by
  obtain ⟨hl,hu⟩ := count_comparison (n:=n) (range (n+1)) (fun _ h => h)
  have he : (range (n+1)).filter (·∈representations n) = representations n := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_representations.mp h).1),h⟩⟩
  rw [he] at hl hu
  constructor
  · rintro ⟨p,hp⟩
    have hn := card_pos.mpr (show (representations n).Nonempty from ⟨p,mem_representations.mpr hp⟩)
    have hone : (1:ℝ)≤(representations n).card := by exact_mod_cast hn
    linarith only [hl,hone]
  · intro h
    have hpos : 0<((representations n).card:ℝ) := by linarith only [hu,h]
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨p,mem_representations.mp hp⟩

#print axioms count_comparison
#print axioms full_iff_eighth

#print axioms score_zero_of_many
#print axioms half_le_of_P2
#print axioms bulk_iff_eighth
#print axioms physical_iff_eighth

end
end Chen39CubicSwitching
