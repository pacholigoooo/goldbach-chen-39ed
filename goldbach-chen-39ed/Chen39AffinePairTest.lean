import Chen39RoughWitnessCount
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

namespace Chen39AffinePairTest

open Finset Chen39RoughWitnessCount ArithmeticFunction
open private Chen39RoughWitnessCount.prime_of_length_le_one from Chen39RoughWitnessCount
open private Chen39RoughWitnessCount.least_cons from Chen39RoughWitnessCount

private theorem factors_pos {a : ℕ} (ha : 2 ≤ a) : 0 < a.primeFactorsList.length := by
  by_contra! h
  have hn := List.eq_nil_of_length_eq_zero (show a.primeFactorsList.length = 0 by omega)
  rcases (Nat.primeFactorsList_eq_nil a).mp hn with h|h <;> omega

theorem two_factors_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a*b).primeFactorsList.length ≤ 2 ↔ a.Prime ∧ b.Prime := by
  have lengths := (Nat.perm_primeFactorsList_mul
    (by omega : a ≠ 0) (by omega : b ≠ 0)).length_eq
  rw [List.length_append] at lengths
  constructor
  · intro h
    have hA := factors_pos ha
    have hB := factors_pos hb
    exact ⟨Chen39RoughWitnessCount.prime_of_length_le_one ha (by omega),
      Chen39RoughWitnessCount.prime_of_length_le_one hb (by omega)⟩
  · rintro ⟨hA,hB⟩
    rw [Nat.primeFactorsList_prime hA, Nat.primeFactorsList_prime hB] at lengths
    simpa using lengths.le

def cofactorTest (K m : ℕ) : Prop := 2 ≤ m ∧ primeTest K (m/m.minFac)

/-- For this one-arm test K^8 suffices. If there were four factors, the
least remaining factor w would satisfy w < K² and m < K² w³. -/
theorem cofactor_length {K m : ℕ} (h : cofactorTest K m) (hs : K^8 ≤ m) :
    m.primeFactorsList.length ≤ 3 := by
  by_contra! hn
  obtain ⟨hm,hlow⟩ := h
  let v := m/m.minFac
  have hv : 2 ≤ v := hlow.1
  have hvlen : 3 ≤ v.primeFactorsList.length := by
    rw [Chen39RoughWitnessCount.least_cons hm, List.length_cons] at hn
    dsimp [v]
    omega
  have hthree := least_factor_power hv hvlen
  have hcut : v < K^2*v.minFac^2 := hlow.2
  have hw : v.minFac < K^2 := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (v.minFac^2) hle
    nlinarith
  have hdiv : v*m.minFac=m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : v ≠ 1)).two_le
    ((Nat.minFac_dvd v).trans (show v ∣ m from ⟨m.minFac,hdiv.symm⟩))
  have hsmall : m < K^8 := calc
    m = v*m.minFac := hdiv.symm
    _ < (K^2*v.minFac^2)*m.minFac := Nat.mul_lt_mul_of_pos_right hcut (Nat.minFac_pos m)
    _ ≤ (K^2*v.minFac^2)*v.minFac := Nat.mul_le_mul_left _ hle
    _ = K^2*v.minFac^3 := by ring
    _ ≤ K^2*(K^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw.le 3)
    _ = K^8 := by ring
  omega

private theorem length_two_passes {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (he : m.primeFactorsList.length = 2) : cofactorTest K m := by
  rw [Chen39RoughWitnessCount.least_cons hm, List.length_cons] at he
  have hv : 2 ≤ m/m.minFac := by
    apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    constructor <;> intro h <;> simp [h] at he
  exact ⟨hm, prime_passes hK
    (Chen39RoughWitnessCount.prime_of_length_le_one hv (by omega))⟩

def companionTest (k m : ℕ) : Prop := primeTest k m ∨ cofactorTest k m

theorem companion_complete {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hlen : m.primeFactorsList.length ≤ 2) : companionTest k m := by
  by_cases hp : m.Prime
  · exact Or.inl (prime_passes hk hp)
  · have h : ¬m.primeFactorsList.length ≤ 1 :=
      fun ht => hp (Chen39RoughWitnessCount.prime_of_length_le_one hm ht)
    exact Or.inr (length_two_passes hk hm (by omega))

theorem false_companion {k m : ℕ} (hk : 1 ≤ k) (ht : companionTest k m)
    (hscale : k^8 ≤ m) (hbad : 2 < m.primeFactorsList.length) :
    cofactorTest k m ∧ m.primeFactorsList.length=3 := by
  rcases ht with h|h
  · have hs := (Nat.pow_le_pow_right (by omega : 0<k) (by decide : 6 ≤ 8)).trans hscale
    exact (Nat.not_lt_of_ge (prime_test_length h hs) hbad).elim
  · exact ⟨h,Nat.le_antisymm (cofactor_length h hscale) hbad⟩

noncomputable def pairScore (K a b : ℕ) : ℤ := by
  classical exact if cofactorTest K (a*b) then 1 + liouville (a*b) else 0

/-- All false positives of the product test have exactly three prime factors. -/
theorem pair_score {K a b : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hscale : K^8 ≤ a*b) :
    pairScore K a b = if a.Prime ∧ b.Prime then 2 else 0 := by
  classical
  have hm : 2 ≤ a*b := by nlinarith
  have hz : a*b ≠ 0 := by omega
  by_cases hp : a.Prime ∧ b.Prime
  · have ht := (Nat.perm_primeFactorsList_mul hp.1.ne_zero hp.2.ne_zero).length_eq
    rw [Nat.primeFactorsList_prime hp.1, Nat.primeFactorsList_prime hp.2] at ht
    have he : (a*b).primeFactorsList.length = 2 := by simpa using ht
    simp [pairScore, hp, length_two_passes hK hm he, liouville_apply hz, cardFactors_apply, he]
  · by_cases h : cofactorTest K (a*b)
    · have lt : 2 < (a*b).primeFactorsList.length := by
        by_contra! hlen
        exact hp ((two_factors_iff ha hb).mp hlen)
      have he := Nat.le_antisymm (cofactor_length h hscale) lt
      simp [pairScore, hp, h, liouville_apply hz, cardFactors_apply, he]
    · simp [pairScore, hp, h]

/-- With q already Chen, the two missing primality conditions on the hard
A branch give exactly the last Chen endpoint in the frozen statement. -/
theorem hard_A {K u q : ℕ} (hK : 1 ≤ K) (hu : 2 ≤ u)
    (ha : q+8 = 5*u) (hscale : K^8 ≤ u*(q+6)) :
    pairScore K u (q+6) = 2 ↔ chen (q+6) := by
  have h5 : Nat.Prime 5 := by decide
  have he : (q+6)+2=5*u := by omega
  rw [pair_score hK hu (by omega) hscale]
  by_cases hp : u.Prime ∧ (q+6).Prime
  · simp only [ite_eq_left hp, true_iff]
    exact ⟨hp.2, he ▸ (two_factors_iff h5.two_le hu).mpr ⟨h5,hp.1⟩⟩
  · simp only [ite_eq_right hp]
    constructor
    · norm_num
    · intro hc
      have hlen := hc.2
      rw [he] at hlen
      exact (hp ⟨((two_factors_iff h5.two_le hu).mp hlen).2, hc.1⟩).elim

theorem score_sum {ι : Type*} (S : Finset ι) (a b : ι → ℕ) {K : ℕ}
    (hK : 1 ≤ K) (hsize : ∀ i ∈ S, 2 ≤ a i ∧ 2 ≤ b i ∧ K^8 ≤ a i*b i) :
    ∑ i ∈ S, pairScore K (a i) (b i) =
      2 * ((S.filter fun i => (a i).Prime ∧ (b i).Prime).card : ℤ) := by
  classical
  calc
    _ = ∑ i ∈ S, (if (a i).Prime ∧ (b i).Prime then (2:ℤ) else 0) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ha,hb,hscale⟩ := hsize i hi
      exact pair_score hK ha hb hscale
    _ = ∑ _i ∈ S.filter (fun i => (a i).Prime ∧ (b i).Prime), (2:ℤ) := by rw [sum_filter]
    _ = _ := by simp [mul_comm]

theorem small_tag_score_zero {K a b ell : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hscale : K^8 ≤ a*b) (hp : ell.Prime) (hla : ell < a) (hlb : ell < b)
    (hd : ell ∣ a*b) : pairScore K a b = 0 := by
  rw [pair_score hK ha hb hscale]
  apply ite_eq_right
  rintro ⟨ha',hb'⟩
  rcases hp.dvd_mul.mp hd with h|h
  · exact hla.ne ((Nat.prime_dvd_prime_iff_eq hp ha').mp h)
  · exact hlb.ne ((Nat.prime_dvd_prime_iff_eq hp hb').mp h)

/-- Which labels enter the test depends on the side of 5u-2. -/
theorem t_label_cut {K u t r : ℕ} (ht : t+2=5*u) (hu : 2*K^2<u) :
    r*u < K^2*t ↔ r < 5*K^2 := by
  have he := congrArg (fun j : ℕ => K^2*j) ht
  constructor
  · intro h
    by_contra! hn
    have hb := Nat.mul_le_mul_right u hn
    nlinarith
  · intro h
    have hb := Nat.mul_le_mul_right u (show r+1 ≤ 5*K^2 by omega)
    nlinarith

theorem u_label_cut {K u t r : ℕ} (ht : t+2=5*u) (hu : 2*r<u) (hr : 0<r) :
    r*t < K^2*u ↔ 5*r ≤ K^2 := by
  have he := congrArg (fun j : ℕ => r*j) ht
  constructor
  · intro h
    by_contra! hn
    have hb := Nat.mul_le_mul_right u (show K^2+1 ≤ 5*r by omega)
    nlinarith
  · intro h
    have hb := Nat.mul_le_mul_right u h
    nlinarith

private theorem min_prime_mul {r m : ℕ} (hr : r.Prime) (hm : 2 ≤ m)
    (hle : r ≤ m.minFac) : (r*m).minFac=r := by
  have hmin := Nat.minFac_prime (show r*m ≠ 1 by nlinarith [hr.two_le])
  apply Nat.le_antisymm (Nat.minFac_le_of_dvd hr.two_le (show r ∣ r*m from ⟨m,rfl⟩))
  rcases hmin.dvd_mul.mp (Nat.minFac_dvd (r*m)) with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq hmin hr).mp h).ge
  · exact hle.trans (Nat.minFac_le_of_dvd hmin.two_le h)

theorem sorted_three {K r s w : ℕ} (hr : r.Prime) (hs : s.Prime) (hw : w.Prime)
    (hrs : r ≤ s) (hsw : s ≤ w) :
    cofactorTest K (r*(s*w)) ↔ w < K^2*s := by
  have hm₂ := min_prime_mul hs hw.two_le (by rwa [hw.minFac_eq])
  have hm₁ := min_prime_mul hr (show 2 ≤ s*w by nlinarith [hs.two_le, hw.two_le])
    (by rwa [hm₂] : r ≤ (s*w).minFac)
  have hsw₂ : 2 ≤ s*w := by nlinarith [hs.two_le,hw.two_le]
  have hall : 2 ≤ r*(s*w) := by nlinarith [hr.two_le]
  unfold cofactorTest primeTest
  rw [hm₁, Nat.mul_div_cancel_left _ hr.pos, hm₂,
    show K^2*s^2=s*(K^2*s) by ring]
  simp [hall, hsw₂, hs.pos]

theorem mixed_t {K u t r s : ℕ} (hu : u.Prime) (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≤ s) (h5 : 5 ≤ r) (ht : t+2=5*u) (hprod : t=r*s) (hut : 2*K^2<u) :
    cofactorTest K (u*t) ↔ r < 5*K^2 := by
  have hsu : s ≤ u := by have := Nat.mul_le_mul_right s h5; omega
  rw [show u*t=r*(s*u) by rw [hprod]; ring, sorted_three hr hs hu hrs hsu,
    ← t_label_cut ht hut]
  rw [hprod, show K^2*(r*s)=r*(K^2*s) by ring]
  simp [hr.pos]

theorem mixed_u {K u t r s : ℕ} (htp : t.Prime) (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≤ s) (h5 : 5 ≤ r) (ht : t+2=5*u) (hprod : u=r*s) :
    cofactorTest K (u*t) ↔ 5*r ≤ K^2 := by
  have hsu : s ≤ t := by have := Nat.mul_le_mul_right s h5; omega
  have hru : 2*r < u := by
    have h3 : 3 ≤ s := by omega
    have := Nat.mul_le_mul_left r h3
    nlinarith [hr.pos]
  rw [show u*t=r*(s*t) by rw [hprod]; ring, sorted_three hr hs htp hrs hsu,
    ← u_label_cut ht hru hr.pos]
  rw [hprod, show K^2*(r*s)=r*(K^2*s) by ring]
  simp [hr.pos]

theorem gap_six_right {K q : ℕ} (hK : 1 ≤ K) (hq : 2 ≤ q) (hs : K^8 ≤ q*(q+6)) :
    (pairScore K q (q+6)=2 ∧ (q+2).primeFactorsList.length ≤ 2 ∧
      (q+8).primeFactorsList.length ≤ 2) ↔ chen q ∧ chen (q+6) := by
  rw [pair_score hK hq (by omega) hs]
  have he : q+6+2=q+8 := by omega
  constructor
  · rintro ⟨hp,hl,hr⟩
    by_cases primes : q.Prime ∧ (q+6).Prime
    · exact ⟨⟨primes.1,hl⟩,primes.2,he.symm ▸ hr⟩
    · simp [primes] at hp
  · rintro ⟨⟨hq',hl⟩,ht,hr⟩
    exact ⟨ite_eq_left ⟨hq',ht⟩,hl,he ▸ hr⟩

private theorem belongs_to_original {n p q : ℕ} (hn : p+q=n) (hp : chen p)
    (hr : chen q ∧ chen (q+6)) : p ∈ representations n := by
  classical
  have hq : n-p=q := by omega
  unfold representations
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hq.symm ▸ hr⟩

theorem hard_frozen_witness {n p q u K : ℕ} (hn : p+q=n) (hp : chen p) (hq : chen q)
    (hK : 1 ≤ K) (hu : 2 ≤ u) (ha : q+8=5*u) (hs : K^8 ≤ u*(q+6))
    (score : pairScore K u (q+6)=2) : p ∈ representations n :=
  belongs_to_original hn hp ⟨hq,(hard_A hK hu ha hs).mp score⟩

theorem ordinary_frozen_witness {n p q K : ℕ} (hn : p+q=n) (hp : chen p)
    (hK : 1 ≤ K) (hq : 2 ≤ q) (hs : K^8 ≤ q*(q+6))
    (score : pairScore K q (q+6)=2) (hl : (q+2).primeFactorsList.length ≤ 2)
    (hr : (q+8).primeFactorsList.length ≤ 2) : p ∈ representations n :=
  belongs_to_original hn hp ((gap_six_right hK hq hs).mp ⟨score,hl,hr⟩)

private theorem rough_pair_from_divisor {K C d a b : ℕ} (hK : 1 ≤ K)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : d.Prime) (hmin : (a*b).minFac=d) (hda : d ∣ a)
    (hab : a ≤ C*b) (hba : b ≤ C*a) (hrough : C*K^2 < d) (ht : cofactorTest K (a*b)) :
    a.Prime ∧ b.Prime := by
  obtain ⟨e,he⟩ := hda
  have hepos : 0 < e := by
    by_contra! h
    rw [show e=0 by omega, Nat.mul_zero] at he
    omega
  have hco : (a*b)/(a*b).minFac=e*b := by
    rw [hmin,he,Nat.mul_assoc,Nat.mul_div_cancel_left _ hd.pos]
  have hcut := ht.2.2
  rw [hco] at hcut
  have heone : e=1 := by
    by_contra hne
    have hl := Nat.minFac_le_of_dvd (show 2 ≤ e by omega) (show e ∣ e*b from ⟨b,rfl⟩)
    have hblt : b < K^2*e := by
      by_contra! hge
      have h₁ := Nat.mul_le_mul_left e hge
      have h₂ := Nat.mul_le_mul_left (K^2) (Nat.pow_le_pow_left hl 2)
      nlinarith only [hcut,h₁,h₂]
    have h₁ := Nat.mul_lt_mul_of_pos_left hblt hd.pos
    have h₂ := Nat.mul_lt_mul_of_pos_right hrough (by omega : 0 < b)
    have h₃ := Nat.mul_le_mul_left (K^2) hab
    rw [he] at h₃
    nlinarith only [h₁,h₂,h₃]
  have had : a=d := by simpa [heone] using he
  refine ⟨by rwa [had], ?_⟩
  by_contra hn
  have hdb : d ≤ b.minFac := by
    rw [←hmin]
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans (show b ∣ a*b from ⟨a,Nat.mul_comm a b⟩))
  have hk : 1 ≤ K^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hcd : C < d := (show C ≤ C*K^2 by simpa using Nat.mul_le_mul_left C hk).trans_lt hrough
  rw [had] at hba
  nlinarith only [Nat.pow_le_pow_left hdb 2, Nat.minFac_sq_le_self (by omega : 0 < b) hn,
    Nat.mul_lt_mul_of_pos_right hcd hd.pos, hba]

/-- At the lower cutoff the two comparable rough factors can be tested without a sign. -/
theorem unsigned_rough_pair {K C a b : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ≤ C*b) (hba : b ≤ C*a) (hrough : C*K^2 < (a*b).minFac) :
    cofactorTest K (a*b) ↔ a.Prime ∧ b.Prime := by
  constructor
  · intro h
    have hp := Nat.minFac_prime (show a*b ≠ 1 by nlinarith)
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a*b)) with hda|hdb
    · exact rough_pair_from_divisor hK ha hb hp rfl hda hab hba hrough h
    · have rev := rough_pair_from_divisor hK hb ha hp (by rw [Nat.mul_comm b a]) hdb hba hab
        hrough (show cofactorTest K (b*a) by rwa [Nat.mul_comm b a])
      exact ⟨rev.2,rev.1⟩
  · rintro ⟨hp,hq⟩
    have lengths := (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq
    rw [Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq] at lengths
    exact length_two_passes hK (by nlinarith : 2 ≤ a*b) (by simpa using lengths)

end Chen39AffinePairTest
