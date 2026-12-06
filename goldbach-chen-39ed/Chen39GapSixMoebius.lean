import Chen39GapSixStock
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Chen39GapSixMoebius

open Finset ArithmeticFunction Chen39RoughWitnessCount Chen39GapSixStock
open scoped Classical

/-- Besides primes the mask admits distinct prime factors whose gap squared
is at most the smaller factor. The subtraction is on natural numbers. -/
def closeFactors (m : ℕ) : Prop :=
  let r := m.minFac
  let s := m/r
  2 ≤ m ∧ s ≠ r ∧ (s-r)^2 ≤ r

theorem prime_passes {p : ℕ} (hp : p.Prime) : closeFactors p := by
  simp [closeFactors,hp.minFac_eq,Nat.div_self hp.pos,hp.two_le,hp.ne_one.symm,
    show 1-p=0 by have := hp.two_le; omega]

theorem composite_factors {m : ℕ} (h : closeFactors m) (hn : ¬m.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ (s-r)^2 ≤ r ∧ m=r*s := by
  let r := m.minFac
  let s := m/r
  change 2 ≤ m ∧ s ≠ r ∧ (s-r)^2 ≤ r at h
  obtain ⟨hm,hne,hgap⟩ := h
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrs : r ≤ s := Nat.minFac_le_div (by omega) hn
  have he : r*s=m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hsp : s.Prime := by
    by_contra hbad
    have hs : 2 ≤ s := hr.two_le.trans hrs
    have hd : r ≤ s.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : s ≠ 1)).two_le
        ((Nat.minFac_dvd s).trans (show s ∣ m from ⟨r, by rw [←he,Nat.mul_comm r s]⟩))
    have hsquare := (Nat.pow_le_pow_left hd 2).trans (Nat.minFac_sq_le_self (by omega) hbad)
    have hdouble : r+r ≤ s := by nlinarith [hr.two_le]
    have hdiff := Nat.pow_le_pow_left (show r ≤ s-r by omega) 2
    nlinarith [hr.two_le]
  exact ⟨r,s,hr,hsp,by omega,hgap,he.symm⟩

private theorem centered_square {m : ℕ} (ho : Odd m) (h : closeFactors m)
    (hn : ¬m.Prime) : ∃ A u : ℕ, 5 ≤ A ∧ A^2=m+u^2 ∧ 4*u^2 ≤ A := by
  obtain ⟨r,s,hr,hs,hlt,hgap,he⟩ := composite_factors h hn
  have hr2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := ho
    omega
  obtain ⟨i,hi⟩ := hr.odd_of_ne_two hr2
  obtain ⟨j,hj⟩ := hs.odd_of_ne_two (by have := hr.two_le; omega)
  let u := j-i
  have hu : 0 < u := by dsimp [u]; omega
  have hsu : s=r+2*u := by dsimp [u]; omega
  rw [show s-r=2*u by omega] at hgap
  refine ⟨r+u,u,?_,?_,?_⟩
  · have hpos : 1 ≤ u^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    nlinarith
  · rw [he,hsu]
    ring
  · nlinarith only [hgap,Nat.zero_le u]

private theorem square_residues (n : ℕ) : n^2%4=0 ∨ n^2%4=1 := by
  rw [pow_two,Nat.mul_mod]
  rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h|h|h|h <;> norm_num [h]

theorem one_prime {q : ℕ} (ho : Odd q) (h₀ : closeFactors q) (h₆ : closeFactors (q+6)) :
    q.Prime ∨ (q+6).Prime := by
  by_contra! hn
  have ho' : Odd (q+6) := by obtain ⟨v,hv⟩ := ho; exact ⟨v+3,by omega⟩
  obtain ⟨A,u,hA,ha,hu⟩ := centered_square ho h₀ hn.1
  obtain ⟨B,v,hB,hb,hv⟩ := centered_square ho' h₆ hn.2
  rcases lt_trichotomy A B with h|h|h
  · have ht := Nat.mul_le_mul_right (A+B) (show A+1 ≤ B by omega)
    nlinarith only [ht,ha,hb,hv,hA,hB,Nat.zero_le (u^2)]
  · rw [h] at ha
    rcases square_residues u with h₁|h₁ <;> rcases square_residues v with h₂|h₂ <;> omega
  · have ht := Nat.mul_le_mul_right (A+B) (show B+1 ≤ A by omega)
    nlinarith only [ht,ha,hb,hu,hA,hB,Nat.zero_le (v^2)]

private theorem composite_moebius {m : ℕ} (h : closeFactors m) (hn : ¬m.Prime) :
    moebius m=1 := by
  obtain ⟨r,s,hr,hs,hlt,_,rfl⟩ := composite_factors h hn
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hr hs).2 hlt.ne),
    moebius_apply_prime hr,moebius_apply_prime hs]
  decide

noncomputable def linearScore (q : ℕ) : ℤ :=
  if closeFactors q ∧ closeFactors (q+6) then -(moebius q+moebius (q+6)) else 0

/-- The only signs in this exact count are two separate Möbius evaluations. -/
theorem score_eq {q : ℕ} (ho : Odd q) :
    linearScore q = if q.Prime ∧ (q+6).Prime then 2 else 0 := by
  classical
  by_cases h : closeFactors q ∧ closeFactors (q+6)
  · have hor := one_prime ho h.1 h.2
    by_cases hp : q.Prime <;> by_cases ht : (q+6).Prime
    · simp [linearScore,h,hp,ht,moebius_apply_prime]
    · simp [linearScore,h,hp,ht,moebius_apply_prime,composite_moebius h.2 ht]
    · simp [linearScore,h,hp,ht,moebius_apply_prime,composite_moebius h.1 hp]
    · exact (hor.elim hp ht).elim
  · have bad : ¬(q.Prime ∧ (q+6).Prime) :=
      fun hp => h ⟨prime_passes hp.1,prime_passes hp.2⟩
    simp [linearScore,h,bad]

/-- The actual companions are imposed separately; q may run over the whole original range. -/
noncomputable def sideSupport (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun q => Odd q ∧ chen (n-q) ∧
    (q+2).primeFactorsList.length ≤ 2 ∧ (q+8).primeFactorsList.length ≤ 2)

theorem original_iff_score (n : ℕ) : originalHit n ↔ ∃ q ∈ sideSupport n, linearScore q=2 := by
  classical
  constructor
  · rintro ⟨p,hr,hp,hq,ht⟩
    let q := n-p
    have hle : p ≤ n := by have := mem_range.mp hr; omega
    have hor : Odd q := hq.1.odd_of_ne_two (by
      intro h
      change q=2 at h
      have hn : (q+6).Prime := ht.1
      rw [h] at hn
      norm_num at hn)
    have hleft : n-q=p := by dsimp [q]; omega
    refine ⟨q,mem_filter.mpr ⟨mem_range.mpr (by dsimp [q]; omega),hor,?_,hq.2,ht.2⟩,?_⟩
    · rwa [hleft]
    · simp [score_eq hor,show q.Prime from hq.1,show (q+6).Prime from ht.1]
  · rintro ⟨q,hq,hs⟩
    obtain ⟨hr,hor,hp,hv,hw⟩ := mem_filter.mp hq
    have hle := mem_range.mp hr
    have he : n-(n-q)=q := by omega
    by_cases both : q.Prime ∧ (q+6).Prime
    · exact ⟨n-q,mem_range.mpr (by omega),hp,he.symm ▸
        (show chen q ∧ chen (q+6) from ⟨⟨both.1,hv⟩,both.2,hw⟩)⟩
    · simp [score_eq hor,both] at hs

theorem score_total (n : ℕ) :
    ∑ q ∈ sideSupport n, linearScore q =
      2 * (((sideSupport n).filter fun q => q.Prime ∧ (q+6).Prime).card : ℤ) := by
  classical
  calc
    _ = ∑ q ∈ sideSupport n, (if q.Prime ∧ (q+6).Prime then (2:ℤ) else 0) := by
      apply sum_congr rfl
      intro q hq
      exact score_eq (mem_filter.mp hq).2.1
    _ = ∑ _q ∈ (sideSupport n).filter (fun q => q.Prime ∧ (q+6).Prime), (2:ℤ) := by
      rw [sum_filter]
    _ = _ := by simp [mul_comm]

theorem original_iff_positive (n : ℕ) :
    originalHit n ↔ 0 < ∑ q ∈ sideSupport n, linearScore q := by
  classical
  rw [original_iff_score,score_total]
  constructor
  · rintro ⟨q,hq,hs⟩
    have hor : Odd q := (mem_filter.mp hq).2.1
    by_cases both : q.Prime ∧ (q+6).Prime
    · have hpos : 0 < ((sideSupport n).filter fun j => j.Prime ∧ (j+6).Prime).card :=
        card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,both⟩⟩
      omega
    · simp [score_eq hor,both] at hs
  · intro h
    have hpos : 0 < ((sideSupport n).filter fun q => q.Prime ∧ (q+6).Prime).card := by omega
    obtain ⟨q,hq⟩ := card_pos.mp hpos
    obtain ⟨hS,both⟩ := mem_filter.mp hq
    exact ⟨q,hS,by simp [score_eq (mem_filter.mp hS).2.1,both]⟩

theorem frozen_iff_positive_scores :
    powerSaving (fun X => failures X originalHit) ↔
      powerSaving (fun X => failures X (fun n => 0 < ∑ q ∈ sideSupport n, linearScore q)) := by
  have h : originalHit = (fun n => 0 < ∑ q ∈ sideSupport n, linearScore q) :=
    funext fun n => propext (original_iff_positive n)
  rw [h]

end Chen39GapSixMoebius
