import Chen39RoughWitnessCount
import Mathlib.Combinatorics.Additive.AP.Three.Defs

namespace Chen39ThreeTermChenShifts

open Finset Chen39RoughWitnessCount
open private Chen39RoughWitnessCount.prime_of_length_le_one from Chen39RoughWitnessCount

def triple (a h : ℕ) : Finset ℕ := {a, a+h, a+2*h}

theorem triple_card (a : ℕ) {h : ℕ} (hh : 0 < h) : (triple a h).card = 3 := by
  have h₁ : a ≠ a+h := by omega
  have h₂ : a ≠ a+2*h := by omega
  have h₃ : a+h ≠ a+2*h := by omega
  have hn : a ∉ ({a+h, a+2*h} : Finset ℕ) := by
    intro hx
    simp only [mem_insert,mem_singleton] at hx
    exact hx.elim h₁ h₂
  rw [triple, card_insert_of_notMem hn, card_pair h₃]

theorem triple_of_not_free {S : Finset ℕ} (hS : ¬ThreeAPFree (S : Set ℕ)) :
    ∃ a h : ℕ, 0 < h ∧ triple a h ⊆ S := by
  have ordered {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hlt : a < c) (he : a+c=b+b) :
      ∃ a h : ℕ, 0 < h ∧ triple a h ⊆ S := by
    refine ⟨a,b-a,by omega,?_⟩
    have hmid : a+(b-a)=b := by omega
    have hend : a+2*(b-a)=c := by omega
    intro v hv
    simp only [triple,hmid,hend,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  rw [threeAPFree_iff_eq_right] at hS
  push Not at hS
  obtain ⟨a,ha,b,hb,c,hc,he,hac⟩ := hS
  rcases lt_or_gt_of_ne hac with h | h
  · exact ordered ha hb hc h he
  · exact ordered hc hb ha h (by omega)

/-- Greedy removal in a finite cell. The remainder is progression-free and
    every removed point belongs to one disjoint nontrivial progression. -/
theorem pack (S : Finset ℕ) :
    ∃ (groups : List (Finset ℕ)) (R : Finset ℕ), R ⊆ S ∧ ThreeAPFree (R : Set ℕ) ∧
      (∀ t ∈ groups, t ⊆ S ∧ ∃ a h, 0 < h ∧ t = triple a h) ∧
      groups.Pairwise Disjoint ∧ (∀ t ∈ groups, Disjoint t R) ∧
      S.card = R.card + 3*groups.length := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  by_cases hf : ThreeAPFree (S : Set ℕ)
  · exact ⟨[],S,Subset.rfl,hf,by simp,by simp,by simp,by simp⟩
  obtain ⟨a,h,hh,hs⟩ := triple_of_not_free hf
  let t := triple a h
  have hts : t ⊆ S := hs
  have ha : a ∈ t := by simp [t,triple]
  have proper : S \ t ⊂ S := by
    refine lt_of_le_of_ne sdiff_subset ?_
    intro he
    have hn : a ∉ S \ t := by simp [ha]
    apply hn
    rw [he]
    exact hts ha
  obtain ⟨g,R,hR,hfree,hm,hpair,hdis,hcount⟩ := ih (S \ t) proper
  refine ⟨t :: g,R,hR.trans sdiff_subset,hfree,?_,?_,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨hts,a,h,hh,rfl⟩
    · exact ⟨(hm u hu).1.trans sdiff_subset,(hm u hu).2⟩
  · exact List.pairwise_cons.mpr ⟨fun u hu =>
      disjoint_of_subset_right (hm u hu).1 Finset.disjoint_sdiff,hpair⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact disjoint_of_subset_right hR Finset.disjoint_sdiff
    · exact hdis u hu
  · have hc := card_sdiff_add_card_eq_card hts
    have ht : t.card = 3 := triple_card a hh
    simp only [List.length_cons]
    omega

theorem leftover_bound {K : ℕ} {S : Finset ℕ} (hs : S ⊆ range K) :
    ∃ (groups : List (Finset ℕ)), groups.Pairwise Disjoint ∧
      (∀ t ∈ groups, t ⊆ S ∧ ∃ a h, 0 < h ∧ t = triple a h) ∧
      S.card ≤ rothNumberNat K + 3*groups.length := by
  obtain ⟨g,R,hR,hfree,hm,hpair,_,hcount⟩ := pack S
  have hc := hfree.le_addRothNumber (hR.trans hs)
  change R.card ≤ rothNumberNat K at hc
  exact ⟨g,hpair,hm,by omega⟩

def trueRight (n q : ℕ) : Prop := 2*q < n ∧ chen q ∧ chen (n-q)

theorem lift_steps (r d j h : ℕ) (i : ℕ) :
    6*(r+d*(j+i*h))+5 = (6*(r+d*j)+5)+i*(6*d*h) := by ring

theorem same_target {n q s : ℕ} (h₀ : trueRight n q)
    (h₁ : trueRight n (q+s)) (h₂ : trueRight n (q+2*s)) (hs : 0 < s) :
    ∃ p, n = p+q ∧ n = (p-s)+(q+s) ∧ n = (p-2*s)+(q+2*s) ∧
      q < q+s ∧ q+s < q+2*s ∧ q+2*s < p-2*s ∧
      p-2*s < p-s ∧ p-s < p ∧
      chen p ∧ chen (p-s) ∧ chen (p-2*s) ∧ chen q ∧ chen (q+s) ∧ chen (q+2*s) := by
  obtain ⟨hq,cq,cp⟩ := h₀
  obtain ⟨_,cq₁,cp₁⟩ := h₁
  obtain ⟨hend,cq₂,cp₂⟩ := h₂
  refine ⟨n-q,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    cp,?_,?_,cq,cq₁,cq₂⟩
  · convert cp₁ using 1
    omega
  · convert cp₂ using 1
    omega

/-- The local obstruction for the *extra* roughness and triple constraints. -/
abbrev roughFive (n q : ZMod 5) : Prop :=
  q ≠ 0 ∧ q+2 ≠ 0 ∧ n-q ≠ 0 ∧ n-q+2 ≠ 0

theorem possible_steps_mod_five : ∀ n s : ZMod 5,
    (∃ q : ZMod 5, roughFive n q ∧ roughFive n (q+s) ∧ roughFive n (q+2*s)) ↔
      (s=0 ∨ n=3 ∧ (s=2 ∨ s=3)) := by decide

theorem prescribed_six_excluded : ∀ n : ZMod 5,
    ¬∃ q : ZMod 5, roughFive n q ∧ roughFive n (q+6) ∧ roughFive n (q+12) := by decide

abbrev primeFive (n q : ZMod 5) : Prop := q ≠ 0 ∧ n-q ≠ 0

theorem unrough_six_rows : ∀ n : ZMod 5,
    (∃ q : ZMod 5, primeFive n q ∧ primeFive n (q+6) ∧ primeFive n (q+12)) ↔
      (n=0 ∨ n=1 ∨ n=4) := by decide

theorem rough_two_right_rows : ∀ n : ZMod 5,
    (∃ q : ZMod 5, roughFive n q ∧ q+6 ≠ 0 ∧ q+8 ≠ 0) ↔
      (n=0 ∨ n=2 ∨ n=3) := by decide

/-- Even a variable difference congruent to six modulo thirty forces an
    actual affine prime pair on the right in the hard row. -/
theorem forced_affine_right {p q s : ℕ} (hn : (p+q)%5=1) (hs : s%5=1)
    (hp : p.Prime) (hp₅ : 5 < p) (hq : chen q) (hq₅ : 5 < q) (hv : chen (q+s)) :
    ∃ t ∈ ({q,q+s} : Finset ℕ), ∃ u, u.Prime ∧ t.Prime ∧ t+2=5*u := by
  have unit {t : ℕ} (ht : t.Prime) (hb : 5 < t) : t%5 ≠ 0 := by
    intro hzero
    have hd := ht.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hzero)
    omega
  have cp := unit hp hp₅
  have cq := unit hq.1 hq₅
  have cv := unit hv.1 (show 5 < q+s by omega)
  have split : q%5=3 ∨ (q+s)%5=3 := by omega
  have cofactor {t : ℕ} (ht : chen t) (hlarge : 5 < t) (hmod : t%5=3) :
      ∃ u, Nat.Prime u ∧ t.Prime ∧ t+2=5*u := by
    have hdiv : 5 ∣ t+2 := by omega
    let u := (t+2)/5
    have prod : 5*u=t+2 := Nat.mul_div_cancel' hdiv
    have hu : 2 ≤ u := by omega
    have perm := (Nat.perm_primeFactorsList_mul (a := 5) (b := u)
      (by decide) (by omega)).length_eq
    rw [prod, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at perm
    simp only [List.length_append, List.length_cons, List.length_nil] at perm
    have bound := ht.2
    exact ⟨u,Chen39RoughWitnessCount.prime_of_length_le_one hu (by omega),ht.1,prod.symm⟩
  rcases split with hc | hc
  · exact ⟨q,by simp,cofactor hq hq₅ hc⟩
  · exact ⟨q+s,by simp,cofactor hv (by omega) hc⟩

end Chen39ThreeTermChenShifts
