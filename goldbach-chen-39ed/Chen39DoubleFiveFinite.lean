import Chen39TwoFiniteTargets

namespace Chen39DoubleFiveFinite

open Finset Sol39Chen
open private QuantRowsToJoint39ForcedFiveExample.sf_product
  QuantRowsToJoint39ForcedFiveExample.length_two from QuantRowsToJoint39ForcedFiveExample

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem second_target_inside_narrow_band :
    let p : ℕ := 1007597933
    let q : ℕ := 835408493
    let u : ℕ := 167081699
    let v : ℕ := 201519587
    p+q = 1843006426 ∧ p%30=23 ∧ q%30=23 ∧
    5*(10^9/6+1)-8 ≤ q ∧ q ≤ 5*(7*10^9/40)-8 ∧
    ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧
    p+2=5*v ∧ q+2=5*u ∧ u.Prime ∧ (u+2).Prime ∧ v.Prime ∧ (v+2).Prime ∧
    Squarefree ((p*v)*(q*u)*((q+6)*(q+8))*((u+2)*(v+2))) ∧
    ¬Squarefree ((p*(p+2))*(q*(q+2))*((q+6)*(q+8))) := by
  intro p q u v
  let F : Finset ℕ := {1007597933,835408493,835408499,167081699,167081701,201519587,201519589,16943,49307}
  have hF : ∀ z ∈ F, z.Prime := by
    intro z hz
    simp only [F,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h (z : ℕ) (hz : z ∈ F) := hF z hz
  have hc (a b c : ℕ) (ha : a ∈ F) (hb : b.Prime) (hc : c ∈ F) (he : a+2=b*c) : ChenPrime a :=
    ⟨h a ha,he ▸ QuantRowsToJoint39ForcedFiveExample.length_two hb (h c hc)⟩
  refine ⟨by decide,by decide,by decide,by decide,by decide,
    hc p 5 v (by decide +kernel) (by decide) (by decide +kernel) (by decide),
    hc q 5 u (by decide +kernel) (by decide) (by decide +kernel) (by decide),
    hc (q+6) 16943 49307 (by decide +kernel) (h _ (by decide +kernel)) (by decide +kernel) (by decide),
    by decide,by decide,h u (by decide +kernel),h (u+2) (by decide +kernel),
    h v (by decide +kernel),h (v+2) (by decide +kernel),
    QuantRowsToJoint39ForcedFiveExample.sf_product hF (by decide +kernel),?_⟩
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide) (by decide +kernel)

#print axioms second_target_inside_narrow_band

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem first_target_inside_narrow_band :
    let p : ℕ := 1021160993
    let q : ℕ := 834358661
    let v : ℕ := 204232199
    p+q = 1855519654 ∧ p%30=23 ∧ q%30=11 ∧
    5*(10^9/6+1)-8 ≤ q ∧ q ≤ 5*(7*10^9/40)-8 ∧
    ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧
    p+2=5*v ∧ ChenPrime v ∧ (q+2).Prime ∧ (q+8).Prime ∧
    Squarefree ((p*(p+2))*(q*(q+2))*((q+6)*(q+8))) := by
  intro p q v
  let F : Finset ℕ := {1021160993,5,204232199,834358661,834358663,834358667,834358669}
  have hF : ∀ z ∈ F, z.Prime := by
    intro z hz
    simp only [F,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hp : ChenPrime p := ⟨hF p (by decide +kernel),
    (show p+2=5*v by decide) ▸ QuantRowsToJoint39ForcedFiveExample.length_two (by decide) (hF v (by decide +kernel))⟩
  have hv : ChenPrime v := ⟨hF v (by decide +kernel),
    (show v+2=101*2022101 by decide) ▸ QuantRowsToJoint39ForcedFiveExample.length_two (by norm_num) (by norm_num)⟩
  have ht (a : ℕ) (ha : a ∈ F) (hb : a+2 ∈ F) : ChenPrime a :=
    ⟨hF a ha,by rw [Nat.primeFactorsList_prime (hF (a+2) hb)]; simp⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,hp,ht q (by decide +kernel) (by decide +kernel),
    ht (q+6) (by decide +kernel) (by decide +kernel),by decide,hv,hF (q+2) (by decide +kernel),
    hF (q+8) (by decide +kernel),QuantRowsToJoint39ForcedFiveExample.sf_product hF (by decide +kernel)⟩

#print axioms first_target_inside_narrow_band

end Chen39DoubleFiveFinite
