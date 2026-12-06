import GapSixNecessary
import QuantRowsToJoint39ForcedFiveExample

namespace Chen39TwoFiniteTargets

open Finset Sol39Chen
open private QuantRowsToJoint39ForcedFiveExample.sf_product
  QuantRowsToJoint39ForcedFiveExample.length_two from QuantRowsToJoint39ForcedFiveExample

private theorem certify {n p q a b c d u : ℕ} {F : Finset ℕ}
    (hsum : p+q=n) (hp₂ : p+2=a*b) (hq₂ : q+2=c*d) (hq₈ : q+6+2=5*u)
    (hp : ∀ t ∈ F, t.Prime) (hm : {p,a,b,q,c,d,q+6,5,u} ⊆ F)
    (hprod : (∏ r ∈ F,r) = (p*(p+2))*((q*(q+2))*((q+6)*(q+8)))) :
    HasRepresentation n ∧ Squarefree ((p*(p+2))*((q*(q+2))*((q+6)*(q+8)))) := by
  have h (r : ℕ) (hr : r ∈ ({p,a,b,q,c,d,q+6,5,u}:Finset ℕ)) := hp r (hm hr)
  have hc₁ : ChenPrime p := ⟨h p (by simp),hp₂ ▸ QuantRowsToJoint39ForcedFiveExample.length_two
    (h a (by simp)) (h b (by simp))⟩
  have hc₂ : ChenPrime q := ⟨h q (by simp),hq₂ ▸ QuantRowsToJoint39ForcedFiveExample.length_two
    (h c (by simp)) (h d (by simp))⟩
  have hc₃ : ChenPrime (q+6) := ⟨h (q+6) (by simp),hq₈ ▸ QuantRowsToJoint39ForcedFiveExample.length_two
    (h 5 (by simp)) (h u (by simp))⟩
  refine ⟨⟨p,mem_range.mpr (by omega),hc₁,?_⟩,QuantRowsToJoint39ForcedFiveExample.sf_product hp hprod⟩
  simpa only [show n-p=q by omega] using And.intro hc₂ hc₃

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem first_target :
    HasRepresentation 1855519654 ∧
    Squarefree ((1022233757*(1022233757+2):ℕ)*((833285897*(833285897+2))*((833285897+6)*(833285897+8)))) := by
  let F : Finset ℕ := {1022233757,30671,33329,833285897,601,1386499,833285903,5,166657181}
  apply certify (F:=F) (a:=30671) (b:=33329) (c:=601) (d:=1386499) (u:=166657181)
    (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [F,mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem second_target :
    HasRepresentation 1843006426 ∧
    Squarefree ((967522079*(967522079+2):ℕ)*((875484347*(875484347+2))*((875484347+6)*(875484347+8)))) := by
  let F : Finset ℕ := {967522079,151,6407431,875484347,1879,465931,875484353,5,175096871}
  apply certify (F:=F) (a:=151) (b:=6407431) (c:=1879) (d:=465931) (u:=175096871)
    (by decide) (by decide) (by decide) (by decide) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [F,mem_insert,mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

#print axioms first_target
#print axioms second_target

end Chen39TwoFiniteTargets
