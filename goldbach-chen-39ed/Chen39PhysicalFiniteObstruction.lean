import GapSixNecessary

namespace Chen39PhysicalFiniteObstruction

open Finset Sol39Chen

private abbrev wheel : ℕ := 4274883284060025564298013753389399649690343788366813724672000000000000

private theorem prime_coprime_wheel {p : ℕ} (hp : p.Prime) (h : 53<p) : p.Coprime wheel := by
  have hw : wheel=Nat.factorial 53 := by decide +kernel
  rw [hw]
  exact hp.coprime_factorial_of_lt h

set_option maxRecDepth 8192 in
/-- The whole auxiliary interval fails even with only the three primality
requirements. An explicit representation outside it meets all Chen conditions. -/
theorem target_2914 :
    HasRepresentation 2914 ∧
    ((Ioc (5*1940/6) (7*1940/8)).filter
      (fun q : ℕ => q.Prime ∧ (q+6).Prime ∧ (2914-q).Prime))=∅ := by
  constructor
  · refine ⟨2909,mem_range.mpr (by decide),⟨by norm_num,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩⟩
    · have h₁ : (41:ℕ).Prime := by decide
      have h₂ : (71:ℕ).Prime := by decide
      exact (h₁.mul_isAlmostPrime_two h₂).2.le
    · change (7:ℕ).primeFactorsList.length≤2
      rw [Nat.primeFactorsList_prime (by decide : (7:ℕ).Prime)]
      decide
    · change (13:ℕ).primeFactorsList.length≤2
      rw [Nat.primeFactorsList_prime (by decide : (13:ℕ).Prime)]
      decide
  · let S := (Ioc 1616 1697).filter (fun q : ℕ =>
      q.Coprime wheel ∧ (q+6).Coprime wheel ∧ (2914-q).Coprime wheel)
    have hempty : S=∅ := by decide +kernel
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hr,hQ,hT,hP⟩ := mem_filter.mp hq
    change q ∈ Ioc 1616 1697 at hr
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
    have hs : q∈S := mem_filter.mpr ⟨hr,prime_coprime_wheel hQ (by omega),
      prime_coprime_wheel hT (by omega),prime_coprime_wheel hP (by omega)⟩
    rw [hempty] at hs
    exact notMem_empty _ hs

#print axioms target_2914

end Chen39PhysicalFiniteObstruction
