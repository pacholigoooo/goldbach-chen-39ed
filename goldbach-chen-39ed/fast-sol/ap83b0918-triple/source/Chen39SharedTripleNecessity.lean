import Chen39SharedCoreNecessityHardProgression

namespace Chen39SharedCoreNecessity

open Finset Filter Sol39ChenObstruction Chen39HardPairGeometry
open scoped Classical Topology
noncomputable section

def tripleUpTo (Y : ℕ) : Finset ℕ :=
  (coreUpTo Y).filter (fun u => (5*u-8).Prime ∨ (5*u+4).Prime)

/-- On the hard class 16 mod 30, each core obtained from a frozen witness
already has one of the two true-prime outer forms. -/
theorem actual_hard16_subset_triples {X m a : ℕ} (ha : a < m)
    (h30 : 30 ∣ m) (ha30 : a % 30 = 16) :
    actualHardCore X m a ⊆ tripleUpTo X := by
  intro u hu
  obtain ⟨hcore,n,hn,q,hW,_,_,hf⟩ := mem_filter.mp hu
  have hRes : n ≡ a [MOD m] := (mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt ha).symm
  have hN : n % 30 = 16 := (show n % 30 = a % 30 from hRes.of_dvd h30).trans ha30
  refine mem_filter.mpr ⟨hcore,?_⟩
  rcases hf with hA | hB | hL
  · exact Or.inl ((show 5*u-8 = q by omega).symm ▸ hW.2.2.1.1)
  · exact Or.inr ((show 5*u+4 = q+6 by omega).symm ▸ hW.2.2.2.1)
  · omega

theorem frozen_forces_true_triple_union_growth (hf : FrozenClaim) {m a : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 16) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Real.log (X : ℝ)^2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((tripleUpTo X).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := frozen_forces_actual_hard_progression_core hf hm h30 ha (Or.inr ha30)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with X hX
  exact hX.trans (by exact_mod_cast card_le_card (actual_hard16_subset_triples (X:=X) ha h30 ha30))

#print axioms actual_hard16_subset_triples
#print axioms frozen_forces_true_triple_union_growth

end
end Chen39SharedCoreNecessity
