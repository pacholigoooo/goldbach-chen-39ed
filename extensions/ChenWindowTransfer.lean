import Mathlib

namespace QuickChenWindow

def IsChen (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def HasChenPair (n : ℕ) : Prop :=
  ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ IsChen (q + 6)

def HasPrimePair (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q + 6).Prime ∧ p + q = n

noncomputable def primeHits (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter HasPrimePair

noncomputable def primeMisses (T : Finset ℕ) : Finset ℕ := T \ primeHits T

theorem mem_primeMisses {T : Finset ℕ} {n : ℕ} :
    n ∈ primeMisses T ↔ n ∈ T ∧ ¬ HasPrimePair n := by
  classical
  simp [primeMisses, primeHits]
  exact fun hn => Or.inl hn

theorem same_witness {n : ℕ} : HasChenPair n → HasPrimePair n := by
  rintro ⟨p, q, hp, hq, hn, hnext⟩
  exact ⟨p, q, hp.1, hq.1, hnext.1, hn⟩

theorem consecutive_representations {n : ℕ} (h : HasChenPair n) :
    ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ IsChen (q + 6) ∧
      p + q = n ∧ p + (q + 6) = n + 6 := by
  obtain ⟨p, q, hp, hq, hn, hnext⟩ := h
  exact ⟨p, q, hp, hq, hnext, hn, by omega⟩

/-- Distinct left summands give distinct targets for a fixed right summand.
The ambient finite set can already include a window and a residue condition. -/
theorem fixed_right_count (T P : Finset ℕ) (q : ℕ) (hq : IsChen q)
    (hnext : IsChen (q + 6)) (hP : ∀ p ∈ P, IsChen p ∧ p + q ∈ T) :
    letI := Classical.propDecidable
    P.card ≤ (T.filter HasChenPair).card := by
  classical
  have hinj : Function.Injective (fun p : ℕ => p + q) := fun _ _ h => Nat.add_right_cancel h
  rw [← Finset.card_image_of_injective P hinj]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_filter.mpr ⟨(hP p hp).2, p, q, (hP p hp).1, hq, rfl, hnext⟩

/-- The precise elementary bound on the missed targets from these witnesses. -/
theorem prime_misses_plus_known_hits (T P : Finset ℕ) (q : ℕ) (hq : IsChen q)
    (hnext : IsChen (q + 6)) (hP : ∀ p ∈ P, IsChen p ∧ p + q ∈ T) :
    (primeMisses T).card + P.card ≤ T.card := by
  classical
  have hsub : T.filter HasChenPair ⊆ primeHits T := by
    intro n hn
    obtain ⟨hnT, h⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnT, same_witness h⟩
  have hcount := (fixed_right_count T P q hq hnext hP).trans (Finset.card_le_card hsub)
  have hinT : primeHits T ⊆ T := Finset.filter_subset _ _
  calc
    (primeMisses T).card + P.card ≤ (primeMisses T).card + (primeHits T).card :=
      Nat.add_le_add_left hcount _
    _ = T.card := Finset.card_sdiff_add_card_eq_card hinT

theorem example_right_pair : IsChen 83 ∧ IsChen (83 + 6) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · change ArithmeticFunction.cardFactors (5 * 17) ≤ 2
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 17)]
  · change ArithmeticFunction.cardFactors (7 * 13) ≤ 2
    rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 13)]

#print axioms consecutive_representations
#print axioms fixed_right_count
#print axioms prime_misses_plus_known_hits
#print axioms example_right_pair

end QuickChenWindow
