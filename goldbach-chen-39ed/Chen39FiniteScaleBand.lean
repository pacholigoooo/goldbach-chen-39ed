import GapSixNecessary

namespace Chen39FiniteScaleBand

open Finset Sol39Chen

def sampleCovers (R : Finset ℕ) (L H : ℕ) : Prop :=
  ∀ n, L<n → n≤H → n%6=4 →
    ∃ q∈R, q≤n ∧ ChenPrime (n-q) ∧ ChenPrime q ∧ ChenPrime (q+6)

theorem join {R : Finset ℕ} {L J H : ℕ}
    (left : sampleCovers R L J) (right : sampleCovers R J H) : sampleCovers R L H := by
  intro n hL hH h6
  by_cases h : n≤J
  · exact left n hL h h6
  · exact right n (by omega) hH h6

/-- Tests on two disjoint target strips imply zero original exceptions at
every intermediate integer scale, using the same genuine right samples.
The premises are suitable for direct finite computation. -/
theorem every_scale {R : Finset ℕ} {A B : ℕ}
    (hr : ∀ q∈R, 5*B/6<q ∧ q≤7*A/8)
    (lowerStrip : sampleCovers R (A+A/2) (B+B/2))
    (upperStrip : sampleCovers R (B+B/2) (2*B)) :
    ∀ X∈Icc A B, ∀ n∈(Icc (X+X/2+1) (2*X)).filter (fun n => n%6=4),
      HasRepresentation n ∧ ∃ q∈R, 5*X/6<q ∧ q≤7*X/8 ∧ q≤n ∧
        ChenPrime (n-q) ∧ ChenPrime q ∧ ChenPrime (q+6) := by
  intro X hX n hn
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hX
  obtain ⟨hn',h6⟩ := mem_filter.mp hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn'
  have hw : ∃ q∈R, q≤n ∧ ChenPrime (n-q) ∧ ChenPrime q ∧ ChenPrime (q+6) := by
    by_cases ht : n≤B+B/2
    · exact lowerStrip n (by omega) ht h6
    · exact upperStrip n (by omega) (by omega) h6
  obtain ⟨q,hq,hqn,hp,hQ,hT⟩ := hw
  have hqR := hr q hq
  constructor
  · refine ⟨n-q,mem_range.mpr (by omega),hp,?_⟩
    rw [Nat.sub_sub_self hqn]
    exact ⟨hQ,hT⟩
  · exact ⟨q,hq,by omega,by omega,hqn,hp,hQ,hT⟩

#print axioms every_scale
#print axioms join

end Chen39FiniteScaleBand
