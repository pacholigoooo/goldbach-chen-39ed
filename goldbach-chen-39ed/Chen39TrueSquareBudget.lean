import Chen39FilteredHyperbola

namespace Chen39TrueSquareBudget

open Finset Sol39Chen Chen39HyperbolaWeights Chen39SymmetricSquareSieve
open private Chen39HyperbolaWeights.small_factor_if_two from Chen39HyperbolaWeights
open private Chen39SymmetricSquareSieve.forms_injective Chen39SymmetricSquareSieve.forms_range
  from Chen39SymmetricSquareSieve
open scoped Classical
noncomputable section

def witnesses (n : ℕ) : Finset ℕ :=
  (Ioo 0 n).filter fun q => ChenPrime (n-q) ∧ ChenPrime q ∧ ChenPrime (q+6)

def companion : Fin 3 → Fin 6 := ![1,3,5]

def withSquare (n : ℕ) : Finset ℕ :=
  (witnesses n).filter fun q => ∃ i : Fin 3, ¬Squarefree (forms n q (companion i))

def withoutSquare (n : ℕ) : Finset ℕ :=
  (witnesses n).filter fun q => ∀ i : Fin 3, Squarefree (forms n q (companion i))

theorem prime_square_of_P2 {t : ℕ} (ht : 1 < t) (hc : t.primeFactorsList.length ≤ 2)
    (hs : ¬Squarefree t) : ∃ p, p.Prime ∧ t=p^2 := by
  obtain ⟨a,ha,hb⟩ := Chen39HyperbolaWeights.small_factor_if_two ht (fun hp => hs hp.squarefree) hc
  obtain ⟨hd,haP,_⟩ := mem_filter.mp ha
  have hm := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  by_cases he : a=t/a
  · exact ⟨a,haP,hm.symm.trans (by rw [←he,pow_two])⟩
  · exact (hs (hm ▸ (Nat.squarefree_mul ((Nat.coprime_primes haP hb).mpr he)).mpr
      ⟨haP.squarefree,hb.squarefree⟩)).elim

theorem count_with_square (n : ℕ) :
    (withSquare n).card ≤ 3*Nat.primeCounting (Nat.sqrt (n+8)) := by
  let R := (Nat.sqrt (n+8)).primesLE
  let squares := R.image fun p => p^2
  let F := fun (i : Fin 3) => (witnesses n).filter fun q => ¬Squarefree (forms n q (companion i))
  have cover : withSquare n ⊆ univ.biUnion F := by
    intro q h
    obtain ⟨hw,i,hi⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  have hc (i : Fin 3) : (F i).card ≤ R.card := by
    apply le_trans (b:=squares.card) _ card_image_le
    apply card_le_card_of_injOn (fun q => forms n q (companion i))
    · intro q hq
      obtain ⟨hw,hs⟩ := mem_filter.mp hq
      obtain ⟨hr,hp,hQ,hT⟩ := mem_filter.mp hw
      have hP : (forms n q (companion i)).primeFactorsList.length ≤ 2 := by
        fin_cases i
        · exact hp.2
        · exact hQ.2
        · exact hT.2
      have htwo : 1 < forms n q (companion i) := by fin_cases i <;> simp [companion,forms]
      obtain ⟨p,hp',he⟩ := prime_square_of_P2 htwo hP hs
      have hu := (Chen39SymmetricSquareSieve.forms_range hr (companion i)).2
      rw [he] at hu
      exact mem_image.mpr ⟨p,Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr hu,hp'⟩,he.symm⟩
    · intro x hx y hy he
      exact Chen39SymmetricSquareSieve.forms_injective (mem_filter.mp (mem_filter.mp hx).1).1
        (mem_filter.mp (mem_filter.mp hy).1).1 (companion i) he
  calc _ ≤ (univ.biUnion F).card := card_le_card cover
       _ ≤ ∑ i : Fin 3,(F i).card := card_biUnion_le
       _ ≤ ∑ _i : Fin 3,R.card := sum_le_sum (fun i _ => hc i)
       _ = _ := by simp [R,Nat.primesLE_card_eq_primeCounting]

theorem witness_budget (n : ℕ) :
    (witnesses n).card ≤ (withoutSquare n).card+3*Nat.primeCounting (Nat.sqrt (n+8)) := by
  have h : witnesses n ⊆ withoutSquare n ∪ withSquare n := by
    intro q hq
    by_cases hs : ∀ i : Fin 3, Squarefree (forms n q (companion i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hs⟩)
    · push Not at hs
      exact mem_union_right _ (mem_filter.mpr ⟨hq,hs⟩)
  exact (card_le_card h).trans ((card_union_le (withoutSquare n) (withSquare n)).trans
    (Nat.add_le_add_left (count_with_square n) _))

#print axioms count_with_square
#print axioms witness_budget

end
end Chen39TrueSquareBudget
