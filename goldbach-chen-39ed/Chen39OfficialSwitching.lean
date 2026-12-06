import Conjectures.TwinPrimes.ShiftedChenSwitching
import Mathlib.Tactic.Tauto

/-! The official weighted switching inequality with the entire genuine right
pair as a mask. An extra term restores every legitimate squareful left companion. -/
namespace Chen39OfficialSwitching

open Finset
open scoped Classical
noncomputable section

def chen (p : ℕ) : Prop := p.Prime ∧ (p+2).primeFactorsList.length ≤ 2

def rightOK (n p : ℕ) : Prop := chen (n-p) ∧ chen (n-p+6)

def rightWeight (n p : ℕ) : ℝ := if rightOK n p then 1 else 0

def leftPrimes (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime

def representations (n : ℕ) : Finset ℕ := (leftPrimes n).filter fun p =>
  (p+2).primeFactorsList.length ≤ 2 ∧ rightOK n p

def squareContribution (n : ℕ) : ℕ := ((representations n).filter fun p =>
  ¬ Squarefree (p+2)).card

def rough (n z : ℕ) : Finset ℕ := (leftPrimes n).filter fun p =>
  ∀ q : ℕ, q.Prime → q ∣ p+2 → z≤q

def threeFactors (z y t : ℕ) : Prop := ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
    z≤a ∧ a<y ∧ y≤b ∧ b≤c ∧ t=a*b*c

def switchingSum (n z y : ℕ) : ℝ :=
  let S := rough n z
  (∑ p∈S,rightWeight n p) -
    (1/2:ℝ)*(∑ q∈(Ico z y).filter Nat.Prime, ∑ p∈S.filter (fun p => q ∣ p+2),rightWeight n p) -
    (1/2:ℝ)*(∑ p∈S.filter (fun p => threeFactors z y (p+2)),rightWeight n p) -
    (∑ p∈S.filter (fun p => ¬ Squarefree (p+2)),rightWeight n p)

theorem mem_representations {n p : ℕ} : p∈representations n ↔
    p≤n ∧ chen p ∧ chen (n-p) ∧ chen (n-p+6) := by
  constructor
  · intro hp
    obtain ⟨hleft,hlen,hr⟩ := mem_filter.mp hp
    obtain ⟨hbound,hprime⟩ := mem_filter.mp hleft
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hbound),⟨hprime,hlen⟩,hr⟩
  · rintro ⟨hbound,⟨hprime,hlen⟩,hr⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hbound),hprime⟩,hlen,hr⟩

private theorem split_mass (n : ℕ) :
    (∑ p∈(leftPrimes n).filter (fun p => Squarefree (p+2) ∧ (p+2).primeFactorsList.length≤2),
        rightWeight n p) + (squareContribution n:ℝ) = (representations n).card := by
  let clean := (representations n).filter fun p => Squarefree (p+2)
  have he : ((leftPrimes n).filter fun p => Squarefree (p+2) ∧
       (p+2).primeFactorsList.length≤2).filter (rightOK n) = clean := by
    ext p
    simp only [clean,representations,mem_filter]
    tauto
  simp only [rightWeight,Finset.sum_boole,he]
  exact_mod_cast Finset.card_filter_add_card_filter_not (s:=representations n) (p:=fun p => Squarefree (p+2))

/-- All sieve terms refer to the same n and the same genuine right pair. -/
theorem lower {n z y : ℕ} (hz : 2≤z) (hzy : z≤y) (hlarge : n+2<y^3) :
    switchingSum n z y + (squareContribution n:ℝ) ≤ (representations n).card := by
  have hshift (p : ℕ) (hp : p≤n) : 1*(p:ℤ)+2<(y:ℤ)^3 := by
    have h' : p+2<y^3 := by omega
    simpa only [one_mul] using (show (p:ℤ)+2 < (y:ℤ)^3 by exact_mod_cast h')
  have h := Conjectures.TwinPrimes.ShiftedChenSwitching 1 2 n z y (rightWeight n)
    (Or.inl rfl) hz hzy hshift (fun p => by unfold rightWeight; split <;> norm_num)
  have hF (p : ℕ) : (1*(p:ℤ)+2).toNat=p+2 := by omega
  have hP (p : ℕ) : (p.Prime ∧ (2:ℤ)≤1*(p:ℤ)+2) ↔ p.Prime :=
    ⟨And.left,fun hp => ⟨hp,by omega⟩⟩
  dsimp only at h
  simp only [hF,hP] at h
  rw [←split_mass n]
  apply add_le_add _ le_rfl
  unfold switchingSum rough leftPrimes threeFactors
  convert h using 1
  congr! 12

theorem witness_of_positive {n z y : ℕ} (hz : 2≤z) (hzy : z≤y) (hlarge : n+2<y^3)
    (h : 0<switchingSum n z y+(squareContribution n:ℝ)) :
    ∃ p≤n, chen p ∧ chen (n-p) ∧ chen (n-p+6) := by
  have hc : (0:ℝ)<(representations n).card := h.trans_le (lower hz hzy hlarge)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hc)
  exact ⟨p,mem_representations.mp hp⟩

#print axioms lower
#print axioms witness_of_positive

end
end Chen39OfficialSwitching
