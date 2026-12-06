import Chen39CofactorP3HighLarge

/-! Finite inputs for the factor-marking proof. The relative P₃₄ supply is
an explicit premise of the Lean transfer. Its analytic estimate is
proved separately using the five-segment sieve and colored BV sums. -/

namespace Chen39CofactorP3PlusTwoFactorBudget

open Finset Filter
open Chen39CofactorP3HighResult Chen39CofactorP3HighRough Chen39CofactorP3HighSquarefree
open Chen39CofactorP4Hybrid Chen39CofactorChenCore Chen39CofactorChenSquarefree
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel ChenNearRightProductSquarefree
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology
noncomputable section

theorem numeric_debit_margin :
    (1 + 1/10000 : ℝ) * (39/4)^4/(24*23*22*21) < 3544/100000 ∧
    (357/10000 : ℝ)-81/10^6-3544/100000 > 1/10000 := by norm_num

theorem product_mark_numeric_margin :
    (1+1/10000 : ℝ)*((417/40)^4+4*(347/500)*(417/40)^3)/(24*17850) < 3492/100000 ∧
    (357/10000 : ℝ)-81/10^6-3492/100000 > 1/2000 := by norm_num

theorem five_mark_numeric_margin :
    (1+1/10000 : ℝ)*((417/40)^5+5*(347/500)*(417/40)^4)/(120*46376) < 295/10000 ∧
    (357/10000 : ℝ)-81/10^6-295/10000 > 1/200 := by norm_num

theorem reciprocal_cut_certificate : Real.log (454400/27 : ℝ) < 39/4 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  exact lt_of_lt_of_le (show (454400/27 : ℝ) <
    ∑ j ∈ range 19, (39/4 : ℝ)^j/(j.factorial:ℝ) by
      norm_num [sum_range_succ,Nat.factorial_succ])
    (Real.sum_le_exp_of_nonneg (by norm_num) 19)

def markedFactors (B y v : ℕ) : Finset ℕ :=
  v.primeFactors.filter fun r => y < r ∧ r < B^4

/-- At least 10,626 actual four-subsets of the factors strictly below B^4. -/
theorem four_marks_of_fifty_factors {B y v : ℕ} (hB : 2 ≤ B)
    (hSize : v < B^108) (hSF : Squarefree v)
    (hClean : ∀ r ∈ v.primeFactors, y<r)
    (hΩ : 50 ≤ v.primeFactorsList.length) :
    10626 ≤ (markedFactors B y v).card.choose 4 := by
  let P := v.primeFactors
  let L := P.filter (fun r => r < B^4)
  let H := P.filter (fun r => ¬r < B^4)
  have hList : v.primeFactorsList.toFinset = P := by
    ext r
    simp only [P,List.mem_toFinset,Nat.mem_primeFactorsList hSF.ne_zero,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1,h.2,hSF.ne_zero⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have hP : 50 ≤ P.card := by
    rw [← hList,List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hSF.ne_zero).mp hSF)]
    exact hΩ
  have hH : H.card ≤ 26 := by
    by_contra! h
    have hSub : H ⊆ P := filter_subset _ _
    have hWhole : P.prod id = v := Nat.prod_primeFactors_of_squarefree hSF
    have hD : H.prod id ∣ v := (prod_dvd_prod_of_subset _ _ id hSub).trans
      (by rw [hWhole])
    have hUpper : ∏ r ∈ H,r ≤ v := Nat.le_of_dvd (Nat.pos_of_ne_zero hSF.ne_zero) hD
    have hLower : (B^4)^H.card ≤ ∏ r ∈ H,r := by
      rw [← prod_const]
      exact Finset.prod_le_prod (fun r hr => le_of_not_gt (mem_filter.mp hr).2)
    have hPower : B^108 ≤ (B^4)^H.card := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact hSize.not_ge (hPower.trans (hLower.trans hUpper))
  have hLH : L.card+H.card=P.card := card_filter_add_card_filter_not (s:=P) (fun r => r < B^4)
  have hL : 24≤L.card := by omega
  have hSame : markedFactors B y v = L := by
    ext r
    simp only [markedFactors,L,P,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hClean r h.1,h.2⟩⟩
  rw [hSame]
  exact (show 10626 ≤ (24:ℕ).choose 4 from by decide).trans (Nat.choose_le_choose 4 hL)

/-- Pointwise factorial-moment debit for an arbitrary nonnegative weight. -/
theorem fourth_moment_debit {A : Finset ℕ} {w : ℕ → ℝ} {L : ℕ → ℕ} {bad : ℕ → Prop}
    (hw : ∀ u ∈ A, 0 ≤ w u)
    (hBad : ∀ u ∈ A, bad u → 24 ≤ L u) :
    (10626 : ℝ) * ∑ u ∈ A.filter bad,w u ≤
      ∑ u ∈ A,w u * ((L u).choose 4:ℝ) := by
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro u hu
  split_ifs with h
  · rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hw u hu)
    exact_mod_cast (show 10626 ≤ (24:ℕ).choose 4 from by decide).trans
      (Nat.choose_le_choose 4 (hBad u hu h))
  · simpa only [mul_zero] using mul_nonneg (hw u hu) (Nat.cast_nonneg _)

def cappedRight (X Z : ℕ) : Finset ℕ :=
  (rightHigh X Z).filter fun q => (q+2).primeFactorsList.length ≤ 34

theorem capped_subset (X Z : ℕ) : cappedRight X Z ⊆ cofactorRight X Z :=
  (filter_subset _ _).trans (rightHigh_subset X Z)

def CappedSupply : Prop := RelativeRoughSupply (lowExponent 140) hardTargets cappedRight

theorem squarefree_capped_transfer (hSupply : CappedSupply) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X (lowExponent 140)
        let w := smallCut (3*scale X) Q
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let S := chenFiber X T w (cappedRight X Z)
            let G := S.filter (fun q => Squarefree (fullProduct T q))
            c*(X:ℝ)*density (rightRoots T) w ≤ (G.card:ℝ) ∧ (S.card:ℝ)/2 ≤ (G.card:ℝ) :=
  squarefree_chen_fibers_of_relative_supply (lowExponent_pos 140)
    (by norm_num [lowExponent]) capped_subset hSupply

#print axioms numeric_debit_margin
#print axioms product_mark_numeric_margin
#print axioms five_mark_numeric_margin
#print axioms reciprocal_cut_certificate
#print axioms four_marks_of_fifty_factors
#print axioms fourth_moment_debit
#print axioms squarefree_capped_transfer

end
end Chen39CofactorP3PlusTwoFactorBudget
