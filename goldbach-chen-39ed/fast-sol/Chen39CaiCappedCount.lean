import Chen39CaiPhysicalPointwise
import Chen39P11QuotientOmega
import ChenSquareTailLarge

/-! The actual signed mass and twelve-label estimates imply a lower count
in the same fixed right family used in the genuine left transfer. -/

namespace Chen39CaiCappedCount

open Finset Chen39CaiPointwise Chen39CaiPhysicalPointwise Chen39P11QuotientOmega
open Chen39CofactorChenCore Chen39TrueChenShiftTransfer
open ChenSquareSample ChenSquareSample.RoughModel ChenAllResidueRows
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open scoped Classical
noncomputable section

structure OriginalRow (X n Z a q : ℕ) : Prop where
  window : q ∈ Ioc (5 * X / 6) (7 * X / 8)
  residue : q % 150 = a
  prime : q.Prime
  cutTwo : X ≤ (q + 2).minFac ^ 13
  cutSix : X ≤ (q + 6).minFac ^ 200
  rightSquarefree : Squarefree (Chen39OneSidedSquarefree.rightProduct q)
  cleanQ : Clean Z q
  cleanTwo : Clean Z (q + 2)
  cleanSix : Clean Z (q + 6)
  cleanQuotient : Clean Z (stripFive (q + 8))
  cleanLeft : Clean Z (n - q)
  cleanLeftTwo : Clean Z (n - q + 2)

theorem capped_rough_fiber_of_weighted_budget {X n Z a : ℕ} {D M : ℝ}
    (hX : 480 ≤ X) (hn : n ∈ ChenPowerRows.window X) (ha : a = 11 ∨ a = 47)
    (hD : D ≤ 19 / 40) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, OriginalRow X n Z a q)
    (hBudget :
      let E (q : ℕ) := exponents X (q + 2)
      let Bad (q : ℕ) := indicator (11 < (q + 6).primeFactorsList.length) * tail (E q)
      logMass Q (fun q => debit D (E q)) + logMass Q Bad +
        4 * Real.log (X : ℝ) * (M / 500) ≤ logMass Q (fun q => positive D (E q)))
    (hMoment :
      let G := Q.filter (fun q => (q + 2).primeFactorsList.length ≤ 2 ∧
        (q + 6).primeFactorsList.length ≤ 11)
      let H := 1 + Real.log (1 / (48 * certifiedEta))
      let T := ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊
      (∑ q ∈ G, (((bandFactors Z T (stripFive (q + 8))).card.choose 12 : ℕ) : ℝ)) ≤
        4 * M * H ^ 12 / (Nat.factorial 12 : ℝ)) :
    M / 1000 ≤ ((roughFiber X n Z (cappedP11Rights a 127 X Z)).card : ℝ) := by
  let G := Q.filter (fun q => (q + 2).primeFactorsList.length ≤ 2 ∧
    (q + 6).primeFactorsList.length ≤ 11)
  have hSq2 (q : ℕ) (hq : q ∈ Q) : Squarefree (q + 2) := by
    apply (hQ q hq).rightSquarefree.squarefree_of_dvd
    refine ⟨q * ((q + 6) * (q + 8)), ?_⟩
    unfold Chen39OneSidedSquarefree.rightProduct
    ring
  have hCut (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ (q + 2).primeFactors) : X ≤ r ^ 13 :=
    (hQ q hq).cutTwo.trans (Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
        (Nat.dvd_of_mem_primeFactors hr)) _)
  have hW := log_weighted_original_right (by omega : 32 ≤ X) hD Q
    (fun q hq => (hQ q hq).window) hSq2 hCut 11
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hCount : M / 500 ≤ (G.card : ℝ) := by
    have h := hBudget.trans hW
    change _ + _ + 4 * Real.log (X : ℝ) * (M / 500) ≤
      _ + _ + 4 * Real.log (X : ℝ) * (G.card : ℝ) at h
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log (X : ℝ) by positivity)
    linarith only [h]
  have hShape (q : ℕ) (hq : q ∈ G) :
      let g := stripFive (q + 8); Squarefree g ∧ g < X ∧ Clean Z g := by
    intro g
    have hq' := hQ q (mem_filter.mp hq).1
    have hDiv : g ∣ q + 8 := ChenSquareTailLarge.stripFive_dvd _
    have hDivRight : q + 8 ∣ Chen39OneSidedSquarefree.rightProduct q := by
      refine ⟨(q * (q + 2)) * (q + 6), ?_⟩
      unfold Chen39OneSidedSquarefree.rightProduct
      ring
    have hHi := (mem_Ioc.mp hq'.window).2
    refine ⟨hq'.rightSquarefree.squarefree_of_dvd (hDiv.trans hDivRight), ?_, hq'.cleanQuotient⟩
    exact (Nat.le_of_dvd (by omega : 0 < q + 8) hDiv).trans_lt (by omega)
  have hCap := card_quotient_cap_of_twelfth_moment hShape hCount hMoment
  apply hCap.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hqG, hCapQ⟩ := mem_filter.mp hq
  obtain ⟨hqQ, hTwo, hSix⟩ := mem_filter.mp hqG
  have h := hQ q hqQ
  have hChen : IsChen q := ⟨h.prime, hTwo⟩
  exact mem_rough_of_capped_row hX hn h.window ha h.residue hChen hSix h.cutTwo h.cutSix
    hCapQ h.rightSquarefree h.cleanQ h.cleanTwo h.cleanSix h.cleanQuotient h.cleanLeft h.cleanLeftTwo

#print axioms capped_rough_fiber_of_weighted_budget

end
end Chen39CaiCappedCount
