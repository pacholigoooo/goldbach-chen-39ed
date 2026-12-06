import Chen39CofactorParityP2
import Chen39DHRSevenTransfer

/-! Local integer and real checks for the switching and truncated moment
argument. The quantitative analytic right supply is a separate paper input. -/

namespace Chen39CofactorP2Moment

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39OneSideP2
open Chen39CofactorChenCore Chen39CofactorPrimeSieve Chen39CofactorParityP2
open Chen39DHRSevenTransfer ChenNearRightProductSquarefree
open scoped Classical Topology

noncomputable section

def rightSupport (X Z : ℕ) : Finset ℕ :=
  (p2Right X Z).filter fun q =>
    Clean (powerFloor X (91 / 1000)) (q + 6) ∧
    Clean (powerFloor X (7 / 2000)) (q + 2) ∧
    (q + 2).primeFactorsList.length ≤ 13

def MomentSupply (κ : ℝ) : Prop := RelativeRoughSupply κ hardTargets rightSupport

def witnesses (X T Z w : ℕ) : Finset ℕ :=
  squarefreeFiber X T w (rightSupport X Z)

private theorem support_subset_p2 (X Z : ℕ) : rightSupport X Z ⊆ p2Right X Z :=
  filter_subset _ _

private theorem support_subset (X Z : ℕ) : rightSupport X Z ⊆ cofactorRight X Z :=
  (support_subset_p2 X Z).trans (filter_subset _ _)

/-- The left transfer retains the two named factor bounds on the same right
endpoint and the full six-form squarefree condition. -/
theorem squarefree_two_thirteen_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSupply : MomentSupply κ) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := witnesses X T Z w
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (rightSupport X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) := by
  apply squarefree_transfer hκ hκ₁ _ _ _ hSupply
  · intro X Z q hq
    exact (mem_filter.mp (support_subset X Z hq)).1
  · intro X Z _ _ hw hq
    exact right_clean_of_cofactor hw (support_subset X Z hq)
  · intro X Z _ hq
    obtain ⟨_, _, _, _, _, hSF, _⟩ := mem_filter.mp (support_subset X Z hq)
    exact hSF

theorem witness_shape {X T Z w q : ℕ} (hq : q ∈ witnesses X T Z w) :
    let p := T - q
    p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
    IsChen p ∧ Clean w p ∧ Clean w (p + 2) ∧ Clean Z q ∧ q % 6 = 5 ∧
    (∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u) ∧
    Squarefree (fullProduct T q) ∧
    Clean (powerFloor X (91 / 1000)) (q + 6) ∧ Clean (powerFloor X (7 / 2000)) (q + 2) ∧
    (q + 6).primeFactorsList.length ≤ 2 ∧ (q + 2).primeFactorsList.length ≤ 13 := by
  obtain ⟨hqChen, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqF, hqT, hp, hChen, hp₀, hp₂⟩ := mem_filter.mp hqChen
  obtain ⟨hqP2, htClean, hvClean, hvCap⟩ := mem_filter.mp hqF
  obtain ⟨hqBase, htCap⟩ := mem_filter.mp hqP2
  obtain ⟨hqW, hqClean, _, _, _, _, hCofactor⟩ := mem_filter.mp hqBase
  have hSix : q % 6 = 5 := by
    obtain ⟨u, _, _, hu, _, hqu⟩ := hCofactor
    omega
  exact ⟨Nat.sub_add_cancel hqT, hp, hqW, hChen, hp₀, hp₂, hqClean, hSix,
    hCofactor, hSF, htClean, hvClean, htCap, hvCap⟩

/-- The five-mark penalty can be subtracted once on the original prime
sequence. It does not require an additional switched term. -/
theorem switch_joint_weight_le_indicator {B t v : ℕ} (hB : t ≤ B) (hSF : Squarefree t)
    {e : ℝ} (he : 0 ≤ e) (hReject : 13 < v.primeFactorsList.length → 1 ≤ e) :
    (1 : ℝ) - ((cubeMarks B t).card : ℝ) / 2 -
        (if SwitchedTriple B t then 1 else 0) / 2 - e ≤
      (if t.primeFactorsList.length ≤ 2 ∧ v.primeFactorsList.length ≤ 13 then 1 else 0) := by
  have ht := switch_weight_le_indicator hB hSF
  by_cases hv : v.primeFactorsList.length ≤ 13
  · simpa only [hv, and_true] using (sub_le_self _ he).trans ht
  · simp only [hv, and_false, ite_false]
    have hCap : (if t.primeFactorsList.length ≤ 2 then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    have hh := hReject (lt_of_not_ge hv)
    linarith only [ht.trans hCap, hh]

/-- The product cap makes the discarded five-element subsets intersect. -/
theorem over_budget_not_disjoint {α : Type*} [DecidableEq α]
    {s A B : Finset α} (x : α → ℝ)
    (hCard : s.card = 14) (hA : A ⊆ s) (hB : B ⊆ s) (hAc : A.card = 5) (hBc : B.card = 5)
    (hMin : ∀ i ∈ s, (7 / 2000 : ℝ) ≤ x i) (hSum : ∑ i ∈ s, x i ≤ 1)
    (hOverA : (493 / 1000 : ℝ) < ∑ i ∈ A, x i)
    (hOverB : (493 / 1000 : ℝ) < ∑ i ∈ B, x i) : ¬ Disjoint A B := by
  intro hDisj
  have hU := union_subset hA hB
  have hC : (A ∪ B).card = 10 := by rw [card_union_of_disjoint hDisj, hAc, hBc]
  have hRest : (s \ (A ∪ B)).card = 4 := by
    rw [card_sdiff_of_subset hU, hCard, hC]
  have hRestSum : (4 : ℝ) * (7 / 2000) ≤ ∑ i ∈ s \ (A ∪ B), x i := by
    calc
      _ = ∑ _i ∈ s \ (A ∪ B), (7 / 2000 : ℝ) := by
        simp only [sum_const, hRest, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ _ := sum_le_sum fun i hi => hMin i (mem_sdiff.mp hi).1
  have hPart := sum_sdiff hU (f := x)
  rw [sum_union hDisj] at hPart
  linarith only [hRestSum, hPart, hSum, hOverA, hOverB]

theorem truncated_five_threshold :
    (157 : ℝ) < 126 * (63 / 64)^5 +
      126 * (63 / 64)^4 * (14 - 1/(28 / 125) - 9*(63 / 64)) -
      715 * (1 - (493 / 1000)/(5*(28 / 125)))^5 := by
  norm_num

#print axioms squarefree_two_thirteen_transfer
#print axioms witness_shape
#print axioms switch_joint_weight_le_indicator
#print axioms over_budget_not_disjoint
#print axioms truncated_five_threshold

end
end Chen39CofactorP2Moment
