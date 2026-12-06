import Chen39OddBuchstabCuts

/-! The strengthened P₁₁ budget pays three further geometric deletions from
the eleven-factor layer. Each deletion is a predicate of the same right
integer, so it stays in the fixed support of the left Chen transfer. -/

namespace Chen39P10ShapeTrims

open Finset Filter Chen39OddBuchstabCuts Chen39P11QuotientOmega
open Chen39TrueChenShiftTransfer Chen39CofactorChenCore
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical
noncomputable section

def leastBand (X q : ℕ) : Prop :=
  (q + 6).primeFactorsList.length = 11 ∧ ((q + 6).minFac : ℝ) < (X : ℝ) ^ (507 / 100000 : ℝ)

def largeFactors (X t : ℕ) (b : ℝ) : Finset ℕ :=
  t.primeFactors.filter fun r => (X : ℝ) ^ b < (r : ℝ)

def smallFactors (X t : ℕ) (b : ℝ) : Finset ℕ :=
  t.primeFactors.filter fun r => (r : ℝ) ≤ (X : ℝ) ^ b

def topPairBands (X q : ℕ) : Prop :=
  let t := q + 6
  let mid := largeFactors X t (7 / 50)
  let big := largeFactors X t (33 / 100)
  t.primeFactorsList.length = 11 ∧
    ((∀ r ∈ t.primeFactors, (r : ℝ) ≤ (X : ℝ) ^ (8 / 25 : ℝ)) ∧ mid.card ≤ 1 ∨
      (∃ r ∈ big, ∃ s ∈ big, r ≠ s ∧ (X : ℝ) ^ (21 / 25 : ℝ) < (r : ℝ) * (s : ℝ)) ∨
      ((∀ r ∈ t.primeFactors, (r : ℝ) ≤ (X : ℝ) ^ (17 / 100 : ℝ)) ∧ 2 ≤ mid.card))

def manySmallFactors (X q : ℕ) : Prop :=
  let t := q + 6
  t.primeFactorsList.length = 11 ∧
    (9 ≤ (smallFactors X t (29 / 2000)).card ∨ 10 ≤ (smallFactors X t (17 / 1000)).card)

def removedShape (X q : ℕ) : Prop := leastBand X q ∨ topPairBands X q ∨ manySmallFactors X q

def narrowRights (a b X Z : ℕ) : Finset ℕ :=
  (finalRights a b X Z).filter fun q => ¬ removedShape X q

theorem narrower_subset_shift (a b X Z : ℕ) : narrowRights a b X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (final_subset_shift ..)

theorem new_cuts_persist {a b X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (narrowRights a b X Z)) :
    q ∈ chenFiber X n w (finalRights a b X Z) ∧
      ((q + 6).primeFactorsList.length = 11 → (X : ℝ) ^ (507 / 100000 : ℝ) ≤ ((q + 6).minFac : ℝ)) ∧
      ¬ topPairBands X q ∧ ¬ manySmallFactors X q := by
  obtain ⟨hRight, hLocal⟩ := mem_filter.mp hq
  obtain ⟨hFinal, hCut⟩ := mem_filter.mp hRight
  refine ⟨mem_filter.mpr ⟨hFinal, hLocal⟩, ?_, ?_, ?_⟩
  · exact fun h11 => le_of_not_gt fun h => hCut (Or.inl ⟨h11, h⟩)
  · exact fun h => hCut (Or.inr (Or.inl h))
  · exact fun h => hCut (Or.inr (Or.inr h))

theorem prime_shift_mem_narrow {a b X Z q : ℕ} (hX : 1 ≤ X)
    (hq : q ∈ wheelRights a b X Z) (hp : (q + 6).Prime) : q ∈ narrowRights a b X Z := by
  have hCard : (q + 6).primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hp]
  refine mem_filter.mpr ⟨prime_shift_mem_final hX hq hp, ?_⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

private theorem rough_filter {X n Z : ℕ} (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    roughFiber X n Z (S.filter P) = (roughFiber X n Z S).filter P := by
  ext q
  simp only [roughFiber, mem_filter, and_assoc, and_left_comm, and_comm]

private theorem rough_mono {X n Z : ℕ} {S T : Finset ℕ} (h : S ⊆ T) :
    roughFiber X n Z S ⊆ roughFiber X n Z T := by
  intro q hq
  obtain ⟨hqS, hLocal⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨h hqS, hLocal⟩

private theorem card_filter_or_le (S : Finset ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((S.filter fun q => P q ∨ Q q).card : ℝ) ≤ (S.filter P).card + (S.filter Q).card := by
  have hEq : (S.filter fun q => P q ∨ Q q) = S.filter P ∪ S.filter Q := by
    ext q
    simp only [mem_filter, mem_union]
    tauto
  rw [hEq]
  exact_mod_cast card_union_le (S.filter P) (S.filter Q)

private theorem card_after_filter (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] {L U : ℝ}
    (hL : L ≤ (S.card : ℝ)) (hU : ((S.filter P).card : ℝ) ≤ U) :
    L - U ≤ ((S.filter fun q => ¬ P q).card : ℝ) := by
  have hSum : ((S.filter P).card : ℝ) + ((S.filter fun q => ¬ P q).card : ℝ) = S.card := by
    exact_mod_cast S.card_filter_add_card_filter_not P
  linarith only [hSum, hL, hU]

theorem sharpened_budget_certificate :
    let net : ℚ := 3 * 24287 / 10000 + 15343 / 10000 + 2194 / 10000 + 4427 / 10000 -
      38071 / 10000 - 31119 / 10000 -
      (1362 / 1000) * (784 / 1000 + 721 / 1000 + 94 / 10000 + 484 / 10000 + 22 / 100) -
      (424 / 1000) * (257 / 1000)
    26 / 1000 < net - 6 / 1000000 ∧
      (1 / 2000 : ℚ) < 65 / 10000 - 1 / 1024 - (133 + 292 + 75 + 2) / 100000 := by
  norm_num

theorem least_band_certificate :
    (13 / 100 : ℚ) * (1588 / 1000) *
      (199 / (1 / (507 / 100000 : ℚ) - 1) - 1) < 291 / 100000 := by
  norm_num

theorem card_after_shape_cuts {a b X n Z : ℕ} {M : ℝ}
    (hM : 0 ≤ M)
    (hRows :
      let S := roughFiber X n Z (wheelRights a b X Z)
      let F := roughFiber X n Z (finalRights a b X Z)
      (65 / 10000 - 1 / 1024) * M ≤ (S.card : ℝ) ∧
        ((S.filter fun q => ¬ raisedCut X q).card : ℝ) ≤ 8 * M / 100000 ∧
        ((S.filter (balancedOdd X)).card : ℝ) ≤ M / 2000 ∧
        ((S.filter (highOdd X)).card : ℝ) ≤ 2 * M / 100000 ∧
        ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 ∧
        ((F.filter (leastBand X)).card : ℝ) ≤ 292 * M / 100000 ∧
        ((F.filter (topPairBands X)).card : ℝ) ≤ 75 * M / 100000 ∧
        ((F.filter (manySmallFactors X)).card : ℝ) ≤ 2 * M / 100000) :
    M / 2000 ≤ ((roughFiber X n Z (narrowRights a b X Z)).card : ℝ) := by
  let S := roughFiber X n Z (wheelRights a b X Z)
  let T := roughFiber X n Z (trimmedRights a b X Z)
  let F := roughFiber X n Z (finalRights a b X Z)
  obtain ⟨hMass, hRaise, hBalanced, hHigh, hMax, hLeast, hPair, hSmall⟩ := hRows
  have hT : ((65 / 10000 - 1 / 1024) * M) - 3 * M / 5000 ≤ (T.card : ℝ) :=
    card_after_odd_bands hMass hRaise hBalanced hHigh
  have hTS : T ⊆ S := rough_mono (filter_subset ..)
  have hMaxT : ((T.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 := by
    have hSub : T.filter (maxBandDebit X) ⊆ S.filter (maxBandDebit X) := by
      intro q hq
      obtain ⟨hqt, hqMax⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hTS hqt, hqMax⟩
    exact (Nat.cast_le.mpr (card_le_card hSub)).trans hMax
  have hCountF : ((65 / 10000 - 1 / 1024) * M) - 3 * M / 5000 - 73 * M / 100000 ≤ (F.card : ℝ) := by
    change _ ≤ ((roughFiber X n Z ((trimmedRights a b X Z).filter (fun q => ¬ maxBandDebit X q))).card : ℝ)
    rw [rough_filter]
    exact card_after_filter T (maxBandDebit X) hT hMaxT
  have hShape : ((F.filter (removedShape X)).card : ℝ) ≤ (292 + 75 + 2) * M / 100000 := by
    have h1 := card_filter_or_le F (leastBand X) (fun q => topPairBands X q ∨ manySmallFactors X q)
    have h2 := card_filter_or_le F (topPairBands X) (manySmallFactors X)
    have hEq : F.filter (removedShape X) =
        F.filter (fun q => leastBand X q ∨ topPairBands X q ∨ manySmallFactors X q) := by
      ext q
      simp only [mem_filter, removedShape]
    rw [hEq]
    linarith only [hLeast, hPair, hSmall, h1, h2]
  unfold narrowRights
  rw [rough_filter]
  have hAll := card_after_filter F (removedShape X) hCountF hShape
  exact (show M / 2000 ≤ _ by linarith only [hM]).trans hAll

theorem narrower_relative_supply {a b : ℕ} {targets : ℕ → Finset ℕ} {m : ℝ}
    (hm : 0 < m) (M : ℕ → ℕ → ℝ)
    (hRows : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let Z := powerFloor X certifiedEta
      let S := roughFiber X n Z (wheelRights a b X Z)
      let F := roughFiber X n Z (finalRights a b X Z)
      0 ≤ M X n ∧ m * (X : ℝ) * density (rightRoots n) Z ≤ M X n ∧
        (65 / 10000 - 1 / 1024) * M X n ≤ (S.card : ℝ) ∧
        ((S.filter fun q => ¬ raisedCut X q).card : ℝ) ≤ 8 * M X n / 100000 ∧
        ((S.filter (balancedOdd X)).card : ℝ) ≤ M X n / 2000 ∧
        ((S.filter (highOdd X)).card : ℝ) ≤ 2 * M X n / 100000 ∧
        ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M X n / 100000 ∧
        ((F.filter (leastBand X)).card : ℝ) ≤ 292 * M X n / 100000 ∧
        ((F.filter (topPairBands X)).card : ℝ) ≤ 75 * M X n / 100000 ∧
        ((F.filter (manySmallFactors X)).card : ℝ) ≤ 2 * M X n / 100000) :
    RelativeRoughSupply certifiedEta targets (narrowRights a b) := by
  refine ⟨m / 2000, by positivity, ?_⟩
  filter_upwards [hRows] with X hX
  intro n hn Z
  obtain ⟨hM, hScale, hAll⟩ := hX n hn
  calc
    _ = (m * (X : ℝ) * density (rightRoots n) Z) / 2000 := by ring
    _ ≤ M X n / 2000 := by linarith only [hScale]
    _ ≤ _ := card_after_shape_cuts hM hAll

theorem true_both_chen_of_narrower_supply {a b : ℕ} {targets : ℕ → Finset ℕ}
    (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hSupply : RelativeRoughSupply certifiedEta targets (narrowRights a b)) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X certifiedEta
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤
              ((chenFiber X n w (narrowRights a b X Z)).card : ℝ) :=
  true_both_chen_of_shift_supply (by norm_num [certifiedEta]) (by norm_num [certifiedEta])
    hTargets (narrower_subset_shift a b) hSupply

#print axioms new_cuts_persist
#print axioms prime_shift_mem_narrow
#print axioms sharpened_budget_certificate
#print axioms least_band_certificate
#print axioms card_after_shape_cuts
#print axioms narrower_relative_supply
#print axioms true_both_chen_of_narrower_supply

end
end Chen39P10ShapeTrims
