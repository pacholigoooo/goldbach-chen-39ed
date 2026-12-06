import Chen39CaiSlidingEight
import Chen39CaiCappedCount
import Chen39P10ShapeTrims

namespace Chen39CaiSlidingBudget

open Finset Filter Chen39CaiSlidingEight Chen39CaiCappedCount Chen39CaiPhysicalPointwise
open Chen39P11QuotientOmega Chen39P10ShapeTrims Chen39OddBuchstabCuts
open Chen39CofactorChenCore Chen39TrueChenShiftTransfer
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open ChenAllResidueRows (stripFive)
open Chen39CaiPointwise (indicator)
open scoped Classical Topology
noncomputable section

open private choose_mass_of_large from Chen39P11QuotientOmega
open private rough_filter rough_mono card_filter_or_le card_after_filter from Chen39P10ShapeTrims

theorem net_certificate :
    let net : ℚ := 3 * 24287 / 10000 + 15988 / 10000 + 1871 / 10000 + 4474 / 10000 -
      38071 / 10000 - 31119 / 10000 -
      (136075 / 100000) * (7836 / 10000 + 7544 / 10000 + 2 * 10993 / 100000 +
        69 / 10000 + 416 / 10000) -
      (424 / 1000) * (257 / 1000)
    net = 3342763 / 100000000 ∧ 4 * (83 / 10000) < net - 6 / 1000000 := by
  norm_num

def succeeds (q : ℕ) : Prop :=
  (q + 2).primeFactorsList.length ≤ 2 ∧ (q + 6).primeFactorsList.length ≤ 11

def badTail (X q : ℕ) : ℕ :=
  indicator (11 < (q + 6).primeFactorsList.length) * tail shiftedCuts (exponents X (q + 2))

theorem log_weighted_original {X : ℕ} {D : ℝ} (hX : 32 ≤ X) (hD : D ≤ 19 / 40)
    (Q : Finset ℕ) (hWindow : Q ⊆ Ioc (5 * X / 6) (7 * X / 8))
    (hSq : ∀ q ∈ Q, Squarefree (q + 2))
    (hCut : ∀ q ∈ Q, ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13) :
    logMass Q (fun q => positive shiftedCuts D (exponents X (q + 2))) ≤
    logMass Q (fun q => debit shiftedCuts D (exponents X (q + 2))) + logMass Q (badTail X) +
      4 * Real.log (X : ℝ) * ((Q.filter succeeds).card : ℝ) := by
  have hLogNN (q : ℕ) (hq : q ∈ Q) : 0 ≤ Real.log (q : ℝ) := by
    have hp := (mem_Ioc.mp (hWindow hq)).1
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hLogUp (q : ℕ) (hq : q ∈ Q) : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := by
    have hp := mem_Ioc.mp (hWindow hq)
    exact Real.log_le_log (by exact_mod_cast (show 0 < q by omega))
      (by exact_mod_cast (show q ≤ X by omega))
  let Good := Q.filter succeeds
  have hGood : (∑ q ∈ Q, Real.log (q : ℝ) * (indicator (succeeds q) : ℝ)) ≤
      Real.log (X : ℝ) * (Good.card : ℝ) := calc
    _ = ∑ q ∈ Good, Real.log (q : ℝ) := by
      dsimp only [Good]
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases h : succeeds q <;> simp [indicator, h]
    _ ≤ ∑ _q ∈ Good, Real.log (X : ℝ) :=
      sum_le_sum (fun q hq => hLogUp q (mem_filter.mp hq).1)
    _ = _ := by simp [mul_comm]
  have hPoint (q : ℕ) (hq : q ∈ Q) :
      (positive shiftedCuts D (exponents X (q + 2)) : ℝ) ≤
      (debit shiftedCuts D (exponents X (q + 2)) : ℝ) + (badTail X q : ℝ) +
        4 * (indicator (succeeds q) : ℝ) := by
    have h := pointwise_original (C := shiftedCuts) hX (hWindow hq) hD (hSq q hq) (hCut q hq) 11
    have hTail : indicator ((q + 2).primeFactorsList.length ≤ 2 ∧
        11 < (q + 6).primeFactorsList.length) * tail shiftedCuts (exponents X (q + 2)) ≤ badTail X q := by
      unfold badTail indicator
      split <;> split <;> omega
    have h' : positive shiftedCuts D (exponents X (q + 2)) ≤
        debit shiftedCuts D (exponents X (q + 2)) + badTail X q + 4 * indicator (succeeds q) := by
      dsimp only at h
      dsimp [succeeds]
      omega
    exact_mod_cast h'
  unfold logMass
  calc
    _ ≤ ∑ q ∈ Q, Real.log (q : ℝ) * ((debit shiftedCuts D (exponents X (q + 2)) : ℝ) +
        (badTail X q : ℝ) + 4 * (indicator (succeeds q) : ℝ)) :=
      sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hPoint q hq) (hLogNN q hq))
    _ = (∑ q ∈ Q, Real.log (q : ℝ) * (debit shiftedCuts D (exponents X (q + 2)) : ℝ)) +
        (∑ q ∈ Q, Real.log (q : ℝ) * (badTail X q : ℝ)) +
        4 * (∑ q ∈ Q, Real.log (q : ℝ) * (indicator (succeeds q) : ℝ)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGood (by norm_num))

theorem quotient_moment_debit {G : Finset ℕ} (a : ℕ → ℕ) {H M : ℝ} (hH : 1 ≤ H)
    (hMoment : (∑ q ∈ G, ((a q).choose 12 : ℝ)) ≤ 4 * M * H ^ 12 / (Nat.factorial 12 : ℝ)) :
    ((G.filter (fun q => twelveCut H ≤ a q)).card : ℝ) ≤ M / 1024 := by
  let K := twelveCut H
  let count := (G.filter fun q => K ≤ a q).card
  let R := H ^ 12 / (Nat.factorial 12 : ℝ)
  have hR : 0 < R := div_pos (pow_pos (zero_lt_one.trans_le hH) _) (by positivity)
  have hSub : K + 1 - 12 = ⌈2 * H⌉₊ := by dsimp [K, twelveCut]; omega
  have hChoose := Nat.pow_le_choose (α := ℝ) 12 K
  rw [hSub] at hChoose
  have hBinom : (4096 : ℝ) * R ≤ (K.choose 12 : ℝ) := calc
    _ = (2 * H) ^ 12 / (Nat.factorial 12 : ℝ) := by dsimp [R]; ring
    _ ≤ ((⌈2 * H⌉₊ : ℕ) : ℝ) ^ 12 / (Nat.factorial 12 : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (Nat.le_ceil (2 * H)) _) (by positivity)
    _ ≤ _ := hChoose
  have hMul : (4096 * (count : ℝ)) * R ≤ (4 * M) * R := calc
    _ = (count : ℝ) * (4096 * R) := by ring
    _ ≤ (count : ℝ) * (K.choose 12 : ℝ) := mul_le_mul_of_nonneg_left hBinom (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ G, ((a q).choose 12 : ℝ) := choose_mass_of_large a K 12
    _ ≤ _ := by simpa only [R, mul_div_assoc] using hMoment
  have h := le_of_mul_le_mul_right hMul hR
  change (count : ℝ) ≤ M / 1024
  linarith only [h]

theorem wheel_stock_of_budget {X n Z a b : ℕ} {D M : ℝ} (hX : 480 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (ha : a = 11 ∨ a = 47)
    (hD : D ≤ 19 / 40) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, OriginalRow X n Z a q) (hWheel : ∀ q ∈ Q, q % 1050 = b)
    (hBudget :
      logMass Q (fun q => debit shiftedCuts D (exponents X (q + 2))) +
        logMass Q (badTail X) + 4 * Real.log (X : ℝ) * ((83 / 10000) * M) ≤
      logMass Q (fun q => positive shiftedCuts D (exponents X (q + 2))))
    (hMoment :
      let H := 1 + Real.log (1 / (48 * certifiedEta))
      let T := ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊
      (∑ q ∈ Q.filter succeeds, (((bandFactors Z T (stripFive (q + 8))).card.choose 12 : ℕ) : ℝ)) ≤
        4 * M * H ^ 12 / (Nat.factorial 12 : ℝ)) :
    ((83 / 10000 - 1 / 1024) * M) ≤
      ((roughFiber X n Z (wheelRights a b X Z)).card : ℝ) := by
  let G := Q.filter succeeds
  let H := 1 + Real.log (1 / (48 * certifiedEta))
  let tags (q : ℕ) := (bandFactors Z ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊ (stripFive (q + 8))).card
  have hSq (q : ℕ) (hq : q ∈ Q) : Squarefree (q + 2) := by
    apply (hQ q hq).rightSquarefree.squarefree_of_dvd
    refine ⟨q * ((q + 6) * (q + 8)), ?_⟩
    unfold Chen39OneSidedSquarefree.rightProduct
    ring
  have hCut (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ (q + 2).primeFactors) : X ≤ r ^ 13 :=
    (hQ q hq).cutTwo.trans (Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
        (Nat.dvd_of_mem_primeFactors hr)) _)
  have hW := log_weighted_original (by omega : 32 ≤ X) hD Q
    (fun q hq => (hQ q hq).window) hSq hCut
  have hCount : (83 / 10000) * M ≤ (G.card : ℝ) := by
    have hBound := hBudget.trans hW
    have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    apply le_of_mul_le_mul_left _ (show 0 < 4 * Real.log (X : ℝ) by positivity)
    change _ + _ + 4 * Real.log (X : ℝ) * ((83 / 10000) * M) ≤
      _ + _ + 4 * Real.log (X : ℝ) * (G.card : ℝ) at hBound
    linarith only [hBound]
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg (by norm_num [certifiedEta]))
  have hBad := quotient_moment_debit tags hH hMoment
  have hKeep : ((83 / 10000 - 1 / 1024) * M) ≤
      ((G.filter (fun q => tags q < twelveCut H)).card : ℝ) := by
    have hPart : ((G.filter (fun q => tags q < twelveCut H)).card : ℝ) +
        ((G.filter (fun q => twelveCut H ≤ tags q)).card : ℝ) = G.card := by
      exact_mod_cast (by
        simpa only [not_lt] using G.card_filter_add_card_filter_not (fun q => tags q < twelveCut H))
    linarith only [hCount, hBad, hPart]
  refine hKeep.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨hqG, hTags⟩ := mem_filter.mp hq
  obtain ⟨hqQ, hTwo, hSix⟩ := mem_filter.mp hqG
  have h := hQ q hqQ
  let g := stripFive (q + 8)
  have hDiv : g ∣ q + 8 := ChenSquareTailLarge.stripFive_dvd _
  have hDivRight : q + 8 ∣ Chen39OneSidedSquarefree.rightProduct q := by
    refine ⟨(q * (q + 2)) * (q + 6), ?_⟩
    unfold Chen39OneSidedSquarefree.rightProduct
    ring
  have hSqG := h.rightSquarefree.squarefree_of_dvd (hDiv.trans hDivRight)
  have hHi := (mem_Ioc.mp h.window).2
  have hgX : g < X := (Nat.le_of_dvd (by omega : 0 < q + 8) hDiv).trans_lt (by omega)
  have hOmega := omega_le_127_of_twelfth_survivor hSqG hgX log_bound_at_certified_eta
    (by simpa only [tags, band_factors_eq_small_of_clean h.cleanQuotient] using hTags)
  have hMem := mem_rough_of_capped_row hX hn h.window ha h.residue ⟨h.prime, hTwo⟩ hSix
    h.cutTwo h.cutSix hOmega h.rightSquarefree h.cleanQ h.cleanTwo h.cleanSix h.cleanQuotient
    h.cleanLeft h.cleanLeftTwo
  obtain ⟨hRight, hLeft⟩ := mem_filter.mp hMem
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hRight, hWheel q hqQ⟩, hLeft⟩

def retainedRights (P : ℕ → ℕ → Prop) (a b X Z : ℕ) : Finset ℕ :=
  (narrowRights a b X Z).filter fun q => ¬ P X q

theorem card_after_debits {P : ℕ → ℕ → Prop} {a b X n Z : ℕ} {M extra kept : ℝ}
    (hM : 0 ≤ M)
    (hRatio : kept ≤ 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - extra)
    (hRows :
      let S := roughFiber X n Z (wheelRights a b X Z)
      let F := roughFiber X n Z (finalRights a b X Z)
      let A := roughFiber X n Z (narrowRights a b X Z)
      (83 / 10000 - 1 / 1024) * M ≤ (S.card : ℝ) ∧
        ((S.filter fun q => ¬ raisedCut X q).card : ℝ) ≤ 8 * M / 100000 ∧
        ((S.filter (balancedOdd X)).card : ℝ) ≤ M / 2000 ∧
        ((S.filter (highOdd X)).card : ℝ) ≤ 2 * M / 100000 ∧
        ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 ∧
        ((F.filter (leastBand X)).card : ℝ) ≤ 292 * M / 100000 ∧
        ((F.filter (topPairBands X)).card : ℝ) ≤ 75 * M / 100000 ∧
        ((F.filter (manySmallFactors X)).card : ℝ) ≤ 2 * M / 100000 ∧
        ((A.filter (P X)).card : ℝ) ≤ extra * M) :
    kept * M ≤ ((roughFiber X n Z (retainedRights P a b X Z)).card : ℝ) := by
  let S := roughFiber X n Z (wheelRights a b X Z)
  let T := roughFiber X n Z (trimmedRights a b X Z)
  let F := roughFiber X n Z (finalRights a b X Z)
  let A := roughFiber X n Z (narrowRights a b X Z)
  obtain ⟨hMass, hRaise, hBalanced, hHigh, hMax, hLeast, hPair, hSmall, hDebit⟩ := hRows
  have hT : ((83 / 10000 - 1 / 1024) * M) - 3 * M / 5000 ≤ (T.card : ℝ) :=
    card_after_odd_bands hMass hRaise hBalanced hHigh
  have hTS : T ⊆ S := rough_mono (filter_subset ..)
  have hMaxT : ((T.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 := by
    have hSub := filter_subset_filter (p := maxBandDebit X) hTS
    exact (Nat.cast_le.mpr (card_le_card hSub)).trans hMax
  have hF : ((83 / 10000 - 1 / 1024) * M) - 3 * M / 5000 - 73 * M / 100000 ≤ (F.card : ℝ) := by
    change _ ≤ ((roughFiber X n Z ((trimmedRights a b X Z).filter (fun q => ¬ maxBandDebit X q))).card : ℝ)
    rw [rough_filter]
    exact card_after_filter T (maxBandDebit X) hT hMaxT
  have hShape : ((F.filter (removedShape X)).card : ℝ) ≤ (292 + 75 + 2) * M / 100000 := by
    have hUnion := card_filter_or_le F (leastBand X) (fun q => topPairBands X q ∨ manySmallFactors X q)
    have hTail := card_filter_or_le F (topPairBands X) (manySmallFactors X)
    have hEq : F.filter (removedShape X) =
        F.filter (fun q => leastBand X q ∨ topPairBands X q ∨ manySmallFactors X q) := by
      ext q
      simp only [mem_filter, removedShape]
    rw [hEq]
    linarith only [hUnion, hTail, hLeast, hPair, hSmall]
  have hA : ((83 / 10000 - 1 / 1024) * M) - 3 * M / 5000 - 73 * M / 100000 -
      (292 + 75 + 2) * M / 100000 ≤ (A.card : ℝ) := by
    dsimp only [A, narrowRights]
    rw [rough_filter]
    exact card_after_filter F (removedShape X) hF hShape
  unfold retainedRights
  rw [rough_filter]
  have hKeep := card_after_filter A (P X) hA hDebit
  refine (mul_le_mul_of_nonneg_right hRatio hM).trans ?_
  convert hKeep using 1
  ring

theorem retained_subset_shift (P : ℕ → ℕ → Prop) (a b X Z : ℕ) :
    retainedRights P a b X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (narrower_subset_shift a b X Z)

theorem retained_relative_supply {P : ℕ → ℕ → Prop} {a b : ℕ} {targets : ℕ → Finset ℕ}
    {c kept : ℝ} (hc : 0 < c) (hKept : 0 < kept) (M : ℕ → ℕ → ℝ)
    (hCount : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let Z := powerFloor X certifiedEta
      c * (X : ℝ) * density (rightRoots n) Z ≤ M X n ∧
        kept * M X n ≤ ((roughFiber X n Z (retainedRights P a b X Z)).card : ℝ)) :
    RelativeRoughSupply certifiedEta targets (retainedRights P a b) := by
  refine ⟨kept * c, mul_pos hKept hc, ?_⟩
  filter_upwards [hCount] with X hX
  intro n hn Z
  obtain ⟨hScale, hFiber⟩ := hX n hn
  calc
    _ = kept * (c * (X : ℝ) * density (rightRoots n) Z) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hScale hKept.le).trans hFiber

theorem narrow_and_wide_reserves :
    (22 / 10000 : ℚ) < 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - 8 / 100000 ∧
    (153 / 100000 : ℚ) < 83 / 10000 - 1 / 1024 - 3 / 5000 -
      73 / 100000 - (292 + 75 + 2) / 100000 - 77 / 100000 := by
  norm_num

#print axioms net_certificate
#print axioms log_weighted_original
#print axioms quotient_moment_debit
#print axioms wheel_stock_of_budget
#print axioms card_after_debits
#print axioms retained_relative_supply
#print axioms narrow_and_wide_reserves

end
end Chen39CaiSlidingBudget
