import Chen39P11QuotientOmega

/-! Finite certificates for removing the balanced odd Buchstab regions and
raising the least-factor cutoff in the original P₁₁ stock. The physical sieve
bounds enter the count lemma as hypotheses. -/

namespace Chen39OddBuchstabCuts

open Finset Filter Chen39P11QuotientOmega Chen39TrueChenShiftTransfer
open Chen39CofactorChenCore ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical
noncomputable section

/-- Each entry gives a factor count, followed by the numerator and
denominator of the lower exponent used for the balanced region. -/
def oddBands : Finset (ℕ × ℕ × ℕ) :=
  {(3, 49, 150), (5, 13, 80), (7, 1, 10), (9, 1, 15), (11, 1, 22)}

def balancedCoefficient (k : ℕ) (a : ℚ) : ℚ :=
  let slack := 1 - (k : ℚ) * a
  slack ^ (k - 1) / ((k.factorial : ℚ) * ((k - 1).factorial : ℚ) *
    a ^ (k - 1) * (a + slack))

theorem balanced_certificate :
    (131 / 1000 : ℚ) * (∑ b ∈ oddBands,
      balancedCoefficient b.1 ((b.2.1 : ℚ) / (b.2.2 : ℚ))) < 1 / 2000 := by
  norm_num [oddBands, balancedCoefficient, Finset.sum_insert, Nat.factorial]

theorem dickman_ratio_certificate :
    let h : ℚ := 24999 / 100000
    let b : ℚ := 1 / 13
    let L : ℚ := 347 / 500
    ((19 / 40 : ℚ) * (1 / 40 : ℚ)) /
      (4 * h * b * (3 - 2 * L - (11 / 4 - 2 * L) / (h / b))) < 13 / 100 := by
  norm_num

theorem initial_band_certificate :
    (4 : ℚ) * ((500009 / 100000000 : ℚ) / (1 / 200 : ℚ) - 1) = 9 / 125000 := by
  norm_num

theorem high_band_certificate :
    (∑ j ∈ ({2, 4, 6, 8, 10} : Finset ℕ), (4 : ℚ) * (3 / 1000) ^ j / j.factorial) <
      19 / 1000000 := by
  norm_num [Finset.sum_insert, Nat.factorial]

theorem joint_budget_certificate :
    (8 / 5000 : ℚ) < (104 / 10000) / 4 - 1 / 1024 ∧
      (1 / 4000 : ℚ) < 8 / 5000 - (8 / 100000 + 1 / 2000 + 2 / 100000 + 73 / 100000) := by
  norm_num

theorem one_add_sum_le_prod {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u) :
    1 + l.sum ≤ (l.map fun u => 1 + u).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := hl x (List.mem_cons_self ..)
    have hl' : ∀ u ∈ l, 0 ≤ u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hs : 0 ≤ l.sum := List.sum_nonneg hl'
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 + (x + l.sum) ≤ (1 + x) * (1 + l.sum) := by nlinarith [mul_nonneg hx hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hl') (by positivity)

def raisedCut (X q : ℕ) : Prop :=
  (X : ℝ) ^ (500009 / 100000000 : ℝ) ≤ ((q + 6).minFac : ℝ)

def balancedOdd (X q : ℕ) : Prop :=
  ∃ b ∈ oddBands, (q + 6).primeFactorsList.length = b.1 ∧
    X ^ b.2.1 ≤ (q + 6).minFac ^ b.2.2

def highExponent (k : ℕ) : ℝ := 1 - ((k : ℝ) - 1) / 200 - 3 / 200000

def highOdd (X q : ℕ) : Prop :=
  ∃ b ∈ oddBands, (q + 6).primeFactorsList.length = b.1 ∧
    ∃ r ∈ (q + 6).primeFactors, (X : ℝ) ^ highExponent b.1 < (r : ℝ)

def wheelRights (a b X Z : ℕ) : Finset ℕ :=
  (cappedP11Rights a 127 X Z).filter fun q => q % 1050 = b

def trimmedRights (a b X Z : ℕ) : Finset ℕ :=
  (wheelRights a b X Z).filter fun q => raisedCut X q ∧ ¬ balancedOdd X q ∧ ¬ highOdd X q

def maxLowerExponent : ℕ → ℝ
  | 3 => 338 / 1000
  | 5 => 224 / 1000
  | 7 => 184 / 1000
  | 9 => 164 / 1000
  | 11 => 159 / 1000
  | _ => 0

def maxBandDebit (X q : ℕ) : Prop :=
  (∃ b ∈ oddBands, (q + 6).primeFactorsList.length = b.1 ∧
    ∀ r ∈ (q + 6).primeFactors, (r : ℝ) ≤ (X : ℝ) ^ maxLowerExponent b.1) ∨
  ((q + 6).primeFactorsList.length = 11 ∧
    ∃ r ∈ (q + 6).primeFactors, (X : ℝ) ^ (17 / 20 : ℝ) < (r : ℝ))

def finalRights (a b X Z : ℕ) : Finset ℕ :=
  (trimmedRights a b X Z).filter fun q => ¬ maxBandDebit X q

theorem factor_threshold_iff {X r u v : ℕ} (hv : 0 < v) :
    (X : ℝ) ^ ((u : ℝ) / (v : ℝ)) ≤ (r : ℝ) ↔ X ^ u ≤ r ^ v := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg X) _) (Nat.cast_nonneg r) hv']
  rw [← Real.rpow_mul (Nat.cast_nonneg X), div_mul_cancel₀ _ hv'.ne',
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

theorem trimmed_subset_shift (a b X Z : ℕ) : trimmedRights a b X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans ((filter_subset ..).trans (capped_rights_subset ..))

theorem final_subset_shift (a b X Z : ℕ) : finalRights a b X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (trimmed_subset_shift ..)

theorem prime_shift_mem_final {a b X Z q : ℕ} (hX : 1 ≤ X)
    (hq : q ∈ wheelRights a b X Z) (hp : (q + 6).Prime) : q ∈ finalRights a b X Z := by
  have hBase := (mem_filter.mp hq).1
  have hWindow := (mem_filter.mp (capped_rights_subset a 127 X Z hBase)).2.1
  have hHalf : X ≤ 2 * (q + 6) := by
    have hLo := (mem_Ioc.mp hWindow).1
    omega
  have hSq : X ^ 1 ≤ (q + 6) ^ 2 := by
    rw [pow_one, pow_two]
    exact hHalf.trans (Nat.mul_le_mul_right (q + 6) (by omega))
  have hRoot := (factor_threshold_iff (by decide : 0 < 2)).mpr hSq
  have hRealX : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hRaise : raisedCut X q := by
    unfold raisedCut
    rw [hp.minFac_eq]
    exact (Real.rpow_le_rpow_of_exponent_le hRealX (by norm_num)).trans hRoot
  have hOmega : (q + 6).primeFactorsList.length = 1 := by
    simp [Nat.primeFactorsList_prime hp]
  have hOdd (c : ℕ × ℕ × ℕ) (hc : c ∈ oddBands) :
      (q + 6).primeFactorsList.length ≠ c.1 := by
    rw [hOmega]
    simp only [oddBands, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hq, hRaise, ?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc, hk, _⟩
    exact hOdd c hc hk
  · rintro ⟨c, hc, hk, _⟩
    exact hOdd c hc hk
  · rintro (⟨c, hc, hk, _⟩ | ⟨hk, _⟩)
    · exact hOdd c hc hk
    · omega

theorem trims_persist_in_chen_fiber {a b X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (trimmedRights a b X Z)) :
    q ∈ chenFiber X n w (cappedP11Rights a 127 X Z) ∧
      q % 1050 = b ∧
      (X : ℝ) ^ (500009 / 100000000 : ℝ) ≤ ((q + 6).minFac : ℝ) ∧
      ∀ c ∈ oddBands, (q + 6).primeFactorsList.length = c.1 →
        ((q + 6).minFac : ℝ) < (X : ℝ) ^ ((c.2.1 : ℝ) / (c.2.2 : ℝ)) ∧
          ∀ r ∈ (q + 6).primeFactors, (r : ℝ) ≤ (X : ℝ) ^ highExponent c.1 := by
  obtain ⟨hRight, hLocal⟩ := mem_filter.mp hq
  obtain ⟨hWheel, hRaise, hBalance, hHigh⟩ := mem_filter.mp hRight
  obtain ⟨hBase, hClass⟩ := mem_filter.mp hWheel
  refine ⟨mem_filter.mpr ⟨hBase, hLocal⟩, hClass, hRaise, ?_⟩
  intro c hc hk
  have hv : 0 < c.2.2 := by
    simp only [oddBands, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨lt_of_not_ge (fun h => hBalance ⟨c, hc, hk, (factor_threshold_iff hv).mp h⟩),
    fun r hr => le_of_not_gt fun h => hHigh ⟨c, hc, hk, r, hr, h⟩⟩

theorem max_cuts_persist_in_chen_fiber {a b X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (finalRights a b X Z)) :
    q ∈ chenFiber X n w (trimmedRights a b X Z) ∧
      (∀ c ∈ oddBands, (q + 6).primeFactorsList.length = c.1 →
        ∃ r ∈ (q + 6).primeFactors, (X : ℝ) ^ maxLowerExponent c.1 < (r : ℝ)) ∧
      ((q + 6).primeFactorsList.length = 11 →
        ∀ r ∈ (q + 6).primeFactors, (r : ℝ) ≤ (X : ℝ) ^ (17 / 20 : ℝ)) := by
  obtain ⟨hRight, hLocal⟩ := mem_filter.mp hq
  obtain ⟨hBase, hMax⟩ := mem_filter.mp hRight
  refine ⟨mem_filter.mpr ⟨hBase, hLocal⟩, ?_, ?_⟩
  · intro c hc hk
    have hNot : ¬ ∀ r ∈ (q + 6).primeFactors, (r : ℝ) ≤ (X : ℝ) ^ maxLowerExponent c.1 :=
      fun h => hMax (Or.inl ⟨c, hc, hk, h⟩)
    push Not at hNot
    exact hNot
  · exact fun hk r hr => le_of_not_gt (fun h => hMax (Or.inr ⟨hk, r, hr, h⟩))

private theorem card_filter_of_three_debits (S : Finset ℕ) (A B C : ℕ → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] {L M : ℝ}
    (hMass : L ≤ (S.card : ℝ))
    (hA : ((S.filter A).card : ℝ) ≤ 8 * M / 100000)
    (hB : ((S.filter B).card : ℝ) ≤ M / 2000)
    (hC : ((S.filter C).card : ℝ) ≤ 2 * M / 100000) :
    L - 3 * M / 5000 ≤ ((S.filter fun q => ¬ A q ∧ ¬ B q ∧ ¬ C q).card : ℝ) := by
  let P (q : ℕ) := ¬ A q ∧ ¬ B q ∧ ¬ C q
  have hReject : S.filter (fun q => ¬ P q) = (S.filter A ∪ S.filter B) ∪ S.filter C := by
    ext q
    simp only [P, mem_union, mem_filter]
    tauto
  have hSum := S.card_filter_add_card_filter_not P
  have hSumR : ((S.filter P).card : ℝ) + ((S.filter fun q => ¬ P q).card : ℝ) = S.card := by
    exact_mod_cast hSum
  have hUnion := (card_union_le (S.filter A ∪ S.filter B) (S.filter C)).trans
    (Nat.add_le_add_right (card_union_le (S.filter A) (S.filter B)) _)
  have hUnionR : ((S.filter fun q => ¬ P q).card : ℝ) ≤
      ((S.filter A).card : ℝ) + (S.filter B).card + (S.filter C).card := by
    rw [hReject]
    exact_mod_cast hUnion
  change L - 3 * M / 5000 ≤ ((S.filter P).card : ℝ)
  linarith

theorem card_after_odd_bands {a b X n Z : ℕ} {L M : ℝ}
    (hMass : L ≤ ((roughFiber X n Z (wheelRights a b X Z)).card : ℝ))
    (hInitial : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (fun q => ¬ raisedCut X q)).card : ℝ) ≤ 8 * M / 100000)
    (hBalanced : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (balancedOdd X)).card : ℝ) ≤ M / 2000)
    (hHigh : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (highOdd X)).card : ℝ) ≤ 2 * M / 100000) :
    L - 3 * M / 5000 ≤ ((roughFiber X n Z (trimmedRights a b X Z)).card : ℝ) := by
  let S := roughFiber X n Z (wheelRights a b X Z)
  let P (q : ℕ) := ¬ ¬ raisedCut X q ∧ ¬ balancedOdd X q ∧ ¬ highOdd X q
  have hKeep : roughFiber X n Z (trimmedRights a b X Z) = S.filter P := by
    ext q
    simp only [S, P, roughFiber, trimmedRights, mem_filter, not_not, and_assoc, and_comm, and_left_comm]
  rw [hKeep]
  exact card_filter_of_three_debits S (fun q => ¬ raisedCut X q) (balancedOdd X) (highOdd X)
    hMass hInitial hBalanced hHigh

theorem card_after_all_bands {a b X n Z : ℕ} {M : ℝ}
    (hM : 0 ≤ M)
    (hMass : 8 * M / 5000 ≤ ((roughFiber X n Z (wheelRights a b X Z)).card : ℝ))
    (hInitial : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (fun q => ¬ raisedCut X q)).card : ℝ) ≤ 8 * M / 100000)
    (hBalanced : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (balancedOdd X)).card : ℝ) ≤ M / 2000)
    (hHigh : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (highOdd X)).card : ℝ) ≤ 2 * M / 100000)
    (hMax : (((roughFiber X n Z (wheelRights a b X Z)).filter
      (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000) :
    M / 4000 ≤ ((roughFiber X n Z (finalRights a b X Z)).card : ℝ) := by
  let S := roughFiber X n Z (trimmedRights a b X Z)
  have hKeep : roughFiber X n Z (finalRights a b X Z) = S.filter (fun q => ¬ maxBandDebit X q) := by
    ext q
    simp only [S, roughFiber, finalRights, mem_filter, and_assoc, and_comm, and_left_comm]
  have hCount : 8 * M / 5000 - 3 * M / 5000 ≤ (S.card : ℝ) :=
    card_after_odd_bands hMass hInitial hBalanced hHigh
  have hSmall : S.filter (maxBandDebit X) ⊆
      (roughFiber X n Z (wheelRights a b X Z)).filter (maxBandDebit X) := by
    intro q hq
    obtain ⟨hS, hMax⟩ := mem_filter.mp hq
    obtain ⟨hRight, hLocal⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(filter_subset ..) hRight, hLocal⟩, hMax⟩
  have hDebit : ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M / 100000 :=
    (Nat.cast_le.mpr (card_le_card hSmall)).trans hMax
  have hSum : ((S.filter (maxBandDebit X)).card : ℝ) +
      ((S.filter (fun q => ¬ maxBandDebit X q)).card : ℝ) = S.card := by
    exact_mod_cast S.card_filter_add_card_filter_not (maxBandDebit X)
  rw [hKeep]
  calc
    M / 4000 = (1 / 4000 : ℝ) * M := by ring
    _ ≤ (27 / 100000 : ℝ) * M := mul_le_mul_of_nonneg_right (by norm_num) hM
    _ ≤ _ := by linarith only [hCount, hDebit, hSum]

theorem final_relative_supply {a b : ℕ} {targets : ℕ → Finset ℕ} {m : ℝ}
    (hm : 0 < m) (M : ℕ → ℕ → ℝ)
    (hRows : ∀ᶠ X : ℕ in atTop, ∀ n ∈ targets X,
      let Z := powerFloor X certifiedEta
      let S := roughFiber X n Z (wheelRights a b X Z)
      0 ≤ M X n ∧ m * (X : ℝ) * density (rightRoots n) Z ≤ M X n ∧
        8 * M X n / 5000 ≤ (S.card : ℝ) ∧
        ((S.filter (fun q => ¬ raisedCut X q)).card : ℝ) ≤ 8 * M X n / 100000 ∧
        ((S.filter (balancedOdd X)).card : ℝ) ≤ M X n / 2000 ∧
        ((S.filter (highOdd X)).card : ℝ) ≤ 2 * M X n / 100000 ∧
        ((S.filter (maxBandDebit X)).card : ℝ) ≤ 73 * M X n / 100000) :
    RelativeRoughSupply certifiedEta targets (finalRights a b) := by
  refine ⟨m / 4000, by positivity, ?_⟩
  filter_upwards [hRows] with X hX
  intro n hn Z
  obtain ⟨hM, hScale, hMass, hEarly, hBalance, hHigh, hMax⟩ := hX n hn
  calc
    _ = (m * (X : ℝ) * density (rightRoots n) Z) / 4000 := by ring
    _ ≤ M X n / 4000 := by linarith
    _ ≤ _ := card_after_all_bands hM hMass hEarly hBalance hHigh hMax

theorem true_both_chen_of_final_supply {a b : ℕ} {targets : ℕ → Finset ℕ}
    (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hSupply : RelativeRoughSupply certifiedEta targets (finalRights a b)) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X certifiedEta
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤
              ((chenFiber X n w (finalRights a b X Z)).card : ℝ) :=
  true_both_chen_of_shift_supply (by norm_num [certifiedEta]) (by norm_num [certifiedEta])
    hTargets (final_subset_shift a b) hSupply

#print axioms balanced_certificate
#print axioms dickman_ratio_certificate
#print axioms initial_band_certificate
#print axioms high_band_certificate
#print axioms joint_budget_certificate
#print axioms one_add_sum_le_prod
#print axioms prime_shift_mem_final
#print axioms trims_persist_in_chen_fiber
#print axioms max_cuts_persist_in_chen_fiber
#print axioms card_after_odd_bands
#print axioms card_after_all_bands
#print axioms final_relative_supply
#print axioms true_both_chen_of_final_supply

end
end Chen39OddBuchstabCuts
