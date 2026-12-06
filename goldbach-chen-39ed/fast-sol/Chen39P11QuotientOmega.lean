import Chen39TrueChenShiftTransfer
import ChenPrimorialCutoffLimit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Chen39P11QuotientOmega

open Finset Filter Chen39CofactorChenCore Chen39TrueChenShiftTransfer
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly
open ChenAllResidueRows (stripFive)
open scoped Classical Topology
noncomputable section

def smallFactors (T t : ℕ) : Finset ℕ := t.primeFactors.filter (fun r => r ≤ T)

def eightCut (H : ℝ) : ℕ := 7 + ⌈3 * H⌉₊

def twelveCut (H : ℝ) : ℕ := 11 + ⌈2 * H⌉₊

def quotientCap (η : ℝ) : ℕ := 37 + ⌈3 * (1 + Real.log (1 / (32 * η)))⌉₊

def certifiedEta : ℝ := 4 / 10 ^ 17

private theorem choose_mass_of_large {A : Finset ℕ} (a : ℕ → ℕ) (K m : ℕ) :
    ((A.filter (fun q => K ≤ a q)).card : ℝ) * (K.choose m : ℝ) ≤
      ∑ q ∈ A, ((a q).choose m : ℝ) := by
  calc
    _ = ∑ _q ∈ A.filter (fun q => K ≤ a q), (K.choose m : ℝ) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ A.filter (fun q => K ≤ a q), ((a q).choose m : ℝ) :=
      sum_le_sum (fun q hq => by exact_mod_cast Nat.choose_le_choose m (mem_filter.mp hq).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)

private theorem card_after_binomial_moment {A : Finset ℕ} (a : ℕ → ℕ) {m : ℕ} {c H M : ℝ}
    (hm : 1 ≤ m) (hc : 0 ≤ c) (hBudget : 4000 ≤ c ^ m)
    (hH : 1 ≤ H) (hCount : M / 500 ≤ (A.card : ℝ))
    (hMoment : (∑ q ∈ A, ((a q).choose m : ℝ)) ≤ 4 * M * H ^ m / (m.factorial : ℝ)) :
    M / 1000 ≤ ((A.filter (fun q => a q < m - 1 + ⌈c * H⌉₊)).card : ℝ) := by
  let K := m - 1 + ⌈c * H⌉₊
  let b := (A.filter (fun q => K ≤ a q)).card
  let R := H ^ m / (m.factorial : ℝ)
  have hR : 0 < R := div_pos (pow_pos (zero_lt_one.trans_le hH) _) (by positivity)
  have hSub : K + 1 - m = ⌈c * H⌉₊ := by dsimp [K]; omega
  have hBino := Nat.pow_le_choose (α := ℝ) m K
  rw [hSub] at hBino
  have hExp : (c * H) ^ m / (m.factorial : ℝ) ≤ (K.choose m : ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc (zero_le_one.trans hH))
      (Nat.le_ceil (c * H)) _) (by positivity)).trans hBino
  have hCompare : (4000 : ℝ) * R ≤ (K.choose m : ℝ) := by
    calc
      _ ≤ c ^ m * R := mul_le_mul_of_nonneg_right hBudget hR.le
      _ = (c * H) ^ m / (m.factorial : ℝ) := by rw [mul_pow]; exact (mul_div_assoc ..).symm
      _ ≤ _ := hExp
  have hBadMul : (4000 * (b : ℝ)) * R ≤ (4 * M) * R := calc
    _ = (b : ℝ) * (4000 * R) := by ring
    _ ≤ (b : ℝ) * (K.choose m : ℝ) := mul_le_mul_of_nonneg_left hCompare (Nat.cast_nonneg _)
    _ ≤ ∑ q ∈ A, ((a q).choose m : ℝ) := choose_mass_of_large a K m
    _ ≤ 4 * M * H ^ m / (m.factorial : ℝ) := hMoment
    _ = (4 * M) * R := by dsimp [R]; ring
  have hBad : 4000 * (b : ℝ) ≤ 4 * M := le_of_mul_le_mul_right hBadMul hR
  have hPart : ((A.filter (fun q => a q < K)).card : ℝ) + b = A.card := by
    exact_mod_cast (show (A.filter (fun q => a q < K)).card + b = A.card by
      simpa only [b, not_lt] using card_filter_add_card_filter_not (s := A) (fun q => a q < K))
  change M / 1000 ≤ ((A.filter (fun q => a q < K)).card : ℝ)
  linarith only [hPart, hCount, hBad]

theorem card_after_eighth_moment {A : Finset ℕ} (a : ℕ → ℕ) {H M : ℝ}
    (hH : 1 ≤ H) (hCount : M / 500 ≤ (A.card : ℝ))
    (hMoment : (∑ q ∈ A, ((a q).choose 8 : ℝ)) ≤ 4 * M * H ^ 8 / (Nat.factorial 8 : ℝ)) :
    M / 1000 ≤ ((A.filter (fun q => a q < eightCut H)).card : ℝ) :=
  card_after_binomial_moment a (m := 8) (c := 3) (by decide) (by norm_num) (by norm_num)
    hH hCount hMoment

theorem card_after_twelfth_moment {A : Finset ℕ} (a : ℕ → ℕ) {H M : ℝ}
    (hH : 1 ≤ H) (hCount : M / 500 ≤ (A.card : ℝ))
    (hMoment : (∑ q ∈ A, ((a q).choose 12 : ℝ)) ≤ 4 * M * H ^ 12 / (Nat.factorial 12 : ℝ)) :
    M / 1000 ≤ ((A.filter (fun q => a q < twelveCut H)).card : ℝ) :=
  card_after_binomial_moment a (m := 12) (c := 2) (by decide) (by norm_num) (by norm_num)
    hH hCount hMoment

private theorem omega_le_small_add_of_lt_pow {t T k : ℕ} (hSq : Squarefree t)
    (hSize : t < (T + 1) ^ (k + 1)) :
    t.primeFactorsList.length ≤ (smallFactors T t).card + k := by
  let big := t.primeFactors.filter (fun r => ¬r ≤ T)
  have hBigSub : big ⊆ t.primeFactors := filter_subset _ _
  have hDvd : big.prod id ∣ t := (prod_dvd_prod_of_subset _ _ id hBigSub).trans (Nat.prod_primeFactors_dvd t)
  have hBound : (T + 1) ^ big.card ≤ t := calc
    _ = ∏ _r ∈ big, (T + 1) := by simp
    _ ≤ big.prod id := prod_le_prod (fun r hr => Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hr).2))
    _ ≤ _ := Nat.le_of_dvd (Nat.pos_of_ne_zero hSq.ne_zero) hDvd
  have hBig : big.card ≤ k := by
    by_contra! h
    exact (not_le_of_gt hSize)
      ((Nat.pow_le_pow_right (Nat.succ_pos T) (Nat.succ_le_of_lt h)).trans hBound)
  have hPart : (smallFactors T t).card + big.card = t.primeFactors.card :=
    card_filter_add_card_filter_not (s := t.primeFactors) (fun r => r ≤ T)
  have hLength : t.primeFactorsList.length = t.primeFactors.card := by
    rw [← Nat.toFinset_factors, List.card_toFinset, hSq.nodup_primeFactorsList.dedup]
  omega

theorem omega_le_small_add_power_cut {X t m : ℕ} (hm : 0 < m) (hSq : Squarefree t) (ht : t < X) :
    t.primeFactorsList.length ≤ (smallFactors ⌊(X : ℝ) ^ (1 / (m : ℝ))⌋₊ t).card + (m - 1) := by
  let T := ⌊(X : ℝ) ^ (1 / (m : ℝ))⌋₊
  have hR : (X : ℝ) ^ (1 / (m : ℝ)) ≤ ((T + 1 : ℕ) : ℝ) := by
    simpa only [T, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (m : ℝ)))).le
  have hExp : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
  have hEq : ((X : ℝ) ^ (1 / (m : ℝ))) ^ m = (X : ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X), hExp, Real.rpow_one]
  have hBound : X ≤ (T + 1) ^ m := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg X) _) hR m
    rw [hEq] at h
    exact_mod_cast h
  apply omega_le_small_add_of_lt_pow hSq
  rw [Nat.sub_add_cancel hm]
  exact ht.trans_le hBound

theorem omega_le_quotient_cap_of_eighth_survivor {η : ℝ} {X t : ℕ} (hSq : Squarefree t) (ht : t < X)
    (hSmall : (smallFactors ⌊(X : ℝ) ^ (1 / 32 : ℝ)⌋₊ t).card <
      eightCut (1 + Real.log (1 / (32 * η)))) : t.primeFactorsList.length ≤ quotientCap η := by
  have h := omega_le_small_add_power_cut (m := 32) (by decide) hSq ht
  norm_num at h
  unfold eightCut at hSmall
  unfold quotientCap
  omega

theorem omega_le_127_of_twelfth_survivor {H : ℝ} {X t : ℕ} (hSq : Squarefree t) (ht : t < X)
    (hH : H ≤ 35)
    (hSmall : (smallFactors ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊ t).card < twelveCut H) :
    t.primeFactorsList.length ≤ 127 := by
  have h := omega_le_small_add_power_cut (m := 48) (by decide) hSq ht
  norm_num at h
  have hCeil : ⌈2 * H⌉₊ ≤ 70 := Nat.ceil_le.mpr (by norm_num; linarith only [hH])
  unfold twelveCut at hSmall
  omega

theorem log_bound_at_certified_eta : 1 + Real.log (1 / (48 * certifiedEta)) ≤ 35 := by
  have hFive : Real.log (5 / 4 : ℝ) ≤ 0.225 := by
    have h := Real.log_div_le_sum_range_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 1
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hThree : (0.4 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have h := Real.lt_log_one_add_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  rw [show 1 / (48 * certifiedEta) = (2 : ℝ) ^ 44 * (5 / 4 : ℝ) ^ 17 / (3 / 2) by
    norm_num [certifiedEta],
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9, hFive, hThree]

def bandFactors (Z T t : ℕ) : Finset ℕ := t.primeFactors.filter (fun r => Z < r ∧ r ≤ T)

theorem band_factors_eq_small_of_clean {Z T t : ℕ} (hClean : Clean Z t) :
    bandFactors Z T t = smallFactors T t := by
  ext r
  simp only [bandFactors, smallFactors, mem_filter]
  constructor
  · rintro ⟨hr, _, hT⟩
    exact ⟨hr, hT⟩
  · rintro ⟨hr, hT⟩
    refine ⟨hr, ?_, hT⟩
    by_contra! hZ
    exact hClean r (Nat.mem_primesLE.mpr ⟨hZ, Nat.prime_of_mem_primeFactors hr⟩)
      (Nat.dvd_of_mem_primeFactors hr)

/-- Apply the twelve-label moment on the actual cut to the very same
candidates counted in the lower bound. -/
theorem card_quotient_cap_of_twelfth_moment {A : Finset ℕ} {X Z : ℕ} {M : ℝ}
    (hShape : ∀ q ∈ A, let g := stripFive (q + 8); Squarefree g ∧ g < X ∧ Clean Z g)
    (hCount : M / 500 ≤ (A.card : ℝ))
    (hMoment : let H := 1 + Real.log (1 / (48 * certifiedEta))
      let T := ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊
      (∑ q ∈ A, (((bandFactors Z T (stripFive (q + 8))).card.choose 12 : ℕ) : ℝ)) ≤
        4 * M * H ^ 12 / (Nat.factorial 12 : ℝ)) :
    M / 1000 ≤ ((A.filter (fun q => (stripFive (q + 8)).primeFactorsList.length ≤ 127)).card : ℝ) := by
  let H := 1 + Real.log (1 / (48 * certifiedEta))
  let T := ⌊(X : ℝ) ^ (1 / 48 : ℝ)⌋₊
  let a (q : ℕ) := (bandFactors Z T (stripFive (q + 8))).card
  have hH : 1 ≤ H := by
    unfold H
    exact le_add_of_nonneg_right (Real.log_nonneg (by norm_num [certifiedEta]))
  have hSurvive := card_after_twelfth_moment a hH hCount hMoment
  apply hSurvive.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hqA, hqa⟩ := mem_filter.mp hq
  obtain ⟨hSq, hX, hClean⟩ := hShape q hqA
  refine mem_filter.mpr ⟨hqA, omega_le_127_of_twelfth_survivor hSq hX log_bound_at_certified_eta ?_⟩
  simpa only [a, T, H, band_factors_eq_small_of_clean hClean] using hqa

/-- The two factor cutoffs and the quotient budget are all properties of the
right integer, so the same support can enter the genuine left Chen transfer. -/
def cappedP11Rights (a K X Z : ℕ) : Finset ℕ :=
  (factorCutRights 11 200 X Z).filter (fun q =>
    q % 150 = a ∧ X ≤ (q + 2).minFac ^ 13 ∧
      (stripFive (q + 8)).primeFactorsList.length ≤ K ∧ Squarefree (Chen39OneSidedSquarefree.rightProduct q))

theorem capped_rights_subset (a K X Z : ℕ) : cappedP11Rights a K X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (factor_cut_subset ..)

theorem mem_rough_of_capped_row {a K X n Z q : ℕ} (hX : 480 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8))
    (ha : a = 11 ∨ a = 47) (hMod : q % 150 = a)
    (hChen : IsChen q) (h11 : (q + 6).primeFactorsList.length ≤ 11)
    (h13 : X ≤ (q + 2).minFac ^ 13) (h200 : X ≤ (q + 6).minFac ^ 200)
    (hOmega : (stripFive (q + 8)).primeFactorsList.length ≤ K)
    (hSq : Squarefree (Chen39OneSidedSquarefree.rightProduct q))
    (hq₀ : Clean Z q) (hq₂ : Clean Z (q + 2)) (hq₆ : Clean Z (q + 6))
    (hg : Clean Z (stripFive (q + 8))) (hp₀ : Clean Z (n - q)) (hp₂ : Clean Z (n - q + 2)) :
    q ∈ roughFiber X n Z (cappedP11Rights a K X Z) := by
  have hTarget := mem_Icc.mp (mem_filter.mp hn).1
  obtain ⟨hqN, hqBlock, hpBlock⟩ := narrow_row_geometry hX ⟨by omega, hTarget.2⟩ hq
  have hRes : q % 150 = 47 ∨ q % 150 = 11 := by rw [hMod]; exact ha.symm
  have hShift : q ∈ shiftRights 11 X Z :=
    mem_filter.mpr ⟨hqBlock, hq, hRes, hChen, h11, hq₀, hq₂, hq₆, hg⟩
  exact mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hShift, h200⟩, hMod, h13, hOmega, hSq⟩,
      hqN, hpBlock, hp₀, hp₂⟩

theorem same_q_cutoffs_of_mem {a K X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (cappedP11Rights a K X Z)) :
    IsChen (n - q) ∧ IsChen q ∧ q % 150 = a ∧
      X ≤ (q + 2).minFac ^ 13 ∧ X ≤ (q + 6).minFac ^ 200 ∧
      (q + 6).primeFactorsList.length ≤ 11 ∧ (stripFive (q + 8)).primeFactorsList.length ≤ K ∧
      Squarefree (Chen39OneSidedSquarefree.rightProduct q) := by
  have hWitness := same_q_membership (chen_fiber_mono (capped_rights_subset ..) hq)
  obtain ⟨_, _, _, hLeft, hRight, _, _, hOmega, _, _, _⟩ := hWitness
  obtain ⟨hCut, hClass, h13, hg, hSq⟩ := mem_filter.mp (mem_filter.mp hq).1
  exact ⟨hLeft, hRight, hClass, h13, (factor_cut_membership hCut).2, hOmega, hg, hSq⟩

/-- Restoring the original shift adds exactly the forced factor of five
on the row congruent to 47. -/
theorem raw_q8_factor_bound {a K X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (cappedP11Rights a K X Z)) :
    (q + 8).primeFactorsList.length ≤ K + (if a = 47 then 1 else 0) := by
  obtain ⟨hCut, hClass, _, hg, _⟩ := mem_filter.mp (mem_filter.mp hq).1
  have hRes : q % 150 = 47 ∨ q % 150 = 11 := (mem_filter.mp (factor_cut_membership hCut).1).2.2.1
  have hFive : 5 ∣ q + 8 ↔ a = 47 := by
    rw [← hClass]
    exact (row_five_arithmetic hRes).2.1
  by_cases h5 : 5 ∣ q + 8
  · rw [ite_eq_left (hFive.mp h5),
      ChenPrimorialCutoffLimit.omega_eq_div_five_add_one (by omega : 0 < q + 8) h5]
    exact Nat.add_le_add_right (by simpa only [stripFive, ite_eq_left h5] using hg) 1
  · simpa only [ite_eq_right (fun ha => h5 (hFive.mpr ha)), add_zero] using
      (show (q + 8).primeFactorsList.length ≤ K from by
        simpa only [stripFive, ite_eq_right h5] using hg)

theorem raw_q8_le_128_of_capped_127 {a X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (cappedP11Rights a 127 X Z)) :
    (q + 8).primeFactorsList.length ≤ 128 ∧
      (a = 11 → (q + 8).primeFactorsList.length ≤ 127) := by
  have h := raw_q8_factor_bound hq
  constructor
  · split at h <;> omega
  · intro ha
    subst a
    simpa using h

theorem true_both_chen_of_capped_supply (a : ℕ) {targets : ℕ → Finset ℕ}
    (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    (hSupply : RelativeRoughSupply certifiedEta targets (cappedP11Rights a 127)) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X certifiedEta
        let w := smallCut (3 * scale X) Q
        5 ≤ w ∧ ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ targets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤
              ((chenFiber X n w (cappedP11Rights a 127 X Z)).card : ℝ) :=
  true_both_chen_of_shift_supply (by norm_num [certifiedEta]) (by norm_num [certifiedEta])
    hTargets (capped_rights_subset a 127) hSupply

/-- Both mod-150 choices are locally compatible with the left shifts in the
overlap class n congruent to 3 modulo 5. -/
theorem both_five_branches_at_three {n q : ℕ} (hn : n % 5 = 3) (hq : q ≤ n)
    (ha : q % 150 = 11 ∨ q % 150 = 47) :
    (n - q) % 5 ≠ 0 ∧ (n - q + 2) % 5 ≠ 0 := by
  rcases ha with ha | ha <;> omega

#print axioms card_after_eighth_moment
#print axioms card_after_twelfth_moment
#print axioms omega_le_quotient_cap_of_eighth_survivor
#print axioms omega_le_127_of_twelfth_survivor
#print axioms log_bound_at_certified_eta
#print axioms card_quotient_cap_of_twelfth_moment
#print axioms mem_rough_of_capped_row
#print axioms same_q_cutoffs_of_mem
#print axioms raw_q8_le_128_of_capped_127
#print axioms true_both_chen_of_capped_supply
#print axioms both_five_branches_at_three

end
end Chen39P11QuotientOmega
