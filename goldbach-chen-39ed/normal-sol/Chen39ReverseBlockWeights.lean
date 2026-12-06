import Chen39TripleBVReverseSieve
import Chen39LinearSieveAudit
import Chen39RosserFourBound

/-! Block-weight and full-main-term interfaces for the actual modulus-1050 reverse sieve. -/

namespace Chen39ReverseBlockWeights

open Finset Filter Chen39TripleSwitch
open Chen39TripleBVCompression Chen39TripleBVStockChange Chen39TripleBVAssembly
open scoped Classical Topology

def smallPrimes (w : ℕ) : Finset ℕ := w.primesLE.filter (7 < ·)

def largePrimes (w S : ℕ) : Finset ℕ := S.primesLE.filter (fun p => 7 < p ∧ w < p ∧ p < S)

theorem mem_smallPrimes {p w : ℕ} : p ∈ smallPrimes w ↔ p.Prime ∧ 7 < p ∧ p ≤ w := by
  simp only [smallPrimes, mem_filter, Nat.mem_primesLE]
  tauto

theorem mem_largePrimes {p w S : ℕ} :
    p ∈ largePrimes w S ↔ p.Prime ∧ 7 < p ∧ w < p ∧ p < S := by
  simp only [largePrimes, mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.2.2.le, h.1⟩, h.2⟩⟩

def badSmall (n w t : ℕ) : Finset ℕ := (smallPrimes w).filter (fun p => t % p ∈ smallResidues n p)

def badLarge (w S t : ℕ) : Finset ℕ := (largePrimes w S).filter (fun p => t % p = p - 2)

def wheel (n t : ℕ) : Prop := t % 1050 = productClass n

def reverseKeep (n w S t : ℕ) : Prop :=
  wheel n t ∧ badSmall n w t = ∅ ∧ badLarge w S t = ∅

/-- Retains the full six-root condition, including the product's own zero root. -/
def literalReverseKeep (n w S t : ℕ) : Prop :=
  wheel n t ∧ (∀ p ∈ smallPrimes w, (t : ZMod p) ∉ sixRoots n p) ∧ badLarge w S t = ∅

theorem literalReverseKeep_implies {n w S t : ℕ} (h : literalReverseKeep n w S t) :
    reverseKeep n w S t := by
  refine ⟨h.1, filter_eq_empty_iff.mpr ?_, h.2.2⟩
  intro p hp hR
  have hRoot := (smallResidues_eq (mem_smallPrimes.mp hp).1).mp hR
  exact h.2.1 p hp (mem_erase.mp hRoot).2

structure BlockWeight (primes : Finset ℕ) (level : ℕ) where
  terms : Finset (Finset ℕ)
  coeff : Finset ℕ → ℝ
  subsets : ∀ Q ∈ terms, Q ⊆ primes
  level_bound : ∀ Q ∈ terms, blockModulus Q ≤ level
  abs_le_one : ∀ Q ∈ terms, |coeff Q| ≤ 1

noncomputable def blockEval {P : Finset ℕ} {D : ℕ} (W : BlockWeight P D) (bad : Finset ℕ) : ℝ :=
  ∑ Q ∈ W.terms with Q ⊆ bad, W.coeff Q

def UpperBlock {P : Finset ℕ} {D : ℕ} (W : BlockWeight P D) : Prop :=
  ∀ bad : Finset ℕ, bad ⊆ P → (if bad = ∅ then (1 : ℝ) else 0) ≤ blockEval W bad

def LowerBlock {P : Finset ℕ} {D : ℕ} (W : BlockWeight P D) : Prop :=
  ∀ bad : Finset ℕ, bad ⊆ P → blockEval W bad ≤ if bad = ∅ then (1 : ℝ) else 0

def blockRows {P Q : Finset ℕ} {D E : ℕ} (A : BlockWeight P D) (T : BlockWeight Q E) : Finset SieveRow :=
  A.terms ×ˢ T.terms

def blockCoeff {P Q : Finset ℕ} {D E : ℕ} (A : BlockWeight P D) (T : BlockWeight Q E) (R : SieveRow) : ℝ :=
  A.coeff R.1 * T.coeff R.2

theorem blockRows_supported {w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) :
    ∀ R ∈ blockRows A T, rowSupported w R := by
  intro R hR
  obtain ⟨hA, hT⟩ := mem_product.mp hR
  refine ⟨fun p hp => mem_smallPrimes.mp (A.subsets _ hA hp), fun p hp => ?_⟩
  obtain ⟨hP, h₇, hW, _⟩ := mem_largePrimes.mp (T.subsets _ hT hp)
  exact ⟨hP, h₇, hW⟩

theorem blockRows_levels {w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) :
    ∀ R ∈ blockRows A T, blockModulus R.1 ≤ D ∧ blockModulus R.2 ≤ E := by
  intro R hR
  obtain ⟨hA, hT⟩ := mem_product.mp hR
  exact ⟨A.level_bound _ hA, T.level_bound _ hT⟩

theorem blockRows_big_cut {w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) :
    ∀ R ∈ blockRows A T, ∀ p ∈ R.2, p < S := by
  intro R hR p hp
  exact (mem_largePrimes.mp (T.subsets _ (mem_product.mp hR).2 hp)).2.2.2

theorem blockCoeff_abs {P Q : Finset ℕ} {D E : ℕ} (A : BlockWeight P D) (T : BlockWeight Q E) :
    ∀ R ∈ blockRows A T, |blockCoeff A T R| ≤ 1 := by
  intro R hR
  obtain ⟨hA, hT⟩ := mem_product.mp hR
  rw [blockCoeff, abs_mul, ← one_mul (1 : ℝ)]
  exact mul_le_mul (A.abs_le_one _ hA) (T.abs_le_one _ hT) (abs_nonneg _) zero_le_one

private theorem row_condition_eq_blocks {n w S t : ℕ} {P Q : Finset ℕ}
    (hP : P ⊆ smallPrimes w) (hQ : Q ⊆ largePrimes w S) :
    rowCondition n (P, Q) t ↔
      wheel n t ∧ P ⊆ badSmall n w t ∧ Q ⊆ badLarge w S t := by
  unfold rowCondition wheel
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hA, hT⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hP hp, hA p hp⟩,
      fun p hp => mem_filter.mpr ⟨hQ hp, hT p hp⟩⟩
  · rintro ⟨hA, hT⟩
    exact ⟨fun p hp => (mem_filter.mp (hA hp)).2, fun p hp => (mem_filter.mp (hT hp)).2⟩

/-- The CRT polynomial is exactly the product of the two pointwise polynomials at the same value. -/
theorem blockRows_eval {w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) (n t : ℕ) :
    (∑ R ∈ blockRows A T, if rowCondition n R t then blockCoeff A T R else 0) =
      if wheel n t then blockEval A (badSmall n w t) * blockEval T (badLarge w S t) else 0 := by
  unfold blockRows
  rw [sum_product]
  by_cases hw : wheel n t
  · rw [ite_eq_left hw]
    unfold blockEval
    simp only [sum_filter, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro P hP
    apply sum_congr rfl
    intro Q hQ
    have he := row_condition_eq_blocks (n := n) (t := t) (A.subsets P hP) (T.subsets Q hQ)
    rw [he]
    by_cases hp : P ⊆ badSmall n w t <;> by_cases hq : Q ⊆ badLarge w S t <;>
      simp [hp, hq, hw, blockCoeff]
  · rw [ite_eq_right hw]
    apply sum_eq_zero
    intro P hP
    apply sum_eq_zero
    intro Q hQ
    have he := row_condition_eq_blocks (n := n) (t := t) (A.subsets P hP) (T.subsets Q hQ)
    simp only [he, hw, false_and, ite_false]

theorem blockRows_majorize {n w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) (hA : UpperBlock A) (hT : UpperBlock T) (t : ℕ) :
    (if reverseKeep n w S t then (1 : ℝ) else 0) ≤
      ∑ R ∈ blockRows A T, if rowCondition n R t then blockCoeff A T R else 0 := by
  rw [blockRows_eval]
  by_cases hw : wheel n t
  · rw [ite_eq_left hw]
    have h₁ := hA (badSmall n w t) (filter_subset _ _)
    have h₂ := hT (badLarge w S t) (filter_subset _ _)
    have hn₁ : 0 ≤ (if badSmall n w t = ∅ then (1 : ℝ) else 0) := by split <;> norm_num
    have hn₂ : 0 ≤ (if badLarge w S t = ∅ then (1 : ℝ) else 0) := by split <;> norm_num
    have hProd := mul_le_mul h₁ h₂ hn₂ (hn₁.trans h₁)
    by_cases hs : badSmall n w t = ∅ <;> by_cases hl : badLarge w S t = ∅ <;>
      simpa [reverseKeep, hw, hs, hl] using hProd
  · simp [reverseKeep, hw]

theorem literal_keep_majorized {n w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) (hA : UpperBlock A) (hT : UpperBlock T) (t : ℕ) :
    (if literalReverseKeep n w S t then (1 : ℝ) else 0) ≤
      ∑ R ∈ blockRows A T, if rowCondition n R t then blockCoeff A T R else 0 := by
  refine le_trans ?_ (blockRows_majorize A T hA hT t)
  by_cases h : literalReverseKeep n w S t
  · simp [h, literalReverseKeep_implies h]
  · simp only [h, ite_false]
    split <;> norm_num

private theorem vector_lower {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha₁ : a₁ ≤ a₀) (ha₂ : a₀ ≤ a₂)
    (hb₁ : b₁ ≤ b₀) (hb₂ : b₀ ≤ b₂) :
    a₁ * b₂ + a₂ * b₁ - a₂ * b₂ ≤ a₀ * b₀ := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ha₂) (sub_nonneg.mpr hb₂)
  have h₂ := mul_nonneg (sub_nonneg.mpr ha₁) (hb₀.trans hb₂)
  have h₃ := mul_nonneg (ha₀.trans ha₂) (sub_nonneg.mpr hb₁)
  nlinarith only [h₁, h₂, h₃]

/-- A lower vector polynomial consists of three separate row expansions, each with bounded coefficients. -/
theorem blockRows_minorize {n w S D E : ℕ}
    (Alow Aup : BlockWeight (smallPrimes w) D) (Tlow Tup : BlockWeight (largePrimes w S) E)
    (hAlow : LowerBlock Alow) (hAup : UpperBlock Aup) (hTlow : LowerBlock Tlow) (hTup : UpperBlock Tup) (t : ℕ) :
    (∑ R ∈ blockRows Alow Tup, if rowCondition n R t then blockCoeff Alow Tup R else 0) +
      (∑ R ∈ blockRows Aup Tlow, if rowCondition n R t then blockCoeff Aup Tlow R else 0) -
      (∑ R ∈ blockRows Aup Tup, if rowCondition n R t then blockCoeff Aup Tup R else 0) ≤
      if reverseKeep n w S t then (1 : ℝ) else 0 := by
  rw [blockRows_eval, blockRows_eval, blockRows_eval]
  by_cases hw : wheel n t
  · simp only [hw, ite_true]
    have hA : badSmall n w t ⊆ smallPrimes w := filter_subset _ _
    have hT : badLarge w S t ⊆ largePrimes w S := filter_subset _ _
    have hs : 0 ≤ (if badSmall n w t = ∅ then (1 : ℝ) else 0) := by split <;> norm_num
    have ht : 0 ≤ (if badLarge w S t = ∅ then (1 : ℝ) else 0) := by split <;> norm_num
    have h := vector_lower hs ht (hAlow _ hA) (hAup _ hA) (hTlow _ hT) (hTup _ hT)
    by_cases h₁ : badSmall n w t = ∅ <;> by_cases h₂ : badLarge w S t = ∅ <;>
      simpa [reverseKeep, hw, h₁, h₂] using h
  · simp [reverseKeep, hw]

noncomputable def smallLocalMass (n : ℕ) (P : Finset ℕ) : ℝ :=
  (∏ p ∈ P, ((smallResidues n p).card : ℝ)) / (blockModulus P).totient

noncomputable def largeLocalMass (Q : Finset ℕ) : ℝ := 1 / (blockModulus Q).totient

noncomputable def smallModel {P : Finset ℕ} {D : ℕ} (n : ℕ) (A : BlockWeight P D) : ℝ :=
  ∑ Q ∈ A.terms, A.coeff Q * smallLocalMass n Q

noncomputable def largeModel {P : Finset ℕ} {D : ℕ} (T : BlockWeight P D) : ℝ :=
  ∑ Q ∈ T.terms, T.coeff Q * largeLocalMass Q

/-- Exact principal term after the reverse sieve is centered at the whole stock. -/
theorem full_main_term_eq_product {w S D E : ℕ} (A : BlockWeight (smallPrimes w) D)
    (T : BlockWeight (largePrimes w S) E) (n : ℕ) (C : ℝ) :
    (∑ R ∈ blockRows A T, blockCoeff A T R * ((rowResidues n R).card * (C / (rowModulus R).totient))) =
      C / (1050 : ℕ).totient * smallModel n A * largeModel T := by
  calc
    _ = ∑ P ∈ A.terms, ∑ Q ∈ T.terms,
        (C / (1050 : ℕ).totient) * (A.coeff P * smallLocalMass n P) * (T.coeff Q * largeLocalMass Q) := by
      unfold blockRows
      rw [sum_product]
      apply sum_congr rfl
      intro P hp
      apply sum_congr rfl
      intro Q hq
      have hs := blockRows_supported A T (P, Q) (mem_product.mpr ⟨hp, hq⟩)
      rw [rowResidues_card hs, row_totient hs, Nat.cast_prod, Nat.cast_mul, Nat.cast_mul]
      simp only [blockCoeff, smallLocalMass, largeLocalMass, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = _ := by
      unfold smallModel largeModel
      simp only [mul_sum, sum_mul]
      rw [sum_comm]

/-- Actual reverse-sieve upper bound with factorized block models and the literal root mask. -/
theorem actual_reverse_stock_upper_two_blocks (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
      ∀ n w D E : ℕ, w < S → (D : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (E : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ (A : BlockWeight (smallPrimes w) D) (T : BlockWeight (largePrimes w S) E),
      UpperBlock A → UpperBlock T →
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z Y t) ≤
        fullStock X Z Y / (1050 : ℕ).totient * smallModel n A * largeModel T +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  filter_upwards [Chen39TripleBVReverseSieve.actual_reverse_stock_upper ε hε] with X hX
  dsimp only
  intro n w D E hw hD hE A T hA hT
  have h := hX n w D E hw hD hE (blockRows A T) (blockRows_supported A T) (blockRows_levels A T)
    (blockRows_big_cut A T) (blockCoeff A T) (blockCoeff_abs A T) (literalReverseKeep n w _)
    (fun t _ => literal_keep_majorized A T hA hT t)
  rw [full_main_term_eq_product] at h
  exact h

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

private theorem block_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (blockModulus P) := by
  unfold blockModulus
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
  · exact fun p hp => (hP p hp).squarefree

private theorem block_divides {P B : Finset ℕ} (hB : B ⊆ P) : blockModulus B ∣ blockModulus P :=
  prod_dvd_prod_of_subset B P id hB

private theorem block_modulus_one_iff {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    blockModulus B = 1 ↔ B = ∅ := by
  constructor
  · intro h
    have hp : (blockModulus B).primeFactors = B := Nat.primeFactors_prod hB
    rw [h, Nat.primeFactors_one] at hp
    exact hp.symm
  · rintro rfl
    simp [blockModulus]

noncomputable def rosserUpper (P : Finset ℕ) (D : ℕ) : BlockWeight P D where
  terms := P.powerset.filter (fun Q => blockModulus Q < D)
  coeff Q := upperRosserWeight (blockModulus P) D (blockModulus Q)
  subsets _ hQ := mem_powerset.mp (mem_filter.mp hQ).1
  level_bound _ hQ := (mem_filter.mp hQ).2.le
  abs_le_one _ _ := abs_upperRosserWeight_le_one _ _ _

noncomputable def rosserLower (P : Finset ℕ) (D : ℕ) : BlockWeight P D where
  terms := P.powerset.filter (fun Q => blockModulus Q < D)
  coeff Q := lowerRosserWeight (blockModulus P) D (blockModulus Q)
  subsets _ hQ := mem_powerset.mp (mem_filter.mp hQ).1
  level_bound _ hQ := (mem_filter.mp hQ).2.le
  abs_le_one _ _ := abs_lowerRosserWeight_le_one _ _ _

private theorem interval_sum_eq_divisors {P B : Finset ℕ} {D : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hB : B ⊆ P) (f : ℕ → ℝ)
    (hf : ∀ d, d ∣ blockModulus P → ¬ d < D → f d = 0) :
    (∑ Q ∈ B.powerset with blockModulus Q < D, f (blockModulus Q)) =
      ∑ d ∈ (blockModulus B).divisors, f d := by
  have hBP : ∀ p ∈ B, p.Prime := fun p hp => hP p (hB hp)
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset (block_squarefree hBP),
    show (blockModulus B).primeFactors = B from Nat.primeFactors_prod hBP]
  apply sum_subset (filter_subset _ _)
  intro Q hQ hNot
  have hD : ¬ blockModulus Q < D := fun hD => hNot (mem_filter.mpr ⟨hQ, hD⟩)
  exact hf _ (block_divides ((mem_powerset.mp hQ).trans hB)) hD

private theorem interval_support_filter {P B : Finset ℕ} {D : ℕ} (hB : B ⊆ P) :
    (P.powerset.filter (fun Q => blockModulus Q < D)).filter (· ⊆ B) =
      B.powerset.filter (fun Q => blockModulus Q < D) := by
  ext Q
  simp only [mem_filter, mem_powerset]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hB, h.2⟩, h.1⟩⟩

theorem rosserUpper_is_upper {P : Finset ℕ} {D : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hD₁ : 1 < D) (hD : ∀ p ∈ P, p < D) : UpperBlock (rosserUpper P D) := by
  intro B hB
  have hPr : (blockModulus P).primeFactors = P := Nat.primeFactors_prod hP
  have hCert := upperRosserWeight_certificate (block_squarefree hP) (block_squarefree hP).ne_zero hD₁
    (fun p hp => hD p (hPr ▸ hp))
  have hc := hCert (blockModulus B) (block_divides hB)
  unfold blockEval rosserUpper
  rw [interval_support_filter hB, interval_sum_eq_divisors hP hB _ (upperRosserWeight_hasUpperLevelSupport _ _)]
  simpa only [block_modulus_one_iff (fun p hp => hP p (hB hp))] using hc

theorem rosserLower_is_lower {P : Finset ℕ} {D : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hD : ∀ p ∈ P, p < D) : LowerBlock (rosserLower P D) := by
  intro B hB
  have hPr : (blockModulus P).primeFactors = P := Nat.primeFactors_prod hP
  have hCert := lowerRosserWeight_certificate (block_squarefree hP) (block_squarefree hP).ne_zero
    (fun p hp => hD p (hPr ▸ hp))
  have hc := hCert (blockModulus B) (block_divides hB)
  unfold blockEval rosserLower
  rw [interval_support_filter hB, interval_sum_eq_divisors hP hB _ (lowerRosserWeight_hasLowerLevelSupport _ _)]
  simpa only [block_modulus_one_iff (fun p hp => hP p (hB hp))] using hc

noncomputable def largeSiftDensity (w S : ℕ) : ℝ :=
  ∏ p ∈ largePrimes w S, (1 - 1 / ((p : ℝ) - 1))

noncomputable def smallSiftDensity (n w : ℕ) : ℝ :=
  ∏ p ∈ smallPrimes w, (1 - (smallResidues n p).card / ((p : ℝ) - 1))

private theorem large_band_eq (w S : ℕ) : Chen39LinearSieveAudit.bandPrimes (max 7 w) S = largePrimes w S := by
  ext p
  rw [Chen39LinearSieveAudit.mem_bandPrimes, mem_largePrimes,
    max_eq_right ((show 2 ≤ 7 by decide).trans (le_max_left 7 w)), max_lt_iff]
  tauto

private noncomputable def largeHostModel (w S : ℕ) : BoundingSieve :=
  Chen39LinearSieveAudit.bandSieve (max 7 w) S ∅ (fun _ => 0) 0 (by simp)

private theorem host_primes_eq (w S : ℕ) : (largeHostModel w S).prodPrimes = blockModulus (largePrimes w S) := by
  change Chen39LinearSieveAudit.bandProduct (max 7 w) S = _
  unfold Chen39LinearSieveAudit.bandProduct
  rw [large_band_eq]
  rfl

private theorem host_primeFactors_eq (w S : ℕ) : (largeHostModel w S).prodPrimes.primeFactors = largePrimes w S := by
  rw [host_primes_eq]
  exact Nat.primeFactors_prod (fun p hp => (mem_largePrimes.mp hp).1)

private theorem host_density_eq (w S : ℕ) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors (largeHostModel w S) = largeSiftDensity w S := by
  change (∏ p ∈ (largeHostModel w S).prodPrimes.primeFactors, (1 - GoldbachRoughFifth.progressionDensity p)) = _
  rw [host_primeFactors_eq]
  apply prod_congr rfl
  intro p hp
  rw [GoldbachRoughFifth.progressionDensity_prime (mem_largePrimes.mp hp).1]

private theorem largeModel_eq_host (w S D : ℕ) :
    largeModel (rosserUpper (largePrimes w S) D) =
      (largeHostModel w S).mainSum (upperRosserWeight (largeHostModel w S).prodPrimes D) := by
  change largeModel (rosserUpper (largePrimes w S) D) =
    ∑ d ∈ (largeHostModel w S).prodPrimes.divisors,
      upperRosserWeight (largeHostModel w S).prodPrimes D d * GoldbachRoughFifth.progressionDensity d
  rw [host_primes_eq]
  simp only [largeModel, rosserUpper, largeLocalMass, one_div]
  apply interval_sum_eq_divisors (P := largePrimes w S) (B := largePrimes w S) (D := D)
    (fun _ hp => (mem_largePrimes.mp hp).1) (Subset.rfl)
    (fun d => upperRosserWeight (blockModulus (largePrimes w S)) D d * GoldbachRoughFifth.progressionDensity d)
  intro d hd hNot
  rw [upperRosserWeight_hasUpperLevelSupport _ _ d hd hNot, zero_mul]

/-- The already verified dimension-one upper main term, on the real large block. -/
theorem large_rosser_upper_model (η : ℝ) (hη : 0 < η) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (w : ℕ) (s : ℝ), 3 / 2 ≤ s → s ≤ 4 →
      let S := ⌈(D : ℝ) ^ (1 / s)⌉₊
      2 ≤ S →
      largeModel (rosserUpper (largePrimes w S) D) ≤
        (suzukiContinuousUpperFactor s + η) * largeSiftDensity w S := by
  obtain ⟨K, hK, hLocal⟩ := Chen39LinearSieveAudit.band_sieve_dimension_one
  obtain ⟨D₀, hUpper⟩ := Chen39RosserFourBound.uniform_upper hK hη
  refine ⟨D₀, ?_⟩
  intro D hD w s hs hs' S hS
  have hCut (p : ℕ) (hp : p ∈ (largeHostModel w S).prodPrimes.primeFactors) : p < S := by
    rw [host_primeFactors_eq] at hp
    exact (mem_largePrimes.mp hp).2.2.2
  have h := hUpper D hD (largeHostModel w S)
    (hLocal (max 7 w) S ∅ (fun _ => 0) 0 (by simp)) s hs hs' hS hCut
  rw [largeModel_eq_host]
  rw [suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt _
    (fun p hp => by exact_mod_cast hCut p hp), host_density_eq] at h
  exact h

private theorem ceil_sqrt_square (S : ℕ) : ⌈((S ^ 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)⌉₊ = S := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg S),
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Nat.ceil_natCast]

theorem large_rosser_upper_at_two (η : ℝ) (hη : 0 < η) :
    ∃ S₀ : ℕ, ∀ S ≥ S₀, ∀ w : ℕ,
      largeModel (rosserUpper (largePrimes w S) (S ^ 2)) ≤
        (Real.exp Real.eulerMascheroniConstant + η) * largeSiftDensity w S := by
  obtain ⟨D₀, hUpper⟩ := large_rosser_upper_model η hη
  refine ⟨max 2 D₀, ?_⟩
  intro S hS w
  have h₂ : 2 ≤ S := (le_max_left ..).trans hS
  have hD : D₀ ≤ S ^ 2 := by
    have hD₀ : D₀ ≤ S := (le_max_right ..).trans hS
    exact hD₀.trans (by nlinarith)
  have h := hUpper (S ^ 2) hD w 2 (by norm_num) (by norm_num)
  dsimp only at h
  rw [ceil_sqrt_square] at h
  have h := h h₂
  rw [Chen39RosserFourBound.source_upper_low (by norm_num : (1 : ℝ) < 2) (by norm_num),
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract jr1965Section13HatSourceContract] at h
  have hFactor : 2 * Real.exp Real.eulerMascheroniConstant / 2 = Real.exp Real.eulerMascheroniConstant := by ring
  simpa only [hFactor] using h

theorem actual_reverse_stock_upper_two_blocks_below_high (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      ∀ n w S D E : ℕ, w < S → S ≤ Y → (D : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (E : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ (A : BlockWeight (smallPrimes w) D) (T : BlockWeight (largePrimes w S) E),
      UpperBlock A → UpperBlock T →
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z Y t) ≤
        fullStock X Z Y / (1050 : ℕ).totient * smallModel n A * largeModel T +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  obtain ⟨C, hC, hBV⟩ := Chen39TripleBVClosed.reverse_sieve_remainder_log_saving 7 (by norm_num)
  have hCenter := signed_full_center_change_small (1 / 11 : ℝ) (ε / 2) (by norm_num) (half_pos hε)
  have hYcut := Chen39TripleBVLowBudget.high_cutoff_eventually (η := 1 / 4) (by norm_num) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLoggrow := Real.tendsto_log_atTop.comp hNat
  have hYgrow := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp hNat
  have hQgrow := (tendsto_rpow_atTop (show 0 < (501 / 1000 : ℝ) by norm_num)).comp hNat
  filter_upwards [hBV, hCenter, hYcut, hLoggrow.eventually_ge_atTop (C / (ε / 2)),
    hYgrow.eventually_ge_atTop (8 : ℝ), hQgrow.eventually_ge_atTop (1050 : ℝ),
    eventually_ge_atTop (480 : ℕ)] with X hBVX hCenterX hYXcut hLog hYgrowX hQgrowX hX
  let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hY₇ : 7 < Y := by
    have h := (show (8 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) from hYgrowX).trans (Nat.le_ceil _)
    have : 8 ≤ Y := by exact_mod_cast h
    omega
  have hYX : Y ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (1 / 3 : ℝ) ≤ 1 by norm_num))
  have hQ : (1050 : ℝ) * (X : ℝ) ^ (499 / 1000 : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ) ^ (501 / 1000 : ℝ) * (X : ℝ) ^ (499 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hQgrowX (Real.rpow_nonneg hXpos.le _)
      _ = _ := by
        rw [← Real.rpow_add hXpos, show (501 / 1000 + 499 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one]
  dsimp only
  intro n w S D E hw hS hD hE A T hA hT
  let Rows := blockRows A T
  let coeff := blockCoeff A T
  have hRows : ∀ R ∈ Rows, rowSupported w R := blockRows_supported A T
  have hSizes : ∀ R ∈ Rows, blockModulus R.1 ≤ D ∧ blockModulus R.2 ≤ E := blockRows_levels A T
  have hCut : ∀ R ∈ Rows, ∀ p ∈ R.2, p < Y :=
    fun R hR p hp => (blockRows_big_cut A T R hR p hp).trans_le hS
  have hMods := actual_moduli_in_range Rows hRows hSizes hD hE hQ (by omega)
  have hMod (R : SieveRow) (hR : R ∈ Rows) : rowModulus R ≤ X :=
    (mem_Icc.mp (hMods (mem_image_of_mem rowModulus hR))).2
  have hHigh := high_primes_coprime_actual_moduli (X := X) Rows hRows hCut (hw.trans_le hS) hY₇
  have hWr : ∀ R ∈ Rows, |coeff R| ≤ 1 := blockCoeff_abs A T
  have hCorr := hCenterX Z Y n w (Nat.le_ceil _) Rows hRows hMod hHigh coeff hWr
  have hBase := hBVX Z Y n w D E hYXcut hYX hY₇ (hw.trans_le hS) hD hE Rows hRows hSizes hCut coeff hWr
  let L := Real.log (X : ℝ)
  change C / (ε / 2) ≤ L at hLog
  have hLp : 0 < L := (div_pos hC (half_pos hε)).trans_le hLog
  have hC' : C ≤ (ε / 2) * L := by
    simpa only [mul_comm] using (div_le_iff₀ (half_pos hε)).mp hLog
  have hNorm : C * (X : ℝ) / L ^ (7 : ℝ) ≤ (ε / 2) * (X : ℝ) / L ^ (6 : ℝ) := by
    rw [show (7 : ℝ) = 6 + 1 by norm_num, Real.rpow_add hLp, Real.rpow_one, ← div_div]
    apply (div_le_iff₀ hLp).mpr
    calc
      _ ≤ ((ε / 2) * L) * (X : ℝ) / L ^ (6 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity))
          (Real.rpow_nonneg hLp.le _)
      _ = _ := by ring
  have hFull : |∑ R ∈ Rows, coeff R * rowFullStockRemainder X Z Y n R| ≤
      ε * (X : ℝ) / L ^ (6 : ℝ) := by
    calc
      _ ≤ _ := signed_full_row_remainder_le X Z Y n Rows coeff
      _ ≤ _ := add_le_add (hBase.trans hNorm) hCorr
      _ = _ := by ring
  have hFinal := Chen39TripleBVUpper.stock_upper_of_signed_remainder (n := n) Rows coeff
    (fun R => (rowResidues n R).card * (fullStock X Z Y / (rowModulus R).totient))
    (literalReverseKeep n w S) (fun t _ => literal_keep_majorized A T hA hT t) hFull
  change (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
    switchStockWeight X Z Y t) ≤ _ at hFinal
  dsimp only [Rows, coeff, L] at hFinal
  rw [full_main_term_eq_product] at hFinal
  exact hFinal

set_option maxHeartbeats 1000000 in
/-- The depth-two choice raises the reverse cutoff while staying below both high primes. -/
theorem actual_reverse_stock_upper_rosser_two (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
      ∀ n w D : ℕ, w < S → (D : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      ∀ A : BlockWeight (smallPrimes w) D, UpperBlock A → 0 ≤ smallModel n A →
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z Y t) ≤
        fullStock X Z Y / (1050 : ℕ).totient * smallModel n A *
          ((Real.exp Real.eulerMascheroniConstant + η) * largeSiftDensity w S) +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  obtain ⟨S₀, hLarge⟩ := large_rosser_upper_at_two η hη
  have hStock := actual_reverse_stock_upper_two_blocks_below_high ε hε
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSGrow := (tendsto_rpow_atTop (show 0 < (249 / 1000 : ℝ) by norm_num)).comp hNat
  filter_upwards [hStock, hSGrow.eventually_ge_atTop ((max 2 S₀ : ℕ) : ℝ),
    eventually_ge_atTop (1 : ℕ)] with X hSX hGrow hX
  let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hS₀ : max 2 S₀ ≤ S := Nat.le_floor (by exact hGrow)
  have hTwo : 2 ≤ S := (le_max_left ..).trans hS₀
  have hSF : (S : ℝ) ≤ (X : ℝ) ^ (249 / 1000 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX₀ _)
  have hSY : S ≤ Y := by
    exact_mod_cast (hSF.trans ((Real.rpow_le_rpow_of_exponent_le hX₁
      (show (249 / 1000 : ℝ) ≤ 1 / 3 by norm_num)).trans (Nat.le_ceil _)))
  have hLevel : ((S ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg S) hSF _).trans_eq ?_
    rw [← Real.rpow_mul_natCast hX₀, show (249 / 1000 : ℝ) * ((2 : ℕ) : ℝ) = 249 / 500 by norm_num]
  dsimp only
  intro n w D hw hD A hA hModel
  let T := rosserUpper (largePrimes w S) (S ^ 2)
  have hT : UpperBlock T := rosserUpper_is_upper (fun p hp => (mem_largePrimes.mp hp).1)
    (by nlinarith) (fun p hp => ((mem_largePrimes.mp hp).2.2.2).trans_le (by nlinarith))
  have h := hSX n w S D (S ^ 2) hw hSY hD hLevel A T hA hT
  refine h.trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left (hLarge S ((le_max_right ..).trans hS₀) w)
  have hFull : 0 ≤ fullStock X Z Y := by
    unfold fullStock
    apply sum_nonneg
    intro t _
    rw [switchStockWeight_eq_multiplicity]
    positivity
  exact mul_nonneg (div_nonneg hFull (Nat.cast_nonneg _)) hModel

open private Chen39TripleBVSecondMoment.block_totient_product from Chen39TripleBVSecondMoment

theorem small_local_mass_eq_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    smallLocalMass n P = ∏ p ∈ P, ((smallResidues n p).card : ℝ) / ((p : ℝ) - 1) := by
  rw [smallLocalMass, Chen39TripleBVSecondMoment.block_totient_product hP, Nat.cast_prod, prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hP p hp).one_lt.le, Nat.cast_one]

theorem large_local_mass_eq_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    largeLocalMass P = ∏ p ∈ P, 1 / ((p : ℝ) - 1) := by
  rw [largeLocalMass, Chen39TripleBVSecondMoment.block_totient_product hP, Nat.cast_prod,
    prod_div_distrib, prod_const_one]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hP p hp).one_lt.le, Nat.cast_one]

theorem large_hit_iff_cofactor_dvd {p t u : ℕ} (hp : p.Prime) (h₇ : 7 < p) (he : t + 2 = 5 * u) :
    t % p = p - 2 ↔ p ∣ u := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : (((p - 2 : ℕ) : ZMod p)) = -2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self]
    simp
  have hc : t % p = p - 2 ↔ (t : ZMod p) = -2 := by
    rw [← hn]
    constructor
    · intro h
      rw [← ZMod.natCast_mod t p, h]
    · intro h
      have hp₂ : p - 2 < p := by omega
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hp₂] using congrArg ZMod.val h
  rw [hc, ← ZMod.natCast_eq_zero_iff]
  have hEq : (t : ZMod p) + 2 = 5 * (u : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun v : ℕ => (v : ZMod p)) he
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd := Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 p).mp h)
    omega
  constructor
  · intro ht
    rw [ht, neg_add_cancel] at hEq
    exact (mul_eq_zero.mp hEq.symm).resolve_left h5
  · intro hu
    rw [hu, mul_zero] at hEq
    linear_combination hEq

theorem six_gates_at_same_cofactor {p n t u : ℕ} (hp : p.Prime) (h₇ : 7 < p)
    (ht : t + 2 = 5 * u) (h₆ : 6 ≤ t) (hL : t ≤ n + 6) :
    ((t : ZMod p) ∉ sixRoots n p) ↔
      (¬ p ∣ u) ∧ (¬ p ∣ t) ∧ (¬ p ∣ t - 6) ∧ (¬ p ∣ t - 6 + 2) ∧
        (¬ p ∣ n + 6 - t) ∧ (¬ p ∣ n + 6 - t + 2) := by
  have hU : (t : ZMod p) + 2 = 5 * (u : ZMod p) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun v : ℕ => (v : ZMod p)) ht
  have hT : (t : ZMod p) = 5 * (u : ZMod p) - 2 := by linear_combination hU
  have hQ : (((t - 6 : ℕ) : ZMod p)) = 5 * (u : ZMod p) - 8 := by
    simp only [Nat.cast_sub h₆, hT, Nat.cast_ofNat]
    ring
  have hQ₂ : (((t - 6 + 2 : ℕ) : ZMod p)) = 5 * (u : ZMod p) - 6 := by
    simp only [Nat.cast_add, hQ, Nat.cast_ofNat]
    ring
  have hP : (((n + 6 - t : ℕ) : ZMod p)) = (n : ZMod p) + 8 - 5 * (u : ZMod p) := by
    simp only [Nat.cast_sub hL, Nat.cast_add, hT, Nat.cast_ofNat]
    ring
  have hP₂ : (((n + 6 - t + 2 : ℕ) : ZMod p)) = (n : ZMod p) + 10 - 5 * (u : ZMod p) := by
    simp only [Nat.cast_add, hP, Nat.cast_ofNat]
    ring
  simp only [← ZMod.natCast_eq_zero_iff, hT, hQ, hQ₂, hP, hP₂]
  exact (small_root_switch_equivalence hp h₇.le (u : ZMod p)).symm

theorem literal_keep_iff_physical {n w S t u : ℕ} (ht : t + 2 = 5 * u)
    (h₆ : 6 ≤ t) (hL : t ≤ n + 6) :
    literalReverseKeep n w S t ↔
      u ≡ sevenClass n [MOD 210] ∧
      (∀ p ∈ smallPrimes w, (¬ p ∣ u) ∧ (¬ p ∣ t) ∧ (¬ p ∣ t - 6) ∧ (¬ p ∣ t - 6 + 2) ∧
        (¬ p ∣ n + 6 - t) ∧ (¬ p ∣ n + 6 - t + 2)) ∧
      ∀ p ∈ largePrimes w S, ¬ p ∣ u := by
  have hClass : productClass n < 1050 := by unfold productClass sevenClass; split <;> decide
  have hwheel : wheel n t ↔ u ≡ sevenClass n [MOD 210] := by
    rw [chosen_switch_modEq n ht]
    simp only [wheel, Nat.ModEq, Nat.mod_eq_of_lt hClass]
  unfold literalReverseKeep
  rw [hwheel, badLarge, filter_eq_empty_iff]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · exact forall_congr' (fun p => forall_congr' (fun hp =>
      six_gates_at_same_cofactor (mem_smallPrimes.mp hp).1 (mem_smallPrimes.mp hp).2.1 ht h₆ hL))
  · exact forall_congr' (fun p => forall_congr' (fun hp =>
      not_congr (large_hit_iff_cofactor_dvd (mem_largePrimes.mp hp).1 (mem_largePrimes.mp hp).2.1 ht)))

/-- A true cofactor prime clears the chosen large cutoff on the same product. -/
theorem literal_keep_of_prime_cofactor {n w S t u : ℕ} (ht : t + 2 = 5 * u)
    (h₆ : 6 ≤ t) (hL : t ≤ n + 6) (hU : u.Prime) (hw : w < S) (hS : S ≤ u)
    (hClass : u ≡ sevenClass n [MOD 210])
    (hSmall : ∀ p ∈ smallPrimes w, (¬ p ∣ t) ∧ (¬ p ∣ t - 6) ∧ (¬ p ∣ t - 6 + 2) ∧
      (¬ p ∣ n + 6 - t) ∧ (¬ p ∣ n + 6 - t + 2)) : literalReverseKeep n w S t := by
  have hUnit (p : ℕ) (hp : p.Prime) (hpu : p < u) : ¬ p ∣ u := fun h =>
    hpu.ne ((Nat.prime_dvd_prime_iff_eq hp hU).mp h)
  apply (literal_keep_iff_physical ht h₆ hL).mpr
  refine ⟨hClass, ?_, ?_⟩
  · intro p hp
    have hh := mem_smallPrimes.mp hp
    exact ⟨hUnit p hh.1 ((hh.2.2.trans_lt hw).trans_le hS), hSmall p hp⟩
  · intro p hp
    have hh := mem_largePrimes.mp hp
    exact hUnit p hh.1 (hh.2.2.2.trans_le hS)

open Chen39TripleSwitchBV (lowPrimes highPrimes value)
open Chen39TripleBVSecondMoment (pointMultiplicity)

private theorem live_small_unit {X Z Y w p t : ℕ} (hZ : w < Z) (hY : w < Y)
    (hp : p ∈ smallPrimes w) (hStock : 0 < switchStockWeight X Z Y t) : (t : ZMod p) ≠ 0 := by
  have hM : 0 < pointMultiplicity Z Y X t := by
    rw [switchStockWeight_eq_multiplicity] at hStock
    have hs := (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hStock
    rw [zero_mul] at hs
    exact_mod_cast hs
  obtain ⟨x, hx⟩ := card_pos.mp hM
  obtain ⟨hBox, hT⟩ := mem_filter.mp hx
  obtain ⟨hRS, hV⟩ := mem_product.mp hBox
  obtain ⟨hR, hS⟩ := mem_product.mp hRS
  obtain ⟨hr, hrp⟩ := mem_filter.mp hR
  obtain ⟨hs, hsp⟩ := mem_filter.mp hS
  obtain ⟨hv, hvp⟩ := mem_filter.mp hV
  obtain ⟨hP, _, hpw⟩ := mem_smallPrimes.mp hp
  have hNo (r : ℕ) (hr : r.Prime) (hpr : p < r) : ¬ p ∣ r := fun h =>
    hpr.ne ((Nat.prime_dvd_prime_iff_eq hP hr).mp h)
  intro hZero
  have hd := (ZMod.natCast_eq_zero_iff t p).mp hZero
  rw [← hT, value] at hd
  rcases hP.dvd_mul.mp hd with hd | hd
  · rcases hP.dvd_mul.mp hd with hd | hd
    · exact hNo _ hrp ((hpw.trans_lt hZ).trans_le (mem_Ico.mp hr).1) hd
    · exact hNo _ hsp ((hpw.trans_lt hY).trans_le (mem_Icc.mp hs).1) hd
  · exact hNo _ hvp ((hpw.trans_lt hY).trans_le (mem_Icc.mp hv).1) hd

theorem literal_keep_iff_on_stock {X Z Y n w S t : ℕ} (hZ : w < Z) (hY : w < Y)
    (hStock : 0 < switchStockWeight X Z Y t) : literalReverseKeep n w S t ↔ reverseKeep n w S t := by
  refine ⟨literalReverseKeep_implies, fun h => ⟨h.1, ?_, h.2.2⟩⟩
  intro p hp hRoot
  have hUnit := live_small_unit hZ hY hp hStock
  have hSmall := (smallResidues_eq (mem_smallPrimes.mp hp).1).mpr (mem_erase.mpr ⟨hUnit, hRoot⟩)
  exact filter_eq_empty_iff.mp h.2.1 hp hSmall

theorem blockRows_minorize_literal_on_stock {X Z Y n w S D E t : ℕ}
    (Alow Aup : BlockWeight (smallPrimes w) D) (Tlow Tup : BlockWeight (largePrimes w S) E)
    (hAlow : LowerBlock Alow) (hAup : UpperBlock Aup) (hTlow : LowerBlock Tlow) (hTup : UpperBlock Tup)
    (hZ : w < Z) (hY : w < Y) (hStock : 0 < switchStockWeight X Z Y t) :
    (∑ R ∈ blockRows Alow Tup, if rowCondition n R t then blockCoeff Alow Tup R else 0) +
      (∑ R ∈ blockRows Aup Tlow, if rowCondition n R t then blockCoeff Aup Tlow R else 0) -
      (∑ R ∈ blockRows Aup Tup, if rowCondition n R t then blockCoeff Aup Tup R else 0) ≤
      if literalReverseKeep n w S t then (1 : ℝ) else 0 := by
  simpa only [literal_keep_iff_on_stock hZ hY hStock] using
    blockRows_minorize (n := n) Alow Aup Tlow Tup hAlow hAup hTlow hTup t

#print axioms blockRows_eval
#print axioms literal_keep_majorized
#print axioms blockRows_minorize
#print axioms full_main_term_eq_product
#print axioms actual_reverse_stock_upper_two_blocks
#print axioms rosserUpper_is_upper
#print axioms rosserLower_is_lower
#print axioms large_rosser_upper_model
#print axioms large_rosser_upper_at_two
#print axioms actual_reverse_stock_upper_two_blocks_below_high
#print axioms actual_reverse_stock_upper_rosser_two
#print axioms small_local_mass_eq_product
#print axioms large_local_mass_eq_product
#print axioms literal_keep_iff_physical
#print axioms literal_keep_of_prime_cofactor
#print axioms blockRows_minorize_literal_on_stock

end Chen39ReverseBlockWeights
