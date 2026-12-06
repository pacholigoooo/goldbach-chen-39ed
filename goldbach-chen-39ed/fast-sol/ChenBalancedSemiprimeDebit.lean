import ChenBalancedTripleDebit

/-!
# Near-balanced semiprime debit for Goldbach 39ed

Slicing by the smaller factor leaves the five- or six-root density unchanged.
The label predicate permits either residue of the smaller factor modulo three.
-/

namespace ChenBalancedSemiprimeDebit

open Finset ChenSquareSample.RoughModel QuantRowsToJoint39FourMoment
open scoped Classical

open private ChenBalancedTripleDebit.modEq_shift_of_dvd from ChenBalancedTripleDebit

/-- The five forms retain both original endpoints and the semiprime shift. -/
noncomputable def rightFiveRoots (n p : ℕ) : Finset (ZMod p) :=
  if 7 < p then insert (-6) (forbidden n p) else ∅

theorem rightFiveRoots_subset (n p : ℕ) : rightFiveRoots n p ⊆ rightRoots n p := by
  by_cases hp : 7 < p
  · simp only [rightFiveRoots, rightRoots, ite_eq_left hp]
    intro x hx
    simp only [forbidden, ChenSixRoughWindow.rawRoots, mem_insert, mem_singleton] at hx ⊢
    tauto
  · simp [rightFiveRoots, rightRoots, hp]

theorem rightFiveRoots_local (n p : ℕ) (hp : p.Prime) :
    (rightFiveRoots n p).card ≤ 6 ∧ localMass (rightFiveRoots n) p ≤ 4 / 5 := by
  have hCard := card_le_card (rightFiveRoots_subset n p)
  have hMass : localMass (rightFiveRoots n) p ≤ localMass (rightRoots n) p :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hCard) (Nat.cast_nonneg p)
  exact ⟨hCard.trans (rightRoots_local n p hp).1, hMass.trans (rightRoots_local n p hp).2⟩

/-- Eligible smaller prime factors. The optional predicate fixes their orientation. -/
noncomputable def primeBand (L B : ℕ) (keep : ℕ → Prop) : Finset ℕ :=
  (Icc L B.sqrt).filter fun r => r.Prime ∧ keep r

/-- Squarefree semiprimes with their smaller prime in the selected range. -/
noncomputable def balanced (S : Finset ℕ) (f : ℕ → ℕ) (L : ℕ) (keep : ℕ → Prop) : Finset ℕ :=
  S.filter fun q => ∃ r v : ℕ, r.Prime ∧ v.Prime ∧ L ≤ r ∧ r < v ∧ keep r ∧ f q = r * v

/-- A slice by one prime divisor of a right shift, with all original sieve roots kept. -/
theorem prime_slice_card_le {R : (p : ℕ) → Finset (ZMod p)} {n w r s : ℕ}
    (hr : r.Prime) (hwr : w < r)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted R w 0 n) :
    (((S.filter fun q => r ∣ q + s).card : ℕ) : ℝ) ≤
      4 * ((n : ℝ) / (r : ℝ) + 1) * density R w + (w : ℝ) ^ 4128 := by
  have hV : 0 ≤ density R w := prod_nonneg fun p hp => by
    linarith only [(hLocal p (Nat.prime_of_mem_primesLE hp)).2]
  let a := r - s % r
  have hD : r.Coprime (primorial w) := hr.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hwr) (hr.dvd_primorial_iff.mp hd))
  have hSub : (S.filter fun q => r ∣ q + s) ⊆ (sifted R w 0 n).filter (fun q => q ≡ a [MOD r]) := by
    intro q hq
    obtain ⟨hqS, hqD⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hS hqS, ChenBalancedTripleDebit.modEq_shift_of_dvd hr.pos hqD⟩
  have hUpper : (((sifted R w 0 n).filter (fun q => q ≡ a [MOD r])).card : ℝ) ≤
      4 * (((n / r : ℕ) : ℝ) + 1) * density R w + (w : ℝ) ^ 4128 := by
    simpa only [Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide] using
      ChenSixUpper39.sifted_progression_coprime_six R w n a r hD hLocal
  have hWidth : ((n / r : ℕ) : ℝ) + 1 ≤ (n : ℝ) / (r : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
  refine (Nat.cast_le.mpr (card_le_card hSub)).trans (hUpper.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth (by norm_num)) hV) le_rfl

/-- Sum the sifted slices over the smaller factor of a squarefree semiprime. -/
theorem balanced_semiprime_card_le {R : (p : ℕ) → Finset (ZMod p)} {n w L s : ℕ}
    (hs : 0 < s) (hwL : w < L)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted R w 0 n) (f : ℕ → ℕ)
    (hDiv : ∀ q ∈ S, f q ∣ q + s) (keep : ℕ → Prop) :
    ((balanced S f L keep).card : ℝ) ≤
      4 * (n : ℝ) * density R w * (∑ r ∈ primeBand L (n + s) keep, 1 / (r : ℝ)) +
        ((n + s).sqrt : ℝ) * (4 * density R w + (w : ℝ) ^ 4128) := by
  let B := n + s
  let P := primeBand L B keep
  let U : ℕ → Finset ℕ := fun r => S.filter fun q => r ∣ q + s
  let V := density R w
  let E := (w : ℝ) ^ 4128
  have hV : 0 ≤ V := prod_nonneg fun p hp => by
    linarith only [(hLocal p (Nat.prime_of_mem_primesLE hp)).2]
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hRest : 0 ≤ 4 * V + E := add_nonneg (mul_nonneg (by norm_num) hV) hE
  have hCover : balanced S f L keep ⊆ P.biUnion U := by
    intro q hq
    obtain ⟨hqS, r, v, hr, _, hLr, hrv, hkeep, hEq⟩ := mem_filter.mp hq
    have hqN := (mem_Icc.mp (mem_filter.mp (hS hqS)).1).2
    have hD : r * v ∣ q + s := hEq ▸ hDiv q hqS
    have hrvB : r * v ≤ B := (Nat.le_of_dvd (by omega : 0 < q + s) hD).trans
      (Nat.add_le_add_right hqN s)
    have hrSqrt : r ≤ B.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left r hrv.le).trans hrvB)
    exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hLr, hrSqrt⟩, hr, hkeep⟩,
      mem_filter.mpr ⟨hqS, (dvd_mul_right r v).trans hD⟩⟩
  have hEach (r : ℕ) (hr : r ∈ P) : ((U r).card : ℝ) ≤ 4 * ((n : ℝ) / (r : ℝ) + 1) * V + E := by
    obtain ⟨hBand, hPrime, _⟩ := mem_filter.mp hr
    exact prime_slice_card_le hPrime (hwL.trans_le (mem_Icc.mp hBand).1) hLocal hS
  have hLabelCard : P.card ≤ B.sqrt := by
    have hSub : P ⊆ Icc 1 B.sqrt := by
      intro r hr
      obtain ⟨hBand, hPrime, _⟩ := mem_filter.mp hr
      exact mem_Icc.mpr ⟨hPrime.one_lt.le, (mem_Icc.mp hBand).2⟩
    have hCard := card_le_card hSub
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hCard
  have hRewrite (r : ℕ) : 4 * ((n : ℝ) / (r : ℝ) + 1) * V + E =
      (4 * (n : ℝ) * V) * (1 / (r : ℝ)) + (4 * V + E) := by ring
  have hError : (P.card : ℝ) * (4 * V + E) ≤ (B.sqrt : ℝ) * (4 * V + E) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLabelCard) hRest
  calc
    _ ≤ ∑ r ∈ P, ((U r).card : ℝ) := by
      exact_mod_cast (card_le_card hCover).trans card_biUnion_le
    _ ≤ ∑ r ∈ P, (4 * ((n : ℝ) / (r : ℝ) + 1) * V + E) := sum_le_sum hEach
    _ = (4 * (n : ℝ) * V) * (∑ r ∈ P, 1 / (r : ℝ)) + (P.card : ℝ) * (4 * V + E) := by
      simp_rw [hRewrite]
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (4 * (n : ℝ) * V) * (∑ r ∈ P, 1 / (r : ℝ)) + (B.sqrt : ℝ) * (4 * V + E) :=
      add_le_add le_rfl hError
    _ = _ := rfl

/-- The original weight may include the other right shift. It enters only through its pointwise cap. -/
theorem weighted_balanced_semiprime_le {R : (p : ℕ) → Finset (ZMod p)} {n w L s : ℕ}
    (hs : 0 < s) (hwL : w < L)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted R w 0 n) (f : ℕ → ℕ)
    (hDiv : ∀ q ∈ S, f q ∣ q + s) (keep : ℕ → Prop)
    (W : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hW : ∀ q ∈ balanced S f L keep, W q ≤ M) :
    ∑ q ∈ balanced S f L keep, W q ≤
      M * (4 * (n : ℝ) * density R w * (∑ r ∈ primeBand L (n + s) keep, 1 / (r : ℝ)) +
        ((n + s).sqrt : ℝ) * (4 * density R w + (w : ℝ) ^ 4128)) := by
  calc
    _ ≤ ∑ _q ∈ balanced S f L keep, M := sum_le_sum hW
    _ = M * ((balanced S f L keep).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (balanced_semiprime_card_le hs hwL hLocal hS f hDiv keep) hM

/-- At prime divisors of the progression modulus, the root restriction is omitted. -/
noncomputable def puncturedRoots (R : (p : ℕ) → Finset (ZMod p)) (d p : ℕ) : Finset (ZMod p) :=
  if p ∣ d then ∅ else R p

noncomputable def puncturedDensity (R : (p : ℕ) → Finset (ZMod p)) (w d : ℕ) : ℝ :=
  ∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ d), (1 - localMass R p)

/-- Omit one prime from a six-root wheel that already dealt with 2, 3, 5 and 7. -/
theorem puncturedDensity_prime_le {R : (p : ℕ) → Finset (ZMod p)} {w r : ℕ}
    (hr : r.Prime) (hSmall : ∀ p ≤ 7, R p = ∅)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    puncturedDensity R w r ≤ (11 / 5 : ℝ) * density R w := by
  have hErase : w.primesLE.filter (fun p => ¬ p ∣ r) = w.primesLE.erase r := by
    ext p
    constructor
    · intro hp
      obtain ⟨hPrime, hNot⟩ := mem_filter.mp hp
      refine mem_erase.mpr ⟨fun he => hNot ?_, hPrime⟩
      rw [he]
    · intro hp
      obtain ⟨hNot, hPrime⟩ := mem_erase.mp hp
      exact mem_filter.mpr ⟨hPrime, fun hd => hNot
        ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE hPrime) hr).mp hd)⟩
  have hV : 0 ≤ puncturedDensity R w r := prod_nonneg fun p hp => by
    linarith only [(hLocal p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).2]
  by_cases hm : r ∈ w.primesLE
  · have hFactor : (5 / 11 : ℝ) ≤ 1 - localMass R r := by
      by_cases h : r ≤ 7
      · norm_num [localMass, hSmall r h]
      · have hLower : 7 < r := lt_of_not_ge h
        have hr₁₁ : 11 ≤ r := by
          by_contra! hUpper
          interval_cases r
          · exact (by decide : ¬ Nat.Prime 8) hr
          · exact (by decide : ¬ Nat.Prime 9) hr
          · exact (by decide : ¬ Nat.Prime 10) hr
        have hr' : (11 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr₁₁
        have hCard : ((R r).card : ℝ) ≤ 6 := Nat.cast_le.mpr (hLocal r hr).1
        have hMass : localMass R r ≤ (6 / 11 : ℝ) := by
          rw [localMass, div_le_iff₀ (Nat.cast_pos.mpr hr.pos)]
          linarith only [hr', hCard]
        linarith only [hMass]
    have hProd : puncturedDensity R w r * (1 - localMass R r) = density R w := by
      rw [puncturedDensity, hErase, density]
      exact prod_erase_mul _ _ hm
    calc
      _ = (11 / 5 : ℝ) * (puncturedDensity R w r * (5 / 11 : ℝ)) := by ring
      _ ≤ (11 / 5 : ℝ) * (puncturedDensity R w r * (1 - localMass R r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFactor hV) (by norm_num)
      _ = _ := by rw [hProd]
  · have hProd : puncturedDensity R w r = density R w := by
      rw [puncturedDensity, hErase, erase_eq_of_notMem hm, density]
    rw [← hProd]
    exact le_mul_of_one_le_left hV (by norm_num)

/-- An exact punctured sieve bound for a prescribed progression. -/
theorem punctured_progression_card_le {R : (p : ℕ) → Finset (ZMod p)} {n w a d : ℕ}
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted (puncturedRoots R d) w 0 n)
    (hClass : ∀ q ∈ S, q ≡ a [MOD d]) :
    (S.card : ℝ) ≤ 4 * ((n : ℝ) / (d : ℝ) + 1) * puncturedDensity R w d + (w : ℝ) ^ 4128 := by
  have hLocal' (p : ℕ) (hp : p.Prime) :
      (puncturedRoots R d p).card ≤ 6 ∧ localMass (puncturedRoots R d) p ≤ 4 / 5 := by
    by_cases hpd : p ∣ d
    · norm_num [localMass, puncturedRoots, hpd]
    · simpa [localMass, puncturedRoots, hpd] using hLocal p hp
  have hV : 0 ≤ puncturedDensity R w d := prod_nonneg fun p hp => by
    linarith only [(hLocal p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).2]
  have hSub : S ⊆ (sifted (puncturedRoots R d) w 0 n).filter (fun q => q ≡ a [MOD d]) :=
    fun q hq => mem_filter.mpr ⟨hS hq, hClass q hq⟩
  have hDensity : (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ d),
      (1 - localMass (puncturedRoots R d) p)) = puncturedDensity R w d := by
    apply prod_congr rfl
    intro p hp
    simp only [localMass, puncturedRoots, ite_eq_right (mem_filter.mp hp).2]
  have hSieve := ChenSixUpper39.sifted_progression_six (puncturedRoots R d) w n a d hLocal'
  rw [hDensity] at hSieve
  have hUpper : (((sifted (puncturedRoots R d) w 0 n).filter (fun q => q ≡ a [MOD d])).card : ℝ) ≤
      4 * (((n / d : ℕ) : ℝ) + 1) * puncturedDensity R w d + (w : ℝ) ^ 4128 := by
    simpa only [Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide] using hSieve
  have hWidth : ((n / d : ℕ) : ℝ) + 1 ≤ (n : ℝ) / (d : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
  refine (Nat.cast_le.mpr (card_le_card hSub)).trans (hUpper.trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth (by norm_num)) hV) le_rfl

/-- Fixed smaller factor. The weight `W` may include the other right weight and both endpoint weights. -/
theorem weighted_punctured_prime_slice_le {R : (p : ℕ) → Finset (ZMod p)} {n w r s : ℕ}
    (hr : r.Prime) (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted (puncturedRoots R r) w 0 n) (hDiv : ∀ q ∈ S, r ∣ q + s)
    (W : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hW : ∀ q ∈ S, W q ≤ M) :
    ∑ q ∈ S, 2 * Real.log (r : ℝ) * Real.log (((q + s) / r : ℕ) : ℝ) * W q ≤
      (2 * Real.log (r : ℝ) * Real.log ((n + s : ℕ) : ℝ) * M) *
        (4 * ((n : ℝ) / (r : ℝ) + 1) * puncturedDensity R w r + (w : ℝ) ^ 4128) := by
  let C := 2 * Real.log (r : ℝ) * Real.log ((n + s : ℕ) : ℝ) * M
  have hLogR : 0 ≤ 2 * Real.log (r : ℝ) := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hLogR (Real.log_natCast_nonneg _)) hM
  have hEach (q : ℕ) (hq : q ∈ S) :
      2 * Real.log (r : ℝ) * Real.log (((q + s) / r : ℕ) : ℝ) * W q ≤ C := by
    have hqN := (mem_Icc.mp (mem_filter.mp (hS hq)).1).2
    have hQuot : (q + s) / r ≤ n + s := (Nat.div_le_self _ _).trans (Nat.add_le_add_right hqN s)
    have hLog : Real.log (((q + s) / r : ℕ) : ℝ) ≤ Real.log ((n + s : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos ((q + s) / r) with h | h
      · simpa only [h, Nat.cast_zero, Real.log_zero] using (Real.log_natCast_nonneg (n + s))
      · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hQuot)
    exact (mul_le_mul_of_nonneg_left (hW q hq) (mul_nonneg hLogR (Real.log_natCast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hLogR) hM)
  have hClass : ∀ q ∈ S, q ≡ r - s % r [MOD r] := fun q hq =>
    ChenBalancedTripleDebit.modEq_shift_of_dvd hr.pos (hDiv q hq)
  calc
    _ ≤ ∑ _q ∈ S, C := sum_le_sum hEach
    _ = C * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (punctured_progression_card_le hLocal hS hClass) hC

/-- Two distinct prime divisors of the two shifts give one progression with both holes. -/
theorem punctured_two_shift_slice_card_le {R : (p : ℕ) → Finset (ZMod p)} {n w r d s t : ℕ}
    (hr : r.Prime) (hd : d.Prime) (hne : r ≠ d)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    {S : Finset ℕ} (hS : S ⊆ sifted (puncturedRoots R (r * d)) w 0 n)
    (hrDiv : ∀ q ∈ S, r ∣ q + s) (hdDiv : ∀ q ∈ S, d ∣ q + t) :
    (S.card : ℝ) ≤ 4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * puncturedDensity R w (r * d) +
      (w : ℝ) ^ 4128 := by
  have hCoprime : r.Coprime d := hr.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hr hd).mp h)
  let a := r - s % r
  let b := d - t % d
  have hClass (q : ℕ) (hq : q ∈ S) : q ≡ (Nat.chineseRemainder hCoprime a b : ℕ) [MOD r * d] :=
    Nat.chineseRemainder_modEq_unique hCoprime
      (ChenBalancedTripleDebit.modEq_shift_of_dvd hr.pos (hrDiv q hq))
      (ChenBalancedTripleDebit.modEq_shift_of_dvd hd.pos (hdDiv q hq))
  exact punctured_progression_card_le hLocal hS hClass

#print axioms rightFiveRoots_local
#print axioms prime_slice_card_le
#print axioms balanced_semiprime_card_le
#print axioms weighted_balanced_semiprime_le
#print axioms puncturedDensity_prime_le
#print axioms punctured_progression_card_le
#print axioms weighted_punctured_prime_slice_le
#print axioms punctured_two_shift_slice_card_le

end ChenBalancedSemiprimeDebit
