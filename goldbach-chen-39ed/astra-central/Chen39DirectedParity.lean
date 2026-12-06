import Chen39SignedMiddle

/-! A directed signed minorant. Its positive error can occur only on a
genuine prime middle value and a two-factor companion at the same point. -/

namespace Chen39DirectedParity

open Finset ArithmeticFunction
open Chen39SymmetricSquareSieve (lambdaTwo)
open scoped Classical
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve
open private Chen39TrimmedCentral.lambdaTwo_prime from Chen39TrimmedCentral
open private Chen39SignedMiddle.factor_count_two_of_nonprime_nonzero
  Chen39SignedMiddle.mangoldt_zero_of_squarefree_nonprime
  Chen39SignedMiddle.ordered_factors from Chen39SignedMiddle

noncomputable section

def normalized (m : ℕ) : ℝ := lambdaTwo m / Real.log (m : ℝ)^2

def probe (y : ℝ) : ℝ := y^2 * (2*y-1)^2

def score (t v u : ℕ) : ℝ :=
  -((moebius t : ℤ) : ℝ) * normalized t * normalized v * (probe (normalized u))^2

def falseDebit (t u : ℕ) : ℝ :=
  if t.Prime ∧ u.primeFactorsList.length = 2 then (probe (normalized u))^2 else 0

theorem normalized_prime {m : ℕ} (hm : m.Prime) : normalized m = 1 := by
  have hlog := (Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm.one_lt)).ne'
  rw [normalized, Chen39TrimmedCentral.lambdaTwo_prime hm, div_self (pow_ne_zero _ hlog)]

theorem normalized_mem_unit {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    0 ≤ normalized m ∧ normalized m ≤ 1 := by
  constructor
  · exact div_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg m) (sq_nonneg _)
  by_cases hp : m.Prime
  · simp [normalized_prime hp]
  have hlog := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  rw [one_mul, lambdaTwo, Chen39SignedMiddle.mangoldt_zero_of_squarefree_nonprime hs hp,
    zero_mul, zero_add]
  calc
    ∑ d ∈ m.divisors, vonMangoldt d * vonMangoldt (m / d)
        ≤ ∑ d ∈ m.divisors, vonMangoldt d * Real.log (m : ℝ) := by
            apply sum_le_sum
            intro d hd
            have hd0 : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1)
              (Nat.pos_of_mem_divisors hd)
            exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr hd0) (Nat.cast_le.mpr (Nat.div_le_self m d))))
              vonMangoldt_nonneg
    _ = _ := by rw [← sum_mul, vonMangoldt_sum]; ring

theorem normalized_zero_of_many {m : ℕ} (hs : Squarefree m)
    (hm : ¬ m.primeFactorsList.length ≤ 2) : normalized m = 0 := by
  have h : lambdaTwo m = 0 := le_antisymm (le_of_not_gt fun h =>
    hm (Chen39SymmetricSquareSieve.lambdaTwo_support hs h))
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg m)
  simp [normalized, h]

theorem probe_mem_unit {y : ℝ} (h : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ probe y ∧ probe y ≤ 1 := by
  have hsq : y^2 ≤ 1 := by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hsq' : (2*y-1)^2 ≤ 1 := by nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  exact ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),
    (mul_le_mul hsq hsq' (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

theorem score_le_target_add_debit {t v u : ℕ} (ht : 1 < t) (hv : 1 < v) (hu : 1 < u)
    (hts : Squarefree t) (hvs : Squarefree v) (hus : Squarefree u) :
    score t v u ≤ (if t.Prime ∧ v.primeFactorsList.length ≤ 2 ∧ u.Prime then (1 : ℝ) else 0)
      + falseDebit t u := by
  have hVu := normalized_mem_unit hv hvs
  have hDebit : 0 ≤ falseDebit t u := by unfold falseDebit; split_ifs <;> positivity
  by_cases htP : t.Prime
  · simp only [score, moebius_apply_prime htP, Int.cast_neg, Int.cast_one, neg_neg,
      normalized_prime htP, mul_one, one_mul]
    by_cases hvG : v.primeFactorsList.length ≤ 2
    · by_cases huP : u.Prime
      · have hProbeOne : probe 1 = 1 := by norm_num [probe]
        simpa [htP, hvG, huP, normalized_prime huP, hProbeOne,
          falseDebit, Nat.primeFactorsList_prime huP] using hVu.2
      by_cases hz : lambdaTwo u = 0
      · simp [normalized, hz, probe, htP, hvG, huP, hDebit]
      have hTwo := Chen39SignedMiddle.factor_count_two_of_nonprime_nonzero hu hus huP hz
      simp only [htP, hvG, huP, and_false, ite_false, zero_add,
        falseDebit, hTwo, and_self, ite_true]
      simpa using mul_le_mul_of_nonneg_right hVu.2 (sq_nonneg (probe (normalized u)))
    · simp [normalized_zero_of_many hvs hvG, hvG, hDebit]
  simp only [htP, false_and, ite_false, falseDebit, zero_add]
  by_cases hz : lambdaTwo t = 0
  · simp [score, normalized, hz]
  have hTwo := Chen39SignedMiddle.factor_count_two_of_nonprime_nonzero ht hts htP hz
  have hMob : moebius t = 1 := by
    rw [moebius_apply_of_squarefree hts, cardFactors_apply, hTwo]; norm_num
  simpa [score, hMob] using mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (normalized_mem_unit ht hts).1) hVu.1)
    (sq_nonneg (probe (normalized u)))

theorem physical_sum_le_target_add_debit (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ q ∈ S, 0 ≤ w q ∧ 1 < (q+8)/5 ∧ Squarefree (q+6) ∧
                  Squarefree (q+2) ∧ Squarefree ((q+8)/5)) :
    (∑ q ∈ S, w q * score (q+6) (q+2) ((q+8)/5)) ≤
      (∑ q ∈ S.filter (fun q => (q+6).Prime ∧ (q+2).primeFactorsList.length ≤ 2 ∧
                               ((q+8)/5).Prime), w q) +
        ∑ q ∈ S, w q * falseDebit (q+6) ((q+8)/5) := by
  rw [sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  obtain ⟨hw, hu, htS, hvS, huS⟩ := hS q hq
  have h := mul_le_mul_of_nonneg_left (score_le_target_add_debit (by omega : 1<q+6)
    (by omega : 1<q+2) hu htS hvS huS) hw
  rw [mul_add] at h
  split_ifs at h ⊢ <;> simpa using h

#print axioms normalized_mem_unit
#print axioms score_le_target_add_debit
#print axioms physical_sum_le_target_add_debit

theorem normalized_le_half_of_nonprime {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hn : ¬ m.Prime) : normalized m ≤ 1 / 2 := by
  by_cases hz : lambdaTwo m = 0
  · simp [normalized, hz]
  have hTwo := Chen39SignedMiddle.factor_count_two_of_nonprime_nonzero hm hs hn hz
  let a := m.minFac
  let b := m / a
  obtain ⟨ha, hb, _, hab⟩ := Chen39SignedMiddle.ordered_factors hm hs hTwo
  change a.Prime at ha
  change b.Prime at hb
  change a * b = m at hab
  have hsf : Squarefree (a*b) := hab ▸ hs
  have hlam := (congrArg lambdaTwo hab.symm).trans
    (Chen39SmallCofactorSupport.lambdaTwo_mul_distinct_primes ha hb hsf)
  have habR : (a : ℝ) * (b : ℝ) = (m : ℝ) := by exact_mod_cast hab
  have hlog : Real.log (m : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
    rw [← habR, Real.log_mul (Nat.cast_ne_zero.mpr ha.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)]
  have hpos := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm)
  rw [normalized, div_le_iff₀ (sq_pos_of_pos hpos), hlam, hlog]
  nlinarith [sq_nonneg (Real.log (a : ℝ) - Real.log (b : ℝ))]

/-- The single small-prime-factor cutoff, restricted to the actual
squarefree second Mangoldt support, is evaluated by the least factor. -/
def markedShape (cut k m : ℕ) : ℝ :=
  if cut < m.minFac then normalized m * ((1-2*normalized m)^2)^k else 0

theorem markedShape_nonneg {m : ℕ} (hm : 1 < m) (hs : Squarefree m) (cut k : ℕ) :
    0 ≤ markedShape cut k m := by
  unfold markedShape
  split_ifs
  · exact mul_nonneg (normalized_mem_unit hm hs).1 (pow_nonneg (sq_nonneg _) _)
  · exact le_rfl

theorem markedShape_prime {m : ℕ} (hm : m.Prime) {cut : ℕ} (hc : cut < m) (k : ℕ) :
    markedShape cut k m = 1 := by
  norm_num [markedShape, hm.minFac_eq, hc, normalized_prime hm]

def jointUpper (cutT cutU k l t v u : ℕ) : ℝ :=
  normalized v * markedShape cutT k t * markedShape cutU l u

def jointLower (cutT cutU k l t v u : ℕ) : ℝ :=
  jointUpper cutT cutU k l t v u * (2*normalized t+2*normalized u-3)

theorem joint_sandwich {t v u cutT cutU : ℕ} (k l : ℕ)
    (ht : 1 < t) (hv : 1 < v) (hu : 1 < u) (hcT : cutT < t) (hcU : cutU < u)
    (hTs : Squarefree t) (hVs : Squarefree v) (hUs : Squarefree u) :
    let target := if t.Prime ∧ v.primeFactorsList.length ≤ 2 ∧ u.Prime then normalized v else 0
    jointLower cutT cutU k l t v u ≤ target ∧ target ≤ jointUpper cutT cutU k l t v u := by
  dsimp only
  by_cases hv2 : v.primeFactorsList.length ≤ 2
  · by_cases htP : t.Prime
    · by_cases huP : u.Prime
      · simp [jointLower, jointUpper, htP, hv2, huP, markedShape_prime htP hcT,
          markedShape_prime huP hcU, normalized_prime htP, normalized_prime huP]
        linarith
      have huHalf := normalized_le_half_of_nonprime hu hUs huP
      have hb : 2*normalized t+2*normalized u-3 ≤ 0 := by
        rw [normalized_prime htP]
        linarith
      have hUp : 0 ≤ jointUpper cutT cutU k l t v u :=
        mul_nonneg (mul_nonneg (normalized_mem_unit hv hVs).1 (markedShape_nonneg ht hTs _ _))
          (markedShape_nonneg hu hUs _ _)
      simpa only [huP, and_false, ite_false, jointLower] using
        And.intro (mul_nonpos_of_nonneg_of_nonpos hUp hb) hUp
    have htHalf := normalized_le_half_of_nonprime ht hTs htP
    have huOne := (normalized_mem_unit hu hUs).2
    have hb : 2*normalized t+2*normalized u-3 ≤ 0 := by linarith
    have hUp : 0 ≤ jointUpper cutT cutU k l t v u :=
      mul_nonneg (mul_nonneg (normalized_mem_unit hv hVs).1 (markedShape_nonneg ht hTs _ _))
        (markedShape_nonneg hu hUs _ _)
    simpa only [htP, false_and, ite_false, jointLower] using
      And.intro (mul_nonpos_of_nonneg_of_nonpos hUp hb) hUp
  simp [jointLower, jointUpper, normalized_zero_of_many hVs hv2, hv2]

#print axioms normalized_le_half_of_nonprime
#print axioms joint_sandwich

def shortPrimeCount (cut m : ℕ) : ℕ :=
  (m.primeFactors.filter (fun p => p ≤ cut)).card

theorem prepared_short_count {t cut : ℕ} (hc : cut < t)
    (h : t.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ cut ∧ cut < s ∧ t = r*s) :
    shortPrimeCount cut t = if t.Prime then 0 else 1 := by
  rcases h with hp | ⟨r, s, hr, hs, hrc, hcs, rfl⟩
  · simp [shortPrimeCount, hp, hc]
  have hn := Nat.not_prime_mul hr.ne_one hs.ne_one
  have hfilter : ((r*s).primeFactors.filter (fun p => p ≤ cut)) = {r} := by
    rw [Nat.primeFactors_mul hr.ne_zero hs.ne_zero, hr.primeFactors, hs.primeFactors]
    ext p
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hp | hp, hpc⟩
      · exact hp
      · omega
    · intro hp
      exact ⟨Or.inl hp, hp ▸ hrc⟩
  simp [shortPrimeCount, hn, hfilter]

theorem prepared_score_le_target {t u cut : ℕ} (hc : cut < t) (hu : 1 < u)
    (hsu : Squarefree u)
    (ht : t.Prime ∨ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ cut ∧ cut < s ∧ t = r*s)
    (w : ℝ) (hw : 0 ≤ w) :
    w * (2*normalized u-1-(shortPrimeCount cut t : ℝ)) ≤
      if t.Prime ∧ u.Prime then w else 0 := by
  rw [prepared_short_count hc ht]
  by_cases htP : t.Prime
  · by_cases huP : u.Prime
    · norm_num [htP, huP, normalized_prime huP]
    have huHalf := normalized_le_half_of_nonprime hu hsu huP
    have hz : 2*normalized u-1 ≤ 0 := by linarith
    simpa [htP, huP] using mul_nonpos_of_nonneg_of_nonpos hw hz
  have huOne := (normalized_mem_unit hu hsu).2
  have hz : 2*normalized u-1-1 ≤ 0 := by linarith
  simpa [htP] using mul_nonpos_of_nonneg_of_nonpos hw hz

#print axioms prepared_short_count
#print axioms prepared_score_le_target

def visibleShortScore (y : ℝ) : ℝ := y^3*(2-y)*(3-2*y)

theorem visible_short_gain {y : ℝ} (hy : 0 ≤ y) (hb : y ≤ 1/2) :
    0 ≤ visibleShortScore y ∧ visibleShortScore y ≤ 3*y/4 := by
  have h2 : 0 ≤ 2-y := by linarith
  have h3 : 0 ≤ 3-2*y := by linarith
  have hz : 0 ≤ 1-2*y := by linarith
  constructor
  · exact mul_nonneg (mul_nonneg (pow_nonneg hy _) h2) h3
  · have hfactor : 0 ≤ y*(1/2-y)*(2*y^3+3*y*(1-2*y)+3/2) := by
      have hhalf : 0 ≤ 1/2-y := by linarith
      positivity
    unfold visibleShortScore
    nlinarith only [hfactor]

theorem separated_short_tag_bound (f g : ℕ → ℝ) (h0 : f 0 + g 0 = 1)
    (hf : ∀ i : ℕ, 0 < i → f i + g 0 ≤ 0)
    (hg : ∀ k : ℕ, 0 < k → f 0 + g k ≤ 0) (i k : ℕ) :
    f i + g k ≤ (if i = 0 ∧ k = 0 then 1 else 0) - (if 0 < i ∧ 0 < k then 1 else 0) := by
  by_cases hi : i = 0
  · subst i
    by_cases hk : k=0
    · subst k
      simp [h0]
    · simpa [hk] using hg k (Nat.pos_of_ne_zero hk)
  have hip := Nat.pos_of_ne_zero hi
  by_cases hk : k=0
  · subst k
    simpa [hi] using hf i hip
  have hkp := Nat.pos_of_ne_zero hk
  have hboth : f i+g k ≤ -1 := by linarith [hf i hip,hg k hkp]
  simpa [hi,hip,hkp] using hboth

#print axioms visible_short_gain
#print axioms separated_short_tag_bound

end
end Chen39DirectedParity
