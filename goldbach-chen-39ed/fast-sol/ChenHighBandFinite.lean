import ChenModThreeDebitBounds

/-!
# Finite aggregation of the high-factor band for Goldbach 39ed

Each label is assigned to a member of the same candidate set. A full-root
candidate needs no second label. A punctured candidate is charged to `r,d`,
where `r` divides `q+6` and `d` divides `q+8`.
-/

namespace ChenHighBandFinite

open Finset ArithmeticFunction ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open ChenModThreeSemiprime ChenForcedFiveLambdaTwo ChenModThreeDebitBounds
open QuantRowsToJoint39FourMoment
open scoped Classical

open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem lambdaTwo_nonneg (t : ℕ) : 0 ≤ lambdaTwo t :=
  add_nonneg (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

private theorem sum_union_le_of_nonneg {U V : Finset ℕ} {W : ℕ → ℝ} (hW : ∀ q, 0 ≤ W q) :
    ∑ q ∈ U ∪ V, W q ≤ (∑ q ∈ U, W q) + ∑ q ∈ V, W q := by
  have h := sum_union_inter (s₁ := U) (s₂ := V) (f := W)
  linarith only [h, sum_nonneg (s := U ∩ V) (fun q _ => hW q)]

private theorem sum_biUnion_le_of_nonneg {P : Finset ℕ} {T : ℕ → Finset ℕ} {W : ℕ → ℝ}
    (hW : ∀ q, 0 ≤ W q) : ∑ q ∈ P.biUnion T, W q ≤ ∑ r ∈ P, ∑ q ∈ T r, W q := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
      rw [Finset.biUnion_insert, sum_insert ha]
      exact (sum_union_le_of_nonneg hW).trans (add_le_add le_rfl ih)

private theorem mem_sifted_punctured_mul {R : (p : ℕ) → Finset (ZMod p)}
    {q r d w n : ℕ} (hq : q ∈ sifted (puncturedRoots R d) w 0 n) :
    q ∈ sifted (puncturedRoots R (r * d)) w 0 n := by
  obtain ⟨hI, hGood⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hI, fun p hp => ?_⟩
  by_cases hpd : p ∣ r * d
  · simp [puncturedRoots, hpd]
  · have hNot : ¬ p ∣ d := fun hd => hpd (hd.trans (dvd_mul_left d r))
    simpa only [puncturedRoots, ite_eq_right hpd, ite_eq_right hNot] using hGood p hp

/-- Aggregate the retained and punctured six-root slices of the same high band.
`M₀` caps the original other-right weight on full-root candidates. `M` is the
anchor cap for candidates charged to a small factor of `q+8`. -/
theorem weighted_high_band_le {R : (p : ℕ) → Finset (ZMod p)} {n w L : ℕ}
    (hwL : w < L) (hLocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5)
    (hSmall : ∀ p ≤ 7, R p = ∅) (S : Finset ℕ) (keep : ℕ → Prop) (A : ℕ → ℝ)
    (hA : ∀ q, 0 ≤ A q) {M₀ M : ℝ} (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M)
    (hFullCap : ∀ q ∈ balanced S (· + 6) L keep, q ∈ sifted R w 0 n →
      A q * lambdaTwo (q + 8) ≤ M₀)
    (hCover : ∀ q ∈ balanced S (· + 6) L keep, q ∈ sifted R w 0 n ∨
      ∃ d ∈ w.primesLE, d ∣ q + 8 ∧ q ∈ sifted (puncturedRoots R d) w 0 n ∧
        A q * lambdaTwo (q + 8) ≤ 2 * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) * M) :
    (∑ q ∈ balanced S (· + 6) L keep, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      (M₀ * (Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2)) *
        (4 * (n : ℝ) * density R w * (∑ r ∈ primeBand L (n + 6) keep, 1 / (r : ℝ)) +
          ((n + 6).sqrt : ℝ) * (4 * density R w + (w : ℝ) ^ 4128)) +
      ∑ r ∈ primeBand L (n + 6) keep, ∑ d ∈ w.primesLE,
        (M * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) ^ 3) *
          (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * density R w) + (w : ℝ) ^ 4128) := by
  let H := balanced S (· + 6) L keep
  let S₀ := S.filter fun q => q ∈ sifted R w 0 n
  let H₀ := balanced S₀ (· + 6) L keep
  let P := primeBand L (n + 6) keep
  let W := fun q => A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)
  let T := fun r d => H.filter fun q => (∃ v : ℕ, v.Prime ∧ r < v ∧ q + 6 = r * v) ∧ d ∣ q + 8 ∧
    q ∈ sifted (puncturedRoots R d) w 0 n ∧
      A q * lambdaTwo (q + 8) ≤ 2 * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) * M
  have hW (q : ℕ) : 0 ≤ W q :=
    mul_nonneg (mul_nonneg (hA q) (lambdaTwo_nonneg _)) (semiprime_debit_nonneg _)
  have hLabels : H ⊆ H₀ ∪ P.biUnion (fun r => w.primesLE.biUnion (T r)) := by
    intro q hq
    obtain ⟨hqS, hFactors⟩ := mem_filter.mp hq
    rcases hCover q hq with hFull | ⟨d, hd, hdDvd, hSift, hCap⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hqS, hFull⟩, hFactors⟩)
    obtain ⟨r, v, hr, hvPrime, hLr, hv, hKeep, hEq⟩ := hFactors
    change q + 6 = r * v at hEq
    have hqN := (mem_Icc.mp (mem_filter.mp hSift).1).2
    have hSize : r * v ≤ n + 6 := hEq ▸ (Nat.add_le_add_right hqN 6)
    have hrRange : r ≤ (n + 6).sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left r hv.le).trans hSize)
    have hrP : r ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hLr, hrRange⟩, hr, hKeep⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨r, hrP, mem_biUnion.mpr
      ⟨d, hd, mem_filter.mpr ⟨hq, ⟨v, hvPrime, hv, hEq⟩, hdDvd, hSift, hCap⟩⟩⟩)
  have hFull := balanced_same_q_debit_le hwL hLocal (show S₀ ⊆ sifted R w 0 n from
    fun _ hq => (mem_filter.mp hq).2) keep A hM₀ (fun q hq => by
    obtain ⟨hq₀, hFac⟩ := mem_filter.mp hq
    obtain ⟨hqS, hSift⟩ := mem_filter.mp hq₀
    exact hFullCap q (mem_filter.mpr ⟨hqS, hFac⟩) hSift)
  have hEach (r : ℕ) (hr : r ∈ P) (d : ℕ) (hd : d ∈ w.primesLE) :
      ∑ q ∈ T r d, W q ≤
        (M * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) ^ 3) *
          (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * density R w) + (w : ℝ) ^ 4128) := by
    obtain ⟨hrI, hrPrime, _⟩ := mem_filter.mp hr
    obtain ⟨hdw, hdPrime⟩ := Nat.mem_primesLE.mp hd
    have hRDiv (q : ℕ) (hq : q ∈ T r d) : r ∣ q + 6 := by
      obtain ⟨v, _, _, hEq⟩ := (mem_filter.mp hq).2.1
      rw [hEq]
      exact dvd_mul_right r v
    exact tagged_balanced_same_q_debit_le hrPrime hdPrime (hwL.trans_le (mem_Icc.mp hrI).1) hdw
      hLocal hSmall (fun _ hq => mem_sifted_punctured_mul (mem_filter.mp hq).2.2.2.1)
      hRDiv (fun _ hq => (mem_filter.mp hq).2.2.1)
      A hM (fun _ hq => (mem_filter.mp hq).2.2.2.2)
  calc
    _ ≤ ∑ q ∈ H₀ ∪ P.biUnion (fun r => w.primesLE.biUnion (T r)), W q :=
      sum_le_sum_of_subset_of_nonneg hLabels (fun q _ _ => hW q)
    _ ≤ (∑ q ∈ H₀, W q) + ∑ q ∈ P.biUnion (fun r => w.primesLE.biUnion (T r)), W q :=
      sum_union_le_of_nonneg hW
    _ ≤ (∑ q ∈ H₀, W q) + ∑ r ∈ P, ∑ d ∈ w.primesLE, ∑ q ∈ T r d, W q :=
      add_le_add le_rfl (sum_biUnion_le_of_nonneg hW |>.trans
        (sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg hW))
    _ ≤ _ := add_le_add hFull (sum_le_sum fun r hr => sum_le_sum (hEach r hr))

private theorem prime_of_squarefree_mangoldt {t : ℕ} (h : Squarefree t)
    (hWeight : vonMangoldt t ≠ 0) : t.Prime :=
  Nat.squarefree_and_prime_pow_iff_prime.mp ⟨h, vonMangoldt_ne_zero_iff.mp hWeight⟩

private theorem prime_pair_of_squarefree_lambdaTwo {t : ℕ} (hSquarefree : Squarefree t)
    (hWeight : lambdaTwo t ≠ 0) (hNotPrime : ¬t.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a * b = t := by
  have hVon : vonMangoldt t = 0 := by
    by_contra h
    exact hNotPrime (prime_of_squarefree_mangoldt hSquarefree h)
  have hTerm : ∃ ab ∈ t.divisorsAntidiagonal, vonMangoldt ab.1 * vonMangoldt ab.2 ≠ 0 := by
    by_contra! h
    apply hWeight
    rw [lambdaTwo, hVon, zero_mul, zero_add, sum_eq_zero h]
  obtain ⟨⟨a, b⟩, hab, hNonzero⟩ := hTerm
  have hEq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  have ha := prime_of_squarefree_mangoldt
    (hSquarefree.squarefree_of_dvd (hEq ▸ dvd_mul_right a b)) (left_ne_zero_of_mul hNonzero)
  have hb := prime_of_squarefree_mangoldt
    (hSquarefree.squarefree_of_dvd (hEq ▸ dvd_mul_left b a)) (right_ne_zero_of_mul hNonzero)
  exact ⟨a, b, ha, hb, hEq⟩

private theorem lambdaTwo_distinct_prime_product {d e : ℕ} (hd : d.Prime) (he : e.Prime)
    (hne : d ≠ e) (hSquarefree : Squarefree (d * e)) :
    lambdaTwo (d * e) = 2 * Real.log (d : ℝ) * Real.log (e : ℝ) := by
  have hProd : (d * e).Prime → False := by
    intro hp
    have hlt := Nat.mul_lt_mul_of_pos_left he.one_lt hd.pos
    have hEq := (hp.eq_one_or_self_of_dvd d (dvd_mul_right d e)).resolve_left hd.ne_one
    omega
  have hVon : vonMangoldt (d * e) = 0 := by
    by_contra h
    exact hProd (prime_of_squarefree_mangoldt hSquarefree h)
  let P : Finset (ℕ × ℕ) := {(d, e), (e, d)}
  let W (ab : ℕ × ℕ) := vonMangoldt ab.1 * vonMangoldt ab.2
  have hSub : P ⊆ (d * e).divisorsAntidiagonal := by
    intro x hx
    simp only [P, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hSquarefree.ne_zero⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_comm _ _, hSquarefree.ne_zero⟩
  have hOther (x : ℕ × ℕ) (hx : x ∈ (d * e).divisorsAntidiagonal) (hNot : x ∉ P) : W x = 0 := by
    obtain ⟨a, b⟩ := x
    have hEq : a * b = d * e := (Nat.mem_divisorsAntidiagonal.mp hx).1
    by_contra h
    have ha := prime_of_squarefree_mangoldt
      (hSquarefree.squarefree_of_dvd (hEq ▸ dvd_mul_right a b)) (left_ne_zero_of_mul h)
    have hb := prime_of_squarefree_mangoldt
      (hSquarefree.squarefree_of_dvd (hEq ▸ dvd_mul_left b a)) (right_ne_zero_of_mul h)
    have hDiv : d ∣ a * b := hEq.symm ▸ dvd_mul_right d e
    rcases hd.dvd_mul.mp hDiv with hA | hB
    · have hDA : d = a := (Nat.prime_dvd_prime_iff_eq hd ha).mp hA
      subst a
      have hBE := Nat.eq_of_mul_eq_mul_left hd.pos hEq
      exact hNot (by simp [P, hBE])
    · have hDB : d = b := (Nat.prime_dvd_prime_iff_eq hd hb).mp hB
      subst b
      have hAE := Nat.eq_of_mul_eq_mul_left hd.pos (by simpa only [mul_comm a d] using hEq)
      exact hNot (by simp [P, hAE])
  have hDistinct : (d, e) ∉ ({(e, d)} : Finset (ℕ × ℕ)) := fun h =>
    hne (congrArg Prod.fst (mem_singleton.mp h))
  unfold lambdaTwo
  rw [hVon, zero_mul, zero_add]
  change ∑ x ∈ (d * e).divisorsAntidiagonal, W x = _
  rw [← sum_subset hSub hOther, show P = insert (d, e) {(e, d)} from rfl, sum_insert hDistinct, sum_singleton]
  simp only [W, vonMangoldt_apply_prime hd, vonMangoldt_apply_prime he]
  ring

/-- A positive squarefree right weight and one small prime determine its
large prime cofactor. The coefficient is the full ordered convolution weight. -/
theorem squarefree_right_small_factor {t w d : ℕ} (hSquarefree : Squarefree t)
    (hSize : w ^ 2 < t) (hd : d.Prime) (hdw : d ≤ w) (hDiv : d ∣ t) (hWeight : lambdaTwo t ≠ 0) :
    ∃ e, e.Prime ∧ w < e ∧ t = d * e ∧
      lambdaTwo t = 2 * Real.log (d : ℝ) * Real.log (e : ℝ) := by
  have hdSize : d ≤ w * w := by
    calc
      d = d * 1 := (Nat.mul_one _).symm
      _ ≤ w * w := Nat.mul_le_mul hdw (hd.one_lt.le.trans hdw)
  have hT : w * w < t := by simpa only [pow_two] using hSize
  have hNotPrime : ¬ t.Prime := by
    intro ht
    have hEq := (ht.eq_one_or_self_of_dvd d hDiv).resolve_left hd.ne_one
    omega
  obtain ⟨a, b, ha, hb, hEq⟩ := prime_pair_of_squarefree_lambdaTwo hSquarefree hWeight hNotPrime
  have hCofactor : ∃ e, e.Prime ∧ d * e = t := by
    rcases hd.dvd_mul.mp (hEq.symm ▸ hDiv) with hA | hB
    · have hDA := (Nat.prime_dvd_prime_iff_eq hd ha).mp hA
      exact ⟨b, hb, hDA.symm ▸ hEq⟩
    · have hDB := (Nat.prime_dvd_prime_iff_eq hd hb).mp hB
      exact ⟨a, ha, hDB.symm ▸ ((Nat.mul_comm b a).trans hEq)⟩
  obtain ⟨e, he, hMul⟩ := hCofactor
  have hew : w < e := by
    by_contra! h
    have hh := Nat.mul_le_mul hdw h
    omega
  refine ⟨e, he, hew, hMul.symm, ?_⟩
  rw [← hMul]
  exact lambdaTwo_distinct_prime_product hd he (by omega) (hMul.symm ▸ hSquarefree)

/-- An exact normalization for a squarefree right weight, including the prime term. -/
theorem squarefree_lambdaTwo_le_log_sq {t B : ℕ} (hSquarefree : Squarefree t) (hB : t ≤ B) :
    lambdaTwo t ≤ Real.log (B : ℝ) ^ 2 := by
  have hLog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSquarefree.ne_zero)) (Nat.cast_le.mpr hB)
  have hBound := pow_le_pow_left₀ (Real.log_natCast_nonneg t) hLog (2 : ℕ)
  refine le_trans ?_ hBound
  by_cases ht : t.Prime
  · have hTerm (ab : ℕ × ℕ) (hab : ab ∈ t.divisorsAntidiagonal) :
        vonMangoldt ab.1 * vonMangoldt ab.2 = 0 := by
      obtain ⟨a, b⟩ := ab
      have hEq : a * b = t := (Nat.mem_divisorsAntidiagonal.mp hab).1
      rcases ht.eq_one_or_self_of_dvd a (hEq ▸ dvd_mul_right a b) with ha | ha
      · simp [ha]
      have hb : b = 1 := Nat.eq_of_mul_eq_mul_left ht.pos (by simpa only [ha, Nat.mul_one] using hEq)
      simp [hb]
    rw [lambdaTwo, sum_eq_zero hTerm, add_zero, vonMangoldt_apply_prime ht, pow_two]
  by_cases hZero : lambdaTwo t = 0
  · rw [hZero]
    positivity
  obtain ⟨a, b, ha, hb, hEq⟩ := prime_pair_of_squarefree_lambdaTwo hSquarefree hZero ht
  have hAB : a ≠ b := by
    intro h
    subst b
    exact Nat.squarefree_iff_prime_squarefree.mp hSquarefree a ha (hEq ▸ dvd_refl _)
  rw [← hEq, lambdaTwo_distinct_prime_product ha hb hAB (hEq.symm ▸ hSquarefree), Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr ha.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)]
  nlinarith only [sq_nonneg (Real.log (a : ℝ)), sq_nonneg (Real.log (b : ℝ))]

/-- The high-factor representation supplies the additional fifth root from the four anchors. -/
theorem right_five_sifted_of_large_factors {n q w r v : ℕ} (hq : q ≤ n)
    (hr : r.Prime) (hv : v.Prime) (hwr : w < r) (hwv : w < v) (hEq : q + 6 = r * v)
    (hFour : ∀ p ∈ w.primesLE, 7 < p → (q : ZMod p) ∉ forbidden n p) :
    q ∈ sifted (rightFiveRoots n) w 0 n := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hq⟩, fun p hp => ?_⟩
  by_cases hp7 : 7 < p
  · rw [ChenSquareSample.RoughModel.primes_eq] at hp
    have hpPrime := Nat.prime_of_mem_primesLE hp
    have hpW := (Nat.mem_primesLE.mp hp).1
    simp only [rightFiveRoots, ite_eq_left hp7, mem_insert, not_or]
    refine ⟨fun he => ?_, hFour p hp hp7⟩
    have hD : p ∣ q + 6 := (ZMod.natCast_eq_zero_iff (q + 6) p).mp (by simp [Nat.cast_add, he])
    rcases hpPrime.dvd_mul.mp (hEq ▸ hD) with hR | hV
    · have heq := (Nat.prime_dvd_prime_iff_eq hpPrime hr).mp hR
      exact (not_lt_of_ge hpW) (heq.symm ▸ hwr)
    · have heq := (Nat.prime_dvd_prime_iff_eq hpPrime hv).mp hV
      exact (not_lt_of_ge hpW) (heq.symm ▸ hwv)
  · simp [rightFiveRoots, hp7]

private theorem not_mem_rightRoots_of_five {n q p : ℕ}
    (hFive : (q : ZMod p) ∉ rightFiveRoots n p) (hDvd : 7 < p → ¬ p ∣ q + 8) :
    (q : ZMod p) ∉ rightRoots n p := by
  by_cases hp : 7 < p
  · have hRoot : rightRoots n p = insert (-8) (rightFiveRoots n p) := by
      ext u
      simp only [rightRoots, rightFiveRoots, ite_eq_left hp, forbidden, ChenSixRoughWindow.rawRoots,
        mem_insert, mem_singleton]
      tauto
    rw [hRoot, mem_insert, not_or]
    refine ⟨fun he => hDvd hp ((ZMod.natCast_eq_zero_iff (q + 8) p).mp ?_), hFive⟩
    simp [Nat.cast_add, he]
  · simp [rightRoots, hp]

/-- On the five-root support, the other shift either passes the sixth root
or has a unique active small prime factor and a prime cofactor above `w`. -/
theorem high_band_cover_of_right_weight {n w q : ℕ}
    (hFive : q ∈ sifted (rightFiveRoots n) w 0 n) (hSize : w ^ 2 < q + 8)
    (hSquarefree : Squarefree (q + 8)) (hWeight : lambdaTwo (q + 8) ≠ 0)
    {A M : ℝ} (hM : 0 ≤ M) (hA : A ≤ M) :
    q ∈ sifted (rightRoots n) w 0 n ∨
      ∃ d ∈ w.primesLE, d ∣ q + 8 ∧ q ∈ sifted (puncturedRoots (rightRoots n) d) w 0 n ∧
        A * lambdaTwo (q + 8) ≤ 2 * Real.log (d : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) * M := by
  obtain ⟨hI, hGood⟩ := mem_filter.mp hFive
  by_cases hSmall : ∃ d ∈ w.primesLE, 7 < d ∧ d ∣ q + 8
  · obtain ⟨d, hdP, _, hDvd⟩ := hSmall
    obtain ⟨hdw, hd⟩ := Nat.mem_primesLE.mp hdP
    obtain ⟨e, he, hew, hEq, hLambda⟩ := squarefree_right_small_factor hSquarefree hSize hd hdw hDvd hWeight
    refine Or.inr ⟨d, hdP, hDvd, mem_filter.mpr ⟨hI, fun p hp => ?_⟩, ?_⟩
    · by_cases hpd : p ∣ d
      · simp [puncturedRoots, hpd]
      rw [puncturedRoots, ite_eq_right hpd]
      refine not_mem_rightRoots_of_five (hGood p hp) (fun _ hD => ?_)
      rw [ChenSquareSample.RoughModel.primes_eq] at hp
      have hpPrime := Nat.prime_of_mem_primesLE hp
      rcases hpPrime.dvd_mul.mp (hEq ▸ hD) with h | h
      · exact hpd h
      have heq := (Nat.prime_dvd_prime_iff_eq hpPrime he).mp h
      exact (not_lt_of_ge (Nat.mem_primesLE.mp hp).1) (heq.symm ▸ hew)
    have hUpper : e ≤ n + 8 :=
      (Nat.le_of_dvd (by omega : 0 < q + 8) (hEq.symm ▸ dvd_mul_left e d)).trans
        (Nat.add_le_add_right (mem_Icc.mp hI).2 8)
    have hLog := Real.log_le_log (Nat.cast_pos.mpr he.pos) (Nat.cast_le.mpr hUpper)
    calc
      _ ≤ M * lambdaTwo (q + 8) := mul_le_mul_of_nonneg_right hA (lambdaTwo_nonneg _)
      _ = (2 * Real.log (d : ℝ) * Real.log (e : ℝ)) * M := by rw [hLambda, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLog (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) hM
  · apply Or.inl
    refine mem_filter.mpr ⟨hI, fun p hp => not_mem_rightRoots_of_five (hGood p hp) ?_⟩
    rw [ChenSquareSample.RoughModel.primes_eq] at hp
    exact fun h₇ hDiv => hSmall ⟨p, hp, h₇, hDiv⟩

#print axioms weighted_high_band_le
#print axioms squarefree_right_small_factor
#print axioms squarefree_lambdaTwo_le_log_sq
#print axioms right_five_sifted_of_large_factors
#print axioms high_band_cover_of_right_weight

end ChenHighBandFinite
