import QuantRowsToJoint39FourMoment
import QuantRowsToJoint39RawBound

/-!
# The auxiliary upper sieve on the four right-hand forms

The argument of the existing Brun box is the squarefree product of the
primes hit by the right-hand forms. Its divisor expansion gives an exact
finite residue mask for the Fourier estimate.
-/

namespace QuantRowsToJoint39Auxiliary

open Finset Filter ChenSquareSample ChenSquareSample.WindowModel
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates
open ChenAllResidueRows QuantRowsToJoint39FourMoment
open scoped Classical BigOperators Topology

open private ChenSquareSample.BrunCut.block_cover ChenSquareSample.BrunCut.block_prime
  ChenSquareSample.BrunCut.clean_blocks ChenSquareSample.BrunCut.clean_below
  ChenSquareSample.BrunCut.weight_zero ChenSquareSample.BrunCut.truncation_hits
  ChenSquareSample.WindowModel.distinct_divisors
  ChenSquareSample.RoughModel.tau_dvd ChenSquareSample.RoughModel.tau_mul_le
  ChenSquareSample.RoughModel.tau_pos ChenSquareSample.ChenMinor.scaled_power_slack
  ChenSquareSample.ChenMinor.floor_slack ChenSquareSample.ChenMinor.floor_upper
  ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask from
  Conjectures.Goldbach.ChenPrescribedProgressions
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

def rightProduct (q : ℕ) : ℕ := q * (q + 2) * (q + 6) * (q + 8)

def hitPrimes (Y q : ℕ) : Finset ℕ :=
  Y.primesLE.filter (fun p => 7 < p ∧ p ∣ rightProduct q)

def auxiliaryArgument (Y q : ℕ) : ℕ := ∏ p ∈ hitPrimes Y q, p

private theorem hit_prime {Y q p : ℕ} (hp : p ∈ hitPrimes Y q) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

theorem auxiliaryArgument_pos (Y q : ℕ) : 0 < auxiliaryArgument Y q :=
  prod_pos (fun _ hp => (hit_prime hp).pos)

theorem prime_dvd_argument_iff {Y q p : ℕ} (hp : p.Prime) :
    p ∣ auxiliaryArgument Y q ↔ p ∈ hitPrimes Y q := by
  have hprod : (auxiliaryArgument Y q).primeFactors = hitPrimes Y q :=
    Nat.primeFactors_prod (fun _ hp' => hit_prime hp')
  rw [← hprod]
  exact ⟨fun h => Nat.mem_primeFactors.mpr ⟨hp, h, (auxiliaryArgument_pos Y q).ne'⟩,
    Nat.dvd_of_mem_primeFactors⟩

def RightClean (Y q : ℕ) : Prop :=
  ∀ p ∈ Y.primesLE, 7 < p →
    ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8

theorem clean_argument_iff {Y t q : ℕ} (htY : t ≤ Y) :
    Clean t (auxiliaryArgument Y q) ↔ RightClean t q := by
  have hmem (p : ℕ) (hp : p ∈ t.primesLE) : p ∈ Y.primesLE :=
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans htY, Nat.prime_of_mem_primesLE hp⟩
  constructor
  · intro h p hp hp7
    have havoid : ¬ p ∣ rightProduct q :=
      fun hd => h p hp ((prime_dvd_argument_iff (Nat.prime_of_mem_primesLE hp)).mpr
        (mem_filter.mpr ⟨hmem p hp, hp7, hd⟩))
    simpa only [rightProduct, (Nat.prime_of_mem_primesLE hp).dvd_mul, not_or, and_assoc] using havoid
  · intro h p hp hd
    obtain ⟨_, hp7, hprod⟩ := mem_filter.mp
      ((prime_dvd_argument_iff (Nat.prime_of_mem_primesLE hp)).mp hd)
    have havoid := h p hp hp7
    simp only [rightProduct, (Nat.prime_of_mem_primesLE hp).dvd_mul] at hprod
    tauto

theorem rightClean_strip_five {Y q : ℕ} :
    RightClean Y q ↔ ∀ p ∈ Y.primesLE, 7 < p →
      ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ stripFive (q + 8) := by
  unfold RightClean
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  apply imp_congr_right
  intro hp7
  rw [prime_dvd_strip_iff (Nat.prime_of_mem_primesLE hp) (by omega)]

def rank {Y : ℕ} (H b : ℕ) (j : Index Y) : ℕ := 2 * (H + b * j.val)

noncomputable def upper (Y H b q : ℕ) : ℝ :=
  weight (rank (Y := Y) H b) (auxiliaryArgument Y q)

noncomputable def exactSelector (Y q : ℕ) : ℝ := if RightClean Y q then 1 else 0

theorem selector_bounds {Y : ℕ} (hY : 2 ≤ Y) (H b q : ℕ) :
    0 ≤ exactSelector Y q ∧ exactSelector Y q ≤ upper Y H b q := by
  have h : (∀ j p, p ∈ block Y j → ¬ p ∣ auxiliaryArgument Y q) ↔ RightClean Y q := by
    rw [← clean_argument_iff (le_refl Y)]
    unfold Clean
    rw [← ChenSquareSample.BrunCut.block_cover hY]
    exact ⟨fun h p hp => by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      exact h j p hj, fun h j p hp => h p (mem_biUnion.mpr ⟨j, mem_univ j, hp⟩)⟩
  have hu := sift_indicator_le_weight (block Y) (fun p => p ∣ auxiliaryArgument Y q)
    (fun j => H + b * j.val)
  have hite : (fun p : ℕ => @ite ℝ (p ∣ auxiliaryArgument Y q) (Classical.propDecidable _) 1 0) =
      (fun p : ℕ => if p ∣ auxiliaryArgument Y q then (1 : ℝ) else 0) := by
    funext p
    by_cases hp : p ∣ auxiliaryArgument Y q <;> simp [hp]
  rw [hite] at hu
  unfold exactSelector upper weight FareyBrun.box rank
  by_cases hc : RightClean Y q
  · exact ⟨by simp [hc], by simpa only [ite_eq_left hc, ite_eq_left (h.mpr hc)] using hu⟩
  · exact ⟨by simp [hc], by simpa only [ite_eq_right hc, ite_eq_right (mt h.mp hc)] using hu⟩

theorem upper_eq_one_of_clean {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) {q : ℕ}
    (hq : RightClean Y q) : upper Y H b q = 1 :=
  weight_clean hY ((clean_argument_iff (le_refl Y)).mpr hq) _

theorem truncation_even_hit_formula (P : Finset ℕ) (n r : ℕ) :
    truncation P (fun p => if p ∣ n then 1 else 0) (2 * r) =
      if hits P n = ∅ then 1 else (((hits P n).card - 1).choose (2 * r) : ℝ) := by
  by_cases h : hits P n = ∅
  · rw [ite_eq_left h, truncation_exact P n _ (by simp [h]), ite_eq_left h]
  · let U := hits P n
    have hU : 0 < U.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    have hcard : U.card - 1 + 1 = U.card := by omega
    rw [ite_eq_right h, ChenSquareSample.BrunCut.truncation_hits]
    have hTr : (∑ s ∈ smallSubsets U (2 * r), (-1 : ℝ)^s.card) =
        truncation U (fun _ => 1) (2 * r) := by
      simp only [truncation_eq_smallSubsets, prod_const_one, mul_one]
    rw [hTr]
    simp only [truncation, elementary, prod_const_one, sum_const, nsmul_eq_mul,
      mul_one, card_powersetCard]
    have hBin := Int.alternating_sum_range_choose_eq_choose (n := U.card - 1) (m := 2 * r)
    rw [hcard] at hBin
    have hBin' : (∑ k ∈ range (2 * r + 1), (-1 : ℝ)^k * (U.card.choose k : ℝ)) =
        (-1 : ℝ)^(2 * r) * ((U.card - 1).choose (2 * r) : ℝ) := by exact_mod_cast hBin
    simpa only [pow_mul, neg_one_sq, one_pow, one_mul] using hBin'

/-- The only surviving occupied blocks are those whose hit counts exceed their
    even ranks. Empty blocks contribute exactly one. -/
theorem upper_pos_iff (Y H b q : ℕ) :
    0 < upper Y H b q ↔
      ∀ j : Index Y, hits (block Y j) (auxiliaryArgument Y q) = ∅ ∨
        rank H b j < (hits (block Y j) (auxiliaryArgument Y q)).card := by
  let A (j : Index Y) := hits (block Y j) (auxiliaryArgument Y q)
  let F (j : Index Y) := if A j = ∅ then (1 : ℝ) else (((A j).card - 1).choose (rank H b j) : ℝ)
  have hprod : upper Y H b q = ∏ j : Index Y, F j := by
    unfold upper weight FareyBrun.box
    apply prod_congr rfl
    intro j _
    exact truncation_even_hit_formula _ _ _
  rw [hprod]
  constructor
  · intro hf j
    change A j = ∅ ∨ rank H b j < (A j).card
    by_cases hj : A j = ∅
    · exact Or.inl hj
    · refine Or.inr ?_
      by_contra! hk
      have hA : 0 < (A j).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hj)
      have he : F j = 0 := by
        unfold F
        rw [ite_eq_right hj, Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero]
      rw [prod_eq_zero (mem_univ j) he] at hf
      exact lt_irrefl 0 hf
  · intro h
    apply prod_pos
    intro j _
    have hj : A j = ∅ ∨ rank H b j < (A j).card := h j
    rcases hj with he | hr
    · simp only [F, ite_eq_left he, zero_lt_one]
    · have he : A j ≠ ∅ := by
        intro he
        change rank H b j < (A j).card at hr
        rw [he, card_empty] at hr
        omega
      change rank H b j < (A j).card at hr
      unfold F
      rw [ite_eq_right he]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))

def level (Y H b : ℕ) : ℕ := Y ^ (8 * (H + b))

theorem support_level {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) {d : ℕ}
    (hd : d ∈ support (rank (Y := Y) H b)) : 0 < d ∧ d ≤ level Y H b := by
  refine ⟨(support_spec _ hd).1, BrunCut.support_level hY _ (H + b) ?_ hd⟩
  intro j
  unfold rank
  nlinarith only [Nat.zero_le (H * j.val), Nat.zero_le b]

private theorem support_squarefree {Y : ℕ} (k : Index Y → ℕ) {d : ℕ}
    (hd : d ∈ support k) : Squarefree d := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hd
  have hprime := selected_primes (fun j _ hp => ChenSquareSample.BrunCut.block_prime j hp) hf
  have he : (selectedProduct f).primeFactors = selected f := Nat.primeFactors_prod hprime
  have hs := Nat.squarefree_prod_primeFactors (selectedProduct f)
  rw [he] at hs
  exact hs

private theorem dvd_argument_iff {Y d q : ℕ} (hd : Squarefree d) :
    d ∣ auxiliaryArgument Y q ↔ ∀ p ∈ d.primeFactors, p ∈ hitPrimes Y q := by
  constructor
  · intro h p hp
    exact (prime_dvd_argument_iff (Nat.prime_of_mem_primeFactors hp)).mp
      ((Nat.dvd_of_mem_primeFactors hp).trans h)
  · intro h
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    apply prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime)
    exact fun p hp => (prime_dvd_argument_iff (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp)

private theorem dvd_argument_mod {Y d q : ℕ} (hd : Squarefree d) :
    d ∣ auxiliaryArgument Y q ↔ d ∣ auxiliaryArgument Y (q % d) := by
  rw [dvd_argument_iff hd, dvd_argument_iff hd]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  have hq : q ≡ q % d [MOD p] :=
    (Nat.mod_modEq q d).symm.of_dvd (Nat.dvd_of_mem_primeFactors hp)
  have hprod : rightProduct q ≡ rightProduct (q % d) [MOD p] :=
    ((hq.mul (hq.add_right 2)).mul (hq.add_right 6)).mul (hq.add_right 8)
  have hzero : p ∣ rightProduct q ↔ p ∣ rightProduct (q % d) := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => hprod.symm.trans h, hprod.trans⟩
  simp only [hitPrimes, mem_filter, hzero]

noncomputable def residueCoefficient (Y H b d r : ℕ) : ℝ :=
  if d ∣ auxiliaryArgument Y r then coeff (rank (Y := Y) H b) d else 0

theorem residue_support_exact {Y H b d r : ℕ} (hd : d ∈ support (rank (Y := Y) H b)) :
    |residueCoefficient Y H b d r| =
      if ∀ p ∈ d.primeFactors, 7 < p ∧ p ∣ rightProduct r then 1 else 0 := by
  have hD : d ∣ auxiliaryArgument Y r ↔
      ∀ p ∈ d.primeFactors, 7 < p ∧ p ∣ rightProduct r := by
    rw [dvd_argument_iff (support_squarefree _ hd)]
    constructor
    · intro h p hp
      exact (mem_filter.mp (h p hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨(support_spec _ hd).2 hp, h p hp⟩
  unfold residueCoefficient
  by_cases ha : d ∣ auxiliaryArgument Y r
  · simp only [ite_eq_left ha, ite_eq_left (hD.mp ha), coeff, ite_eq_left hd, abs_pow, abs_neg, abs_one,
      one_pow]
  · simp only [ite_eq_right ha, ite_eq_right (mt hD.mpr ha), abs_zero]

noncomputable def residueCost (Y H b : ℕ) : ℝ :=
  ∑ d ∈ support (rank (Y := Y) H b), ∑ r ∈ range d, |residueCoefficient Y H b d r|

theorem upper_residue_expansion {Y : ℕ} (hY : 2 ≤ Y) (H b q : ℕ) :
    upper Y H b q =
      ∑ d ∈ support (rank (Y := Y) H b), ∑ r ∈ range d,
        if q % d = r then residueCoefficient Y H b d r else 0 := by
  rw [upper, weight_expansion hY]
  apply sum_congr rfl
  intro d hd
  rw [sum_eq_single (q % d)]
  · rw [ite_eq_left (show q % d = q % d from rfl), residueCoefficient]
    have he := dvd_argument_mod (Y := Y) (q := q) (support_squarefree _ hd)
    by_cases hdvd : d ∣ auxiliaryArgument Y q
    · rw [ite_eq_left hdvd, ite_eq_left (he.mp hdvd)]
    · rw [ite_eq_right hdvd, ite_eq_right (mt he.mpr hdvd)]
  · intro r _ hr
    exact ite_eq_right (Ne.symm hr)
  · intro hn
    exact (hn (mem_range.mpr (Nat.mod_lt _ (support_level hY H b hd).1))).elim

theorem residue_cost_bound {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) :
    residueCost Y H b ≤ ((level Y H b : ℕ) : ℝ)^2 := by
  let D := level Y H b
  let S := support (rank (Y := Y) H b)
  have hsub : S ⊆ Icc 1 D := fun d hd => mem_Icc.mpr (support_level hY H b hd)
  have hcard : S.card ≤ D := by
    have hc := card_le_card hsub
    simpa [Nat.card_Icc] using hc
  calc
    _ ≤ ∑ d ∈ S, (d : ℝ) := by
      apply sum_le_sum
      intro d _
      calc
        _ ≤ ∑ _r ∈ range d, (1 : ℝ) := by
          apply sum_le_sum
          intro r _
          unfold residueCoefficient
          split_ifs
          · exact coeff_bound _ _
          · norm_num
        _ = _ := by simp
    _ ≤ ∑ _d ∈ S, (D : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact_mod_cast (support_level hY H b hd).2
    _ = (S.card : ℝ) * D := by simp
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

theorem fourier_upper_exact {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) {S : Finset ℕ}
    {u : ℕ → ℝ} {M : ℝ} (hu : FourierBound S u M) :
    FourierBound S (fun q => u q * upper Y H b q) (residueCost Y H b * M) := by
  let K := support (rank (Y := Y) H b)
  let c := residueCoefficient Y H b
  have hsum :
      FourierBound S (fun q => ∑ d ∈ K, ∑ r ∈ range d,
        c d r * ChenPrescribedProgressions.mask d r u q)
        (∑ d ∈ K, ∑ r ∈ range d, |c d r| * M) := by
    apply FourierBound.sum
    intro d hd
    apply FourierBound.sum
    intro r hr
    exact (ChenPrescribedProgressions.fourier_mask
      (support_level hY H b hd).1 (mem_range.mp hr) hu).smul (c d r)
  simp_rw [← sum_mul] at hsum
  apply hsum.congr
  intro q _
  rw [upper_residue_expansion hY, mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  change c d r * (if q % d = r then u q else 0) =
    u q * (if q % d = r then c d r else 0)
  split_ifs <;> ring

theorem fourier_upper {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) {S : Finset ℕ}
    {u : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : FourierBound S u M) :
    FourierBound S (fun q => u q * upper Y H b q) (((level Y H b : ℕ) : ℝ)^2 * M) :=
  (fourier_upper_exact hY H b hu).mono (mul_le_mul_of_nonneg_right (residue_cost_bound hY H b) hM)

noncomputable def savingExponent (α : ℝ) : ℝ := α / (2 : ℝ)^28

noncomputable def maskExponent (α : ℝ) (H b : ℕ) : ℝ :=
  α / ((2 : ℝ)^40 * ((H : ℝ) + b + 1))

/-- The explicit witnesses chosen in the source proofs agree for every
    sufficiently large rank. The medium exponent is fixed before the rank
    is chosen. This assertion concerns the arithmetic of the witnesses. -/
theorem source_exponents_at_large_rank {η τ κmed : ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hk : 0 < κmed) :
    ∀ᶠ Q : ℕ in atTop,
      let α := rankAlpha Q
      let ρ := min (α / 2) (min (η / 32) (τ / 32))
      let rows := min κmed (min (ρ / (2 : ℝ)^25) (ρ / (2 : ℝ)^25))
      let residual := min (arcExponent Q / (2 : ℝ)^21) (α / 16)
      min rows residual / 4 = savingExponent α := by
  let t := min (min (η / 16) (τ / 16)) (κmed * (2 : ℝ)^26)
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / t)
  filter_upwards [eventually_ge_atTop (max 4096 M)] with Q hQ
  let x : ℝ := Q
  let α := rankAlpha Q
  have hQb : (4096 : ℝ) ≤ x := Nat.cast_le.mpr ((le_max_left ..).trans hQ)
  have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 4096).trans hQb
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hα : 0 < α := by change 0 < 1 / x^3; positivity
  have hsmall : α ≤ t := by
    have h1 : 1 / t < x := hM.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hQ))
    have htx : 1 / x ≤ t := (div_le_iff₀ hx).mpr (by
      have h2 := (div_lt_iff₀ ht).mp h1
      linarith only [h2])
    change 1 / x^3 ≤ t
    exact (one_div_le_one_div_of_le hx (by
      simpa only [pow_one] using (pow_le_pow_right₀ hx₁ (show 1 ≤ 3 by decide)))).trans htx
  have hρ : min (α / 2) (min (η / 32) (τ / 32)) = α / 2 := by
    apply min_eq_left
    apply le_min
    · have hu := hsmall.trans ((min_le_left ..).trans (min_le_left ..) : t ≤ η / 16)
      linarith only [hu]
    · have hu := hsmall.trans ((min_le_left ..).trans (min_le_right ..) : t ≤ τ / 16)
      linarith only [hu]
  have hRows : α / 2 / (2 : ℝ)^25 ≤ κmed := by
    have hu := hsmall.trans (min_le_right .. : t ≤ κmed * (2 : ℝ)^26)
    norm_num at hu ⊢
    linarith only [hu]
  have hArc : α / 16 ≤ arcExponent Q / (2 : ℝ)^21 := by
    have hSq : (2 : ℝ)^23 ≤ x^2 := (by norm_num : (2 : ℝ)^23 ≤ (4096 : ℝ)^2).trans
      (pow_le_pow_left₀ (by norm_num) hQb 2)
    change 1 / x^3 / 16 ≤ 1 / x / 64 / (2 : ℝ)^21
    field_simp [hx.ne']
    norm_num at hSq ⊢
    nlinarith only [hSq, mul_le_mul_of_nonneg_left hSq hx.le]
  have hCompare : α / 2 / (2 : ℝ)^25 ≤ α / 16 := by
    norm_num
    linarith only [hα]
  change min (min κmed (min (_ / (2 : ℝ)^25) (_ / (2 : ℝ)^25)))
      (min (arcExponent Q / (2 : ℝ)^21) (α / 16)) / 4 = savingExponent α
  rw [hρ, min_self, min_eq_right hRows, min_eq_right hArc, min_eq_left hCompare]
  unfold savingExponent
  norm_num
  ring

theorem mask_exponent_slack {α : ℝ} (hα : 0 < α) (H b : ℕ) :
    maskExponent α H b * ((16 * (H + b) : ℕ) : ℝ) < savingExponent α / 2 := by
  have hfrac : ((16 * (H + b) : ℕ) : ℝ) / ((2 : ℝ)^40 * ((H : ℝ) + b + 1)) <
      1 / (2 : ℝ)^29 := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    norm_num
    linarith only [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) b]
  calc
    _ = (((16 * (H + b) : ℕ) : ℝ) / ((2 : ℝ)^40 * ((H : ℝ) + b + 1))) * α := by
      unfold maskExponent
      ring
    _ < (1 / (2 : ℝ)^29) * α := mul_lt_mul_of_pos_right hfrac hα
    _ = _ := by norm_num [savingExponent]; ring

/-- The residue cost consumes at most half of the input power saving.
    An additional fixed residue class can be imposed with no further loss. -/
theorem fourier_upper_power {γ κ : ℝ} (hγ : 0 ≤ γ) (H b : ℕ)
    (hslack : γ * ((16 * (H + b) : ℕ) : ℝ) < κ / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ (Y : ℕ), 2 ≤ Y → (Y : ℝ) ≤ ((3 * N : ℕ) : ℝ) ^ γ →
      ∀ (S : Finset ℕ) (u : ℕ → ℝ), FourierBound S u ((N : ℝ) ^ (1 - κ)) →
      FourierBound S (fun q => u q * upper Y H b q) ((N : ℝ) ^ (1 - κ / 2)) := by
  let a := γ * ((16 * (H + b) : ℕ) : ℝ)
  have ha : 0 ≤ a := mul_nonneg hγ (Nat.cast_nonneg _)
  filter_upwards [
    ChenSquareSample.ChenMinor.scaled_power_slack ha hslack 1 (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with N hN hN₁ Y hY hcut S u hu
  have hCost : ((level Y H b : ℕ) : ℝ)^2 ≤ (N : ℝ) ^ (κ / 2) := by
    calc
      _ = (Y : ℝ) ^ (16 * (H + b) : ℕ) := by
        simp only [level, Nat.cast_pow, ← pow_mul]
        congr 1
        omega
      _ ≤ ((3 * N : ℕ) : ℝ) ^ a := by
        rw [show a = γ * ((16 * (H + b) : ℕ) : ℝ) from rfl,
          Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcut _
      _ ≤ _ := by simpa only [one_mul] using hN (3 * N) (by omega)
  have hM : 0 ≤ (N : ℝ) ^ (1 - κ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (fourier_upper hY H b hM hu).mono
  apply (mul_le_mul_of_nonneg_right hCost hM).trans_eq
  rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega : 0 < N))]
  congr 1
  ring

theorem fourier_upper_power_on_row {S : Finset ℕ} {u : ℕ → ℝ} {M : ℝ} {d r : ℕ}
    (hd : 0 < d) (hr : r < d) (hu : FourierBound S u M) :
    FourierBound S (fun q => if q % d = r then u q else 0) M :=
  ChenPrescribedProgressions.fourier_mask hd hr hu

theorem power_cutoff_log_scale {γ α : ℝ} (hγ : 0 < γ) (hγα : γ ≤ 2 * α) :
    ∀ᶠ N : ℕ in atTop,
      let B := 3 * N
      let Y := powerFloor B γ
      2 ≤ Y ∧ Y ≤ powerFloor B (2 * α) ∧ (Y : ℝ) ≤ (B : ℝ)^γ ∧
        γ / 4 * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) := by
  have hN := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    (ChenSquareSample.ChenMinor.floor_slack (a := γ / 2) (b := γ)
      (by positivity) (by linarith only [hγ]) 2)
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hfloor hN₁ B Y
  change (B : ℝ)^(γ / 2) + 2 ≤ (Y : ℝ) at hfloor
  have hB₁ : (3 : ℝ) ≤ B := by
    exact_mod_cast (show 3 ≤ B by unfold B; omega)
  have hB : 0 < (B : ℝ) := by linarith only [hB₁]
  have hB2 : (B : ℝ) + 3 ≤ (B : ℝ)^2 := by
    have h₂ : 2 * (B : ℝ) ≤ (B : ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (B : ℝ) - 2 by linarith only [hB₁]) hB.le]
    linarith only [h₂, hB₁]
  have hY : 2 ≤ Y := by
    have hp := Real.rpow_nonneg hB.le (γ / 2)
    have hY' : (2 : ℝ) ≤ Y := by linarith only [hfloor, hp]
    exact_mod_cast hY'
  have hP : (B : ℝ)^(γ / 2) ≤ (Y : ℝ) := by linarith only [hfloor]
  refine ⟨hY, Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hB₁]) hγα),
    ChenSquareSample.ChenMinor.floor_upper B γ, ?_⟩
  have hlog := Real.log_le_log (by positivity : 0 < (B : ℝ) + 3) hB2
  have hlogY := Real.log_le_log (Real.rpow_pos_of_pos hB _) hP
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  rw [Real.log_rpow hB] at hlogY
  calc
    _ ≤ (γ / 4) * (2 * Real.log (B : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (γ / 2) * Real.log (B : ℝ) := by ring
    _ ≤ _ := hlogY

private theorem strip_pos (q : ℕ) : 0 < stripFive (q + 8) := by
  unfold stripFive
  split_ifs with h
  · exact Nat.div_pos (by omega) (by decide)
  · omega

theorem argument_divisor_count_le {Y q : ℕ} (hq : 0 < q) :
    ((auxiliaryArgument Y q).divisors.card : ℝ) ≤ rightDivisorMoment 1 q := by
  let a := q * (q + 2)
  let c := (q + 6) * stripFive (q + 8)
  have h₀ : 0 < q + 2 := by omega
  have h₁ : 0 < q + 6 := by omega
  have h₂ := strip_pos q
  have ha : 0 < a := Nat.mul_pos hq h₀
  have hc : 0 < c := Nat.mul_pos h₁ h₂
  have hdvd : auxiliaryArgument Y q ∣ a * c := by
    unfold auxiliaryArgument
    apply prod_primes_dvd _ (fun _ hp => (hit_prime hp).prime)
    intro p hp
    have hPrime := hit_prime hp
    have ⟨_, h7, hprod⟩ := mem_filter.mp hp
    simp only [rightProduct, hPrime.dvd_mul] at hprod
    simp only [a, c, hPrime.dvd_mul, prime_dvd_strip_iff hPrime (by omega : p ≠ 5)]
    tauto
  have hb := (ChenSquareSample.RoughModel.tau_dvd (Nat.mul_pos ha hc) hdvd).trans
    ((ChenSquareSample.RoughModel.tau_mul_le ha hc).trans
      (Nat.mul_le_mul (ChenSquareSample.RoughModel.tau_mul_le hq h₀)
        (ChenSquareSample.RoughModel.tau_mul_le h₁ h₂)))
  simpa only [rightDivisorMoment, divisorMoment, pow_one, Nat.cast_mul] using
    (Nat.cast_le (α := ℝ)).mpr hb

theorem upper_le_divisor_moment {Y q : ℕ} (hY : 2 ≤ Y) (hq : 0 < q) (H b : ℕ) :
    upper Y H b q ≤ rightDivisorMoment 1 q :=
  (le_abs_self _).trans ((weight_cap hY _ (auxiliaryArgument_pos Y q)).trans
    (argument_divisor_count_le hq))

theorem right_divisor_moment_nonneg (m q : ℕ) : 0 ≤ rightDivisorMoment m q := by
  unfold rightDivisorMoment divisorMoment
  positivity

theorem bottom_rank_payment {Y q : ℕ} (hY : 2 ≤ Y) (hq : 0 < q) (H b : ℕ)
    (hgap : 0 < upper Y H b q - exactSelector Y q) :
    ∃ j : Index Y, RightClean (bottom j) q ∧
      rank H b j < (hits (block Y j) (auxiliaryArgument Y q)).card ∧
      upper Y H b q - exactSelector Y q ≤ rightDivisorMoment 2 q / (2 : ℝ) ^ rank H b j := by
  let n := auxiliaryArgument Y q
  have hNonclean : ¬ Clean Y n := by
    intro hn
    have hRight : RightClean Y q := (clean_argument_iff (le_refl Y)).mp hn
    rw [upper_eq_one_of_clean hY H b hRight, exactSelector, ite_eq_left hRight, sub_self] at hgap
    exact lt_irrefl 0 hgap
  let occupied := univ.filter (fun j : Index Y => hits (block Y j) n ≠ ∅)
  have hOcc : occupied.Nonempty := by
    by_contra! h
    apply hNonclean
    apply (ChenSquareSample.BrunCut.clean_blocks hY).mpr
    intro i
    have hi : i ∉ occupied := by rw [h]; exact notMem_empty _
    simpa only [occupied, mem_filter, mem_univ, true_and, not_not] using hi
  let j := occupied.max' hOcc
  have hj : hits (block Y j) n ≠ ∅ := (mem_filter.mp (occupied.max'_mem hOcc)).2
  have hClear (i : Index Y) (hi : j < i) : hits (block Y i) n = ∅ := by
    have hn : i ∉ occupied := fun h => hi.not_ge (occupied.le_max' i h)
    simpa only [occupied, mem_filter, mem_univ, true_and, not_not] using hn
  have hClean := (clean_argument_iff (bottom_le hY j)).mp
    (ChenSquareSample.BrunCut.clean_below hY j hClear)
  have hRank : rank H b j < (hits (block Y j) n).card := by
    by_contra! hle
    have hzero : upper Y H b q = 0 := ChenSquareSample.BrunCut.weight_zero _ j hj hle
    have hf := (selector_bounds hY H b q).1
    linarith only [hgap, hzero, hf]
  have hsub : hits (block Y j) n ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨ChenSquareSample.BrunCut.block_prime j (mem_filter.mp hp).1, (mem_filter.mp hp).2,
        (auxiliaryArgument_pos Y q).ne'⟩
  have hcount : 2 ^ rank H b j ≤ n.divisors.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hRank.le.trans (card_le_card hsub))).trans
      (ChenSquareSample.WindowModel.distinct_divisors (auxiliaryArgument_pos Y q))
  have hpay : (2 : ℝ) ^ rank H b j ≤ rightDivisorMoment 1 q :=
    (by exact_mod_cast hcount : (2 : ℝ) ^ rank H b j ≤ (n.divisors.card : ℝ)).trans
      (argument_divisor_count_le hq)
  have hgapD : upper Y H b q - exactSelector Y q ≤ rightDivisorMoment 1 q :=
    (sub_le_self _ (selector_bounds hY H b q).1).trans (upper_le_divisor_moment hY hq H b)
  have hpow : rightDivisorMoment 1 q * rightDivisorMoment 1 q = rightDivisorMoment 2 q := by
    simp only [rightDivisorMoment, divisorMoment, pow_one]
    ring
  refine ⟨j, hClean, hRank, (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr ?_⟩
  exact (mul_le_mul hgapD hpay (le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 2) _))
    (right_divisor_moment_nonneg 1 q)).trans_eq hpow

private theorem divisor_moment_nonneg (m q : ℕ) : 0 ≤ divisorMoment m q := by
  unfold divisorMoment
  positivity

theorem divisor_moment_le_right (m q : ℕ) : divisorMoment m q ≤ rightDivisorMoment m q := by
  have h6 : (1 : ℝ) ≤ (q + 6).divisors.card :=
    Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))
  have h8 : (1 : ℝ) ≤ (stripFive (q + 8)).divisors.card :=
    Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (strip_pos q))
  unfold rightDivisorMoment
  exact le_mul_of_one_le_right (divisor_moment_nonneg m q)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h6) (one_le_pow₀ h8))

private theorem right_moment_mul (m k q : ℕ) :
    rightDivisorMoment m q * rightDivisorMoment k q = rightDivisorMoment (m + k) q := by
  simp only [rightDivisorMoment, divisorMoment, pow_add]
  ring

theorem weighted_gap_by_slices {Y q : ℕ} (hY : 2 ≤ Y) (hq : 0 < q) (H b m : ℕ) :
    divisorMoment m q * (upper Y H b q - exactSelector Y q) ≤
      ∑ j : Index Y, (1 / (2 : ℝ)^rank H b j) *
        (if RightClean (bottom j) q then rightDivisorMoment (m + 2) q else 0) := by
  let F (j : Index Y) := (1 / (2 : ℝ)^rank H b j) *
    (if RightClean (bottom j) q then rightDivisorMoment (m + 2) q else 0)
  have hF (j : Index Y) : 0 ≤ F j := by
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · exact right_divisor_moment_nonneg _ _
    · exact le_rfl
  by_cases hg : 0 < upper Y H b q - exactSelector Y q
  · obtain ⟨j, hClean, _, hj⟩ := bottom_rank_payment hY hq H b hg
    refine le_trans ?_ (single_le_sum (f := F) (fun j _ => hF j) (mem_univ j))
    calc
      _ ≤ rightDivisorMoment m q * (rightDivisorMoment 2 q / (2 : ℝ)^rank H b j) :=
        mul_le_mul (divisor_moment_le_right m q) hj hg.le (right_divisor_moment_nonneg _ _)
      _ = F j := by
        rw [show F j = (1 / (2 : ℝ)^rank H b j) * rightDivisorMoment (m + 2) q by
          simp only [F, ite_eq_left hClean], ← right_moment_mul]
        ring
  · have he : upper Y H b q - exactSelector Y q = 0 :=
      le_antisymm (le_of_not_gt hg) (sub_nonneg.mpr (selector_bounds hY H b q).2)
    rw [he, mul_zero]
    exact sum_nonneg (fun j _ => hF j)

private theorem geometric_rank_payment {Y : ℕ} (H b D : ℕ) (hb : D + 1 ≤ 2 * b)
    {ζ : ℝ} (hζ : 0 < ζ) :
    (∑ j : Index Y, (1 / (2 : ℝ)^rank H b j) * (((2 : ℝ)^(j.val + 1)) / ζ)^D) ≤
      2 * (2 / ζ)^D / (2 : ℝ)^(2 * H) := by
  have hpt (j : Index Y) :
      (1 / (2 : ℝ)^rank H b j) * (((2 : ℝ)^(j.val + 1)) / ζ)^D ≤
        ((2 / ζ)^D / (2 : ℝ)^(2 * H)) * (1 / (2 : ℝ))^j.val := by
    have he : (j.val + 1) * D + (2 * H + j.val) ≤ D + rank H b j := by
      have hh := Nat.mul_le_mul_right j.val hb
      unfold rank
      nlinarith only [hh]
    calc
      _ = (2 : ℝ)^((j.val + 1) * D) / (ζ^D * (2 : ℝ)^rank H b j) := by
        rw [div_pow, ← pow_mul]
        ring
      _ ≤ (2 : ℝ)^D / (ζ^D * (2 : ℝ)^(2 * H + j.val)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hp := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) (pow_nonneg hζ.le D)
        simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using hp
      _ = _ := by
        rw [div_pow, one_div_pow, pow_add]
        ring
  apply (sum_le_sum (fun j _ => hpt j)).trans
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => (1 / (2 : ℝ))^j)]
  exact (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)).trans_eq (by ring)

/-- On the physical Chen block, the gap between the auxiliary upper weight
    and the exact right selector is paid by the same six-root density as the
    main term. The error's adjacent-pair moment may have any fixed order. -/
theorem relative_upper_debit (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (Y z H b : ℕ) (ζ M L : ℝ) (mLeft u : ℕ → ℝ),
      2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut (3 * N) 131072 → D + 1 ≤ 2 * b →
      (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ rightWheel q ∧
        Clean z (T - q) ∧ Clean z (T - q + 2)) →
      0 < ζ → ζ ≤ 1 → ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      0 ≤ M → 0 ≤ L →
      (∀ q ∈ A, 0 ≤ mLeft (T - q) ∧ mLeft (T - q) ≤ M ∧ |u q| ≤ L * divisorMoment m q) →
      (∑ q ∈ A, mLeft (T - q) * |u q| * (upper Y H b q - exactSelector Y q)) ≤
        M * L * (C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) z) *
          (2 * (2 / ζ)^D / (2 : ℝ)^(2 * H)) := by
  obtain ⟨C, D, hC, hm⟩ := physical_right_slice_moment (m + 2)
  refine ⟨C, D, hC, ?_⟩
  filter_upwards [hm] with N hN T A Y z H b ζ M L mLeft u hY hYz hz hb hA hζ hζ₁ hscale hM hL hu
  let B := 3 * N
  let V := C * (B : ℝ) * density (rightRoots T) z
  let coeff' (j : Index Y) := 1 / (2 : ℝ)^rank H b j
  let incl (j : Index Y) (q : ℕ) :=
    if RightClean (bottom j) q then rightDivisorMoment (m + 2) q else 0
  have hc (j : Index Y) : 0 ≤ coeff' j := by unfold coeff'; positivity
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _))
    (QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2))
  have hrow (j : Index Y) :
      (∑ q ∈ A, incl j q) ≤ V * (((2 : ℝ)^(j.val + 1)) / ζ)^D := by
    have hjz := (bottom_le hY j).trans hYz
    unfold incl
    rw [← sum_filter]
    have hSlice := hN T (A.filter (RightClean (bottom j))) (bottom j) z hjz hz (by
      intro q hq
      obtain ⟨hqA, hRight⟩ := mem_filter.mp hq
      obtain ⟨hBlock, hqT, hWheel, hLeft, hLeft'⟩ := hA q hqA
      refine ⟨hBlock, hqT, hWheel, fun p hp h7 => ?_⟩
      obtain ⟨ha, hc, hd, he⟩ := hRight p hp h7
      exact ⟨ha, hc, hd, he, clean_mono hjz hLeft p hp, clean_mono hjz hLeft' p hp⟩)
    have hRatio : comparisonRatio B (bottom j) ≤ ((2 : ℝ)^(j.val + 1)) / ζ :=
      ChenSquareSample.RoughModel.edge_log_ratio hζ hζ₁ (by omega) hscale (j.val + 1)
    have hRatio₀ : 0 ≤ comparisonRatio B (bottom j) := by
      unfold comparisonRatio
      have ha := Real.log_nonneg (show 1 ≤ (B : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
      have hbb := Real.log_nonneg (show 1 ≤ (bottom j : ℝ) + 1 by
        linarith only [Nat.cast_nonneg (α := ℝ) (bottom j)])
      exact div_nonneg (by linarith only [ha]) (by linarith only [hbb])
    exact hSlice.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio₀ hRatio D) hV)
  have hpt (q : ℕ) (hq : q ∈ A) :
      mLeft (T - q) * |u q| * (upper Y H b q - exactSelector Y q) ≤
        M * L * ∑ j : Index Y, coeff' j * incl j q := by
    obtain ⟨hLeft, hLeftM, hErr⟩ := hu q hq
    have hgap := sub_nonneg.mpr (selector_bounds hY H b q).2
    have hq₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA q hq).1).1
    have hpay := weighted_gap_by_slices hY hq₀ H b m
    calc
      _ ≤ (M * (L * divisorMoment m q)) * (upper Y H b q - exactSelector Y q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hLeftM hErr (abs_nonneg _) hM) hgap
      _ = M * L * (divisorMoment m q * (upper Y H b q - exactSelector Y q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpay (mul_nonneg hM hL)
  apply (sum_le_sum hpt).trans
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum]
  rw [mul_assoc (M * L) V]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hL)
  have he (j : Index Y) :
      coeff' j * (V * (((2 : ℝ)^(j.val + 1)) / ζ)^D) =
        V * (coeff' j * (((2 : ℝ)^(j.val + 1)) / ζ)^D) := by ring
  apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hc j))).trans
  simp_rw [he]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_rank_payment H b D hb hζ) hV

/-- Apply the debit bound to the actual error and main weight of the
    original Chen block. The main weight itself supplies the left-hand clean
    conditions on its support. -/
theorem relative_upper_debit_actual :
    ∃ (C₀ : ℝ) (D : ℕ), 0 < C₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (Q b₀ Y H b : ℕ) (η τ C δ ζ : ℝ),
      let B := 3 * N
      let z := smallCut B Q
      let m := fun t => modelScalar B Q η τ * roughWeight (2 * N) z t
      let u := onBlock N (fun t => blockRaw B Q b₀ η τ t - blockCore B Q b₀ η τ t)
      2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut B 131072 → D + 1 ≤ 2 * b →
      (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ rightWheel q) →
      0 < ζ → ζ ≤ 1 → ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      0 ≤ C → δ ≤ 1 → 0 ≤ modelScalar B Q η τ → CoreBounds N B Q b₀ η τ C δ →
      (∑ q ∈ A, m (T - q) * |u q| * (upper Y H b q - exactSelector Y q)) ≤
        ((5 * C^3) * Real.log B) * ((8 + 149 * C^3) * Real.log B) *
          (C₀ * (B : ℝ) * density (rightRoots T) z) *
          (2 * (2 / ζ)^D / (2 : ℝ)^(2 * H)) := by
  obtain ⟨C₀, D, hC₀, hpay⟩ := relative_upper_debit 4
  refine ⟨C₀, D, hC₀, ?_⟩
  filter_upwards [hpay, eventually_ge_atTop (1 : ℕ)] with N hpay hN T A Q b₀ Y H b η τ C δ ζ
    B z m u hY hYz hz hb hA hζ hζ₁ hlog hC hδ hScalar core
  let A' := A.filter (fun q => Clean z (T - q) ∧ Clean z (T - q + 2))
  let F (q : ℕ) := m (T - q) * |u q| * (upper Y H b q - exactSelector Y q)
  have hsum : (∑ q ∈ A', F q) = ∑ q ∈ A, F q := by
    apply sum_subset (filter_subset ..)
    intro q hq hq'
    have hno : ¬ (Clean z (T - q) ∧ Clean z (T - q + 2)) :=
      fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
    have hm0 : m (T - q) = 0 := by
      unfold m
      rw [rough_on_block, onBlock]
      split_ifs
      · rw [ind, ite_eq_right hno, mul_zero]
      · rw [mul_zero]
    simp only [F, hm0, zero_mul]
  change (∑ q ∈ A, F q) ≤ _
  rw [← hsum]
  have hL : 0 ≤ Real.log B := Real.log_natCast_nonneg _
  have hModel : modelScalar B Q η τ ≤ (5 * C^3) * Real.log B :=
    by linarith only [core.scalar, hL]
  refine hpay T A' Y z H b ζ _ _ m u hY hYz hz hb ?_ hζ hζ₁ hlog (by positivity) (by positivity) ?_
  · intro q hq
    obtain ⟨hqA, hp, hp2⟩ := mem_filter.mp hq
    obtain ⟨hqI, hqT, hWheel⟩ := hA q hqA
    exact ⟨hqI, hqT, hWheel, hp, hp2⟩
  · intro q hq
    have hqI := (hA q (mem_filter.mp hq).1).1
    have hW := rough_weight_bounds (2 * N) z (T - q)
    refine ⟨mul_nonneg hScalar hW.1, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hW.2 hScalar).trans (by simpa only [mul_one] using hModel)
    · exact QuantRowsToJoint39RawBound.block_error_divisor_bound rfl hN (hY.trans hYz) hC hδ hScalar core hqI

#print axioms selector_bounds
#print axioms upper_pos_iff
#print axioms residue_support_exact
#print axioms upper_residue_expansion
#print axioms fourier_upper
#print axioms source_exponents_at_large_rank
#print axioms fourier_upper_power
#print axioms power_cutoff_log_scale
#print axioms bottom_rank_payment
#print axioms relative_upper_debit
#print axioms relative_upper_debit_actual

end QuantRowsToJoint39Auxiliary
