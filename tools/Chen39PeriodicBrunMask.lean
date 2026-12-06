import QuantRowsToJoint39Auxiliary

/-! The Brun upper mask for a family of local residue predicates. -/
namespace Chen39PeriodicBrunMask

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates
open QuantRowsToJoint39Auxiliary (rank)
open scoped Classical BigOperators Topology

open private ChenSquareSample.BrunCut.clean_blocks ChenSquareSample.BrunCut.clean_below
  ChenSquareSample.BrunCut.weight_zero ChenSquareSample.BrunCut.block_prime
  ChenSquareSample.WindowModel.distinct_divisors ChenSquareSample.ChenMinor.scaled_power_slack
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Auxiliary.support_squarefree from QuantRowsToJoint39Auxiliary
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask from
  Conjectures.Goldbach.ChenPrescribedProgressions

abbrev LocalPredicate := (p : ℕ) → ZMod p → Prop

noncomputable def hitPrimes (P : LocalPredicate) (Y n : ℕ) : Finset ℕ :=
  Y.primesLE.filter (fun p => P p (n : ZMod p))

noncomputable def argument (P : LocalPredicate) (Y n : ℕ) : ℕ := ∏ p ∈ hitPrimes P Y n, p

private theorem hit_prime {P : LocalPredicate} {Y n p : ℕ} (h : p ∈ hitPrimes P Y n) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp h).1

theorem argument_pos (P : LocalPredicate) (Y n : ℕ) : 0 < argument P Y n :=
  prod_pos fun _ hp => (hit_prime hp).pos

theorem prime_dvd_iff {P : LocalPredicate} {Y n p : ℕ} (hp : p.Prime) :
    p ∣ argument P Y n ↔ p ∈ hitPrimes P Y n := by
  have h : (argument P Y n).primeFactors = hitPrimes P Y n := Nat.primeFactors_prod (fun _ h => hit_prime h)
  rw [← h]
  exact ⟨fun h => hp.mem_primeFactors h (argument_pos P Y n).ne',Nat.dvd_of_mem_primeFactors⟩

theorem clean_iff {P : LocalPredicate} {Y t n : ℕ} (ht : t ≤ Y) :
    Clean t (argument P Y n) ↔ ∀ p ∈ t.primesLE, ¬ P p (n : ZMod p) := by
  unfold Clean
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [prime_dvd_iff (Nat.prime_of_mem_primesLE hp),hitPrimes,mem_filter]
  have hpY := Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans ht,Nat.prime_of_mem_primesLE hp⟩
  simp only [hpY,true_and]

private theorem squarefree_dvd_iff {P : LocalPredicate} {Y n d : ℕ} (hd : Squarefree d) :
    d ∣ argument P Y n ↔ ∀ p ∈ d.primeFactors, p ∈ hitPrimes P Y n := by
  constructor
  · intro h p hp
    exact (prime_dvd_iff (Nat.prime_of_mem_primeFactors hp)).mp ((Nat.dvd_of_mem_primeFactors hp).trans h)
  · intro h
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
    apply prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime)
    exact fun p hp => (prime_dvd_iff (Nat.prime_of_mem_primeFactors hp)).mpr (h p hp)

theorem periodic_divisibility {P : LocalPredicate} {Y n d : ℕ} (hd : Squarefree d) :
    d ∣ argument P Y n ↔ d ∣ argument P Y (n % d) := by
  rw [squarefree_dvd_iff hd,squarefree_dvd_iff hd]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  have hm := (Nat.mod_modEq n d).symm.of_dvd (Nat.dvd_of_mem_primeFactors hp)
  have he := (ZMod.natCast_eq_natCast_iff' n (n%d) p).mpr hm
  simp only [hitPrimes,mem_filter,he]

noncomputable def upper (P : LocalPredicate) (Y H b n : ℕ) : ℝ :=
  weight (rank (Y := Y) H b) (argument P Y n)

noncomputable def selector (P : LocalPredicate) (Y n : ℕ) : ℝ := if Clean Y (argument P Y n) then 1 else 0

theorem selector_bounds {P : LocalPredicate} {Y : ℕ} (hY : 2 ≤ Y) (H b n : ℕ) :
    0 ≤ selector P Y n ∧ selector P Y n ≤ upper P Y H b n := by
  have h := sift_indicator_le_weight (block Y) (fun p => p ∣ argument P Y n) (fun j => H+b*j.val)
  have hite : (fun p : ℕ => @ite ℝ (p ∣ argument P Y n) (Classical.propDecidable _) 1 0) =
      (fun p : ℕ => if p ∣ argument P Y n then (1 : ℝ) else 0) := by
    funext p
    by_cases hp : p ∣ argument P Y n <;> simp [hp]
  rw [hite] at h
  have htest : (∀ j p, p ∈ block Y j → ¬ p ∣ argument P Y n) ↔ Clean Y (argument P Y n) := by
    rw [ChenSquareSample.BrunCut.clean_blocks hY]
    constructor
    · intro h i
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact h i p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    · intro h i p hp hD
      exact (notMem_empty p) ((h i) ▸ (mem_filter.mpr ⟨hp,hD⟩ : p ∈ hits (block Y i) (argument P Y n)))
  unfold upper weight FareyBrun.box rank
  by_cases hc : Clean Y (argument P Y n)
  · exact ⟨by simp [selector,hc],by simpa only [selector,ite_eq_left hc,ite_eq_left (htest.mpr hc)] using h⟩
  · exact ⟨by simp [selector,hc],by simpa only [selector,ite_eq_right hc,ite_eq_right (mt htest.mp hc)] using h⟩

noncomputable def coefficient (P : LocalPredicate) (Y H b d r : ℕ) : ℝ :=
  if d ∣ argument P Y r then coeff (rank (Y := Y) H b) d else 0

noncomputable def residueCost (P : LocalPredicate) (Y H b : ℕ) : ℝ :=
  ∑ d ∈ support (rank (Y := Y) H b), ∑ r ∈ range d, |coefficient P Y H b d r|

theorem expansion {P : LocalPredicate} {Y : ℕ} (hY : 2 ≤ Y) (H b n : ℕ) :
    upper P Y H b n = ∑ d ∈ support (rank (Y := Y) H b), ∑ r ∈ range d,
      if n%d = r then coefficient P Y H b d r else 0 := by
  rw [upper,weight_expansion hY]
  apply sum_congr rfl
  intro d hd
  rw [sum_eq_single (n%d)]
  · rw [ite_eq_left rfl,coefficient]
    have he := periodic_divisibility (P := P) (Y := Y) (n := n)
      (QuantRowsToJoint39Auxiliary.support_squarefree _ hd)
    simp only [he]
  · intro r _ hr
    exact ite_eq_right (Ne.symm hr)
  · intro hn
    exact (hn (mem_range.mpr (Nat.mod_lt _ (QuantRowsToJoint39Auxiliary.support_level hY H b hd).1))).elim

theorem residue_cost_bound {P : LocalPredicate} {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) :
    residueCost P Y H b ≤ ((QuantRowsToJoint39Auxiliary.level Y H b : ℕ) : ℝ)^2 := by
  let D := QuantRowsToJoint39Auxiliary.level Y H b
  let S := support (rank (Y := Y) H b)
  have hsub : S ⊆ Icc 1 D := fun d hd => mem_Icc.mpr (QuantRowsToJoint39Auxiliary.support_level hY H b hd)
  have hcard : S.card ≤ D := by simpa [Nat.card_Icc] using card_le_card hsub
  calc
    _ ≤ ∑ d ∈ S, (d : ℝ) := by
      apply sum_le_sum
      intro d _
      calc
        _ ≤ ∑ _r ∈ range d, (1 : ℝ) := by
          apply sum_le_sum
          intro r _
          unfold coefficient
          split_ifs
          · exact coeff_bound _ _
          · norm_num
        _ = _ := by simp
    _ ≤ ∑ _d ∈ S, (D : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact_mod_cast (QuantRowsToJoint39Auxiliary.support_level hY H b hd).2
    _ = (S.card : ℝ)*D := by simp
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)

theorem fourier_upper {P : LocalPredicate} {Y : ℕ} (hY : 2 ≤ Y) (H b : ℕ) {S : Finset ℕ}
    {u : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hu : FourierBound S u M) :
    FourierBound S (fun n => u n*upper P Y H b n) (((QuantRowsToJoint39Auxiliary.level Y H b : ℕ) : ℝ)^2*M) := by
  let K := support (rank (Y := Y) H b)
  let c := coefficient P Y H b
  have hsum : FourierBound S (fun n => ∑ d ∈ K, ∑ r ∈ range d,
      c d r*ChenPrescribedProgressions.mask d r u n) (∑ d ∈ K, ∑ r ∈ range d, |c d r| * M) := by
    apply FourierBound.sum
    intro d hd
    apply FourierBound.sum
    intro r hr
    exact (ChenPrescribedProgressions.fourier_mask
      (QuantRowsToJoint39Auxiliary.support_level hY H b hd).1 (mem_range.mp hr) hu).smul (c d r)
  simp_rw [← sum_mul] at hsum
  have h := hsum.congr (g := fun n => u n*upper P Y H b n) (by
    intro n _
    rw [expansion hY,mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    change c d r*(if n%d = r then u n else 0) = u n*(if n%d = r then c d r else 0)
    split_ifs <;> ring)
  exact h.mono (mul_le_mul_of_nonneg_right (residue_cost_bound hY H b) hM)

theorem fourier_upper_power {γ κ : ℝ} (hγ : 0 ≤ γ) (H b : ℕ)
    (hslack : γ*((16*(H+b) : ℕ) : ℝ) < κ/2) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : LocalPredicate) (Y : ℕ),
      2 ≤ Y → (Y : ℝ) ≤ ((3*N : ℕ) : ℝ)^γ →
      ∀ (S : Finset ℕ) (u : ℕ → ℝ), FourierBound S u ((N : ℝ)^(1-κ)) →
      FourierBound S (fun n => u n*upper P Y H b n) ((N : ℝ)^(1-κ/2)) := by
  let a := γ*((16*(H+b) : ℕ) : ℝ)
  have ha : 0 ≤ a := mul_nonneg hγ (Nat.cast_nonneg _)
  filter_upwards [ChenSquareSample.ChenMinor.scaled_power_slack ha hslack 1 (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with N hN hN₁ P Y hY hcut S u hu
  have hCost : ((QuantRowsToJoint39Auxiliary.level Y H b : ℕ) : ℝ)^2 ≤ (N : ℝ)^(κ/2) := by
    calc
      _ = (Y : ℝ)^(16*(H+b) : ℕ) := by
        simp only [QuantRowsToJoint39Auxiliary.level,Nat.cast_pow,← pow_mul]
        congr 1
        omega
      _ ≤ ((3*N : ℕ) : ℝ)^a := by
        rw [show a = γ*((16*(H+b) : ℕ) : ℝ) from rfl,
          Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcut _
      _ ≤ _ := by simpa only [one_mul] using hN (3*N) (by omega)
  have hM : 0 ≤ (N : ℝ)^(1-κ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (fourier_upper (P := P) hY H b hM hu).mono
  apply (mul_le_mul_of_nonneg_right hCost hM).trans_eq
  rw [← Real.rpow_add (Nat.cast_pos.mpr (by omega : 0 < N))]
  congr 1
  ring

/-- If the upper mask differs from the exact mask, the last occupied block
gives an actual clean cutoff and pays its own rank out of the divisor count. -/
theorem bottom_rank_payment {P : LocalPredicate} {Y : ℕ} (hY : 2 ≤ Y) (H b n : ℕ)
    (hgap : 0 < upper P Y H b n-selector P Y n) :
    ∃ j : Index Y, Clean (bottom j) (argument P Y n) ∧
      rank H b j < (hits (block Y j) (argument P Y n)).card ∧
      upper P Y H b n-selector P Y n ≤ ((argument P Y n).divisors.card : ℝ)^2/(2 : ℝ)^rank H b j := by
  let a := argument P Y n
  have hNonclean : ¬ Clean Y a := by
    intro h
    have hU : upper P Y H b n = 1 := weight_clean hY h _
    rw [hU,selector,ite_eq_left h,sub_self] at hgap
    exact lt_irrefl 0 hgap
  let occupied := univ.filter (fun j : Index Y => hits (block Y j) a ≠ ∅)
  have hOcc : occupied.Nonempty := by
    by_contra! h
    apply hNonclean
    apply (ChenSquareSample.BrunCut.clean_blocks hY).mpr
    intro j
    have hj : j ∉ occupied := by rw [h]; exact notMem_empty _
    simpa only [occupied,mem_filter,mem_univ,true_and,not_not] using hj
  let j := occupied.max' hOcc
  have hj : hits (block Y j) a ≠ ∅ := (mem_filter.mp (occupied.max'_mem hOcc)).2
  have hclear (i : Index Y) (hi : j < i) : hits (block Y i) a = ∅ := by
    have hn : i ∉ occupied := fun h => hi.not_ge (occupied.le_max' i h)
    simpa only [occupied,mem_filter,mem_univ,true_and,not_not] using hn
  have hRank : rank H b j < (hits (block Y j) a).card := by
    by_contra! h
    have hz : upper P Y H b n = 0 := ChenSquareSample.BrunCut.weight_zero _ j hj h
    linarith only [hgap,hz,(selector_bounds (P := P) hY H b n).1]
  have hsub : hits (block Y j) a ⊆ a.primeFactors := by
    intro p hp
    exact (ChenSquareSample.BrunCut.block_prime j (mem_filter.mp hp).1).mem_primeFactors
      (mem_filter.mp hp).2 (argument_pos P Y n).ne'
  have hcount : 2^rank H b j ≤ a.divisors.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hRank.le.trans (card_le_card hsub))).trans
      (ChenSquareSample.WindowModel.distinct_divisors (argument_pos P Y n))
  have hCount : (2 : ℝ)^rank H b j ≤ (a.divisors.card : ℝ) := by exact_mod_cast hcount
  have hG : upper P Y H b n-selector P Y n ≤ (a.divisors.card : ℝ) :=
    (sub_le_self _ (selector_bounds (P := P) hY H b n).1).trans
      ((le_abs_self _).trans (weight_cap hY _ (argument_pos P Y n)))
  refine ⟨j,ChenSquareSample.BrunCut.clean_below hY j hclear,hRank,
    (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr ?_⟩
  rw [pow_two]
  exact mul_le_mul hG hCount (by positivity) (by positivity)

#print axioms clean_iff
#print axioms expansion
#print axioms fourier_upper
#print axioms fourier_upper_power
#print axioms bottom_rank_payment

end Chen39PeriodicBrunMask
