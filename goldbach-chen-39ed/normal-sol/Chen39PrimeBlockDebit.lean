import Mathlib

/-! The sharp signed lower bound of a centered block of prime moduli. -/

namespace Chen39PrimeBlockDebit

open Finset Filter
open scoped Classical Topology

def hit (a d b : ℕ) : Prop := a * b ≡ 2 [MOD d]

noncomputable def residueError (a d b : ℕ) : ℝ :=
  (if hit a d b then 1 else 0) -
    (if b.Coprime d then (d.totient : ℝ)⁻¹ else 0)

noncomputable def primeBlock (a : ℕ) (T : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ d ∈ T, Real.log d * residueError a d b

noncomputable def centerMass (T : Finset ℕ) : ℝ :=
  ∑ d ∈ T, Real.log d / (d.totient : ℝ)

def avoidsBlock (a : ℕ) (T : Finset ℕ) (b : ℕ) : Prop :=
  ∀ d ∈ T, b.Coprime d ∧ ¬hit a d b

noncomputable def avoidanceSet (a A B : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Ico A (A + B)).filter (avoidsBlock a T)

theorem neg_centerMass_le (a : ℕ) (T : Finset ℕ) (b : ℕ) :
    -centerMass T ≤ primeBlock a T b := by
  rw [centerMass, primeBlock, ← sum_neg_distrib]
  apply sum_le_sum
  intro d _
  have hC : 0 ≤ ((d.totient : ℝ)⁻¹) := by positivity
  rw [div_eq_mul_inv, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg d)
  unfold residueError
  split_ifs <;> linarith

theorem primeBlock_eq_neg_center_of_avoids {a b : ℕ} {T : Finset ℕ}
    (h : avoidsBlock a T b) : primeBlock a T b = -centerMass T := by
  rw [primeBlock, centerMass, ← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  simp [residueError, (h d hd).1, (h d hd).2, div_eq_mul_inv]

/-- The pointwise least value gives an exact one-sided bound for every
nonnegative mask, independently of the correlations between moduli. -/
theorem weighted_primeBlock_lower (a : ℕ) (I T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ b ∈ I, 0 ≤ w b) :
    -(centerMass T * ∑ b ∈ I, w b) ≤ ∑ b ∈ I, w b * primeBlock a T b := by
  rw [← neg_mul, mul_sum]
  apply sum_le_sum
  intro b hb
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (neg_centerMass_le a T b) (hw b hb)

theorem weighted_primeBlock_eq_neg_center_of_support (a : ℕ) (I T : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ b ∈ I, w b ≠ 0 → avoidsBlock a T b) :
    (∑ b ∈ I, w b * primeBlock a T b) = -(centerMass T * ∑ b ∈ I, w b) := by
  rw [← neg_mul, mul_sum]
  apply sum_congr rfl
  intro b hb
  by_cases h : w b = 0
  · simp [h]
  · rw [primeBlock_eq_neg_center_of_avoids (hw b hb h), mul_comm]

/-- Below both primes, the actual prime-and-cofactor pairs attain the same
least value. The factor relation is the one arising from q+8=ab. -/
theorem primeBlock_eq_neg_center_on_prime_pair {a b r : ℕ} {T : Finset ℕ}
    (hb : b.Prime) (hr : r.Prime) (h : a * b = r + 2)
    (hT : ∀ d ∈ T, 1 < d ∧ d < b ∧ d < r) :
    primeBlock a T b = -centerMass T := by
  apply primeBlock_eq_neg_center_of_avoids
  intro d hd
  obtain ⟨hd1, hdb, hdr⟩ := hT d hd
  refine ⟨hb.coprime_iff_not_dvd.mpr (fun hx => (not_le_of_gt hdb)
    (Nat.le_of_dvd (by omega : 0 < d) hx)), ?_⟩
  intro hHit
  change a * b ≡ 2 [MOD d] at hHit
  have hR : r ≡ 0 [MOD d] := by
    rw [h, show 2 = 0 + 2 by rfl] at hHit
    exact Nat.ModEq.add_right_cancel' 2 hHit
  rcases (Nat.dvd_prime hr).mp (Nat.modEq_zero_iff_dvd.mp hR) with hOne | hEq <;> omega

private theorem class_card_le {S : Finset ℕ} {A B d : ℕ} (hI : S ⊆ Ico A (A + B))
    (hR : ∀ b ∈ S, ∀ c ∈ S, b ≡ c [MOD d]) : S.card ≤ B / d + 1 := by
  have hinj : Set.InjOn (fun b : ℕ => (b - A) / d) S := by
    intro b hb c hc heq
    have hbI := (mem_Ico.mp (hI hb)).1
    have hcI := (mem_Ico.mp (hI hc)).1
    have hmod : b - A ≡ c - A [MOD d] := by
      apply Nat.ModEq.add_right_cancel' A
      simpa only [Nat.sub_add_cancel hbI, Nat.sub_add_cancel hcI] using hR b hb c hc
    have hSub : b - A = c - A := by
      calc
        _ = d * ((b - A) / d) + (b - A) % d := (Nat.div_add_mod _ _).symm
        _ = d * ((c - A) / d) + (c - A) % d := by
          rw [show (b - A) / d = (c - A) / d from heq, show (b - A) % d = (c - A) % d from hmod]
        _ = _ := Nat.div_add_mod _ _
    omega
  simpa using (card_le_card_of_injOn (s := S) (t := range (B / d + 1))
    (fun b => (b - A) / d) (fun b hb => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by have := (mem_Ico.mp (hI hb)).2; omega)))) hinj)

private theorem bad_card_le {a A B d : ℕ} (hd : d.Prime) (ha : a.Coprime d) :
    ((Ico A (A + B)).filter fun b => ¬b.Coprime d ∨ hit a d b).card ≤ 2 * (B / d + 1) := by
  let I := Ico A (A + B)
  let Z := I.filter fun b => ¬b.Coprime d
  let H := I.filter (hit a d)
  have hZ : Z.card ≤ B / d + 1 := by
    apply class_card_le (filter_subset _ _)
    intro b hb c hc
    have hdvd (v : ℕ) (hv : v ∈ Z) : d ∣ v := by
      by_contra hvd
      exact (mem_filter.mp hv).2 (hd.coprime_iff_not_dvd.mpr hvd).symm
    exact (Nat.modEq_zero_iff_dvd.mpr (hdvd b hb)).trans (Nat.modEq_zero_iff_dvd.mpr (hdvd c hc)).symm
  have hH : H.card ≤ B / d + 1 := by
    apply class_card_le (filter_subset _ _)
    intro b hb c hc
    have hbH : a * b ≡ 2 [MOD d] := (mem_filter.mp hb).2
    have hcH : a * c ≡ 2 [MOD d] := (mem_filter.mp hc).2
    exact Nat.ModEq.cancel_left_of_coprime ha.symm (hbH.trans hcH.symm)
  have hUnion : (I.filter fun b => ¬b.Coprime d ∨ hit a d b) = Z ∪ H := by
    ext b
    simp only [mem_filter, mem_union, Z, H]
    tauto
  rw [hUnion]
  calc
    _ ≤ Z.card + H.card := card_union_le _ _
    _ ≤ _ := by omega

/-- A finite interval version of the sharpness statement, without needing
anything about the distribution of primes in progressions. -/
theorem avoidanceSet_card_add_least {a A B : ℕ} {T : Finset ℕ}
    (hT : ∀ d ∈ T, d.Prime ∧ a.Coprime d) :
    B ≤ (avoidanceSet a A B T).card + ∑ d ∈ T, 2 * (B / d + 1) := by
  let I := Ico A (A + B)
  let S := avoidanceSet a A B T
  let bad := fun d => I.filter (fun b => ¬b.Coprime d ∨ hit a d b)
  have hCover : I ⊆ S ∪ T.biUnion bad := by
    intro b hb
    by_cases h : avoidsBlock a T b
    · exact mem_union_left _ (mem_filter.mpr ⟨hb, h⟩)
    · obtain ⟨d, hd, hd'⟩ : ∃ d ∈ T, ¬b.Coprime d ∨ hit a d b := by
        by_contra hAll
        apply h
        intro d hd
        exact ⟨Classical.byContradiction (fun hn => hAll ⟨d, hd, Or.inl hn⟩),
          fun hh => hAll ⟨d, hd, Or.inr hh⟩⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hb, hd'⟩⟩)
  have hSize : I.card = B := by simp [I]
  calc
    B = I.card := hSize.symm
    _ ≤ (S ∪ T.biUnion bad).card := card_le_card hCover
    _ ≤ S.card + (T.biUnion bad).card := card_union_le _ _
    _ ≤ S.card + ∑ d ∈ T, (bad d).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum (fun d hd => bad_card_le (hT d hd).1 (hT d hd).2)) _

def dyadicPrimes (R : ℕ) : Finset ℕ := (Ioc R (2 * R)).filter Nat.Prime

theorem theta_difference_div_le_centerMass (R : ℕ) :
    (Chebyshev.theta ((2 * R : ℕ) : ℝ) - Chebyshev.theta (R : ℝ)) / (2 * (R : ℝ)) ≤
      centerMass (dyadicPrimes R) := by
  let A := (Ioc 0 R).filter Nat.Prime
  let T := dyadicPrimes R
  have hUnion : A ∪ T = (Ioc 0 (2 * R)).filter Nat.Prime := by
    ext p
    simp only [A, T, dyadicPrimes, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro (⟨⟨hp, hpR⟩, hP⟩ | ⟨⟨hp, hpR⟩, hP⟩) <;> exact ⟨⟨by omega, by omega⟩, hP⟩
    · rintro ⟨⟨hp, hpR⟩, hP⟩
      by_cases h : p ≤ R
      · exact Or.inl ⟨⟨hp, h⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, hpR⟩, hP⟩
  have hDisjoint : Disjoint A T := by
    rw [disjoint_left]
    intro p hp hq
    have hA := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hT := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have hSum : Chebyshev.theta ((2 * R : ℕ) : ℝ) - Chebyshev.theta (R : ℝ) =
      ∑ p ∈ T, Real.log (p : ℝ) := by
    simp only [Chebyshev.theta, Nat.floor_natCast]
    rw [← hUnion, sum_union hDisjoint]
    change (∑ p ∈ A, Real.log (p : ℝ)) + (∑ p ∈ T, Real.log (p : ℝ)) -
      (∑ p ∈ A, Real.log (p : ℝ)) = _
    abel
  rw [hSum, sum_div, centerMass]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
  have hφ : (0 : ℝ) < p.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hpP.pos)
  have hD : (p.totient : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast (Nat.totient_le p).trans (mem_Ioc.mp hpI).2
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hφ hD

theorem eventually_centerMass_ge_third :
    ∀ᶠ R : ℕ in atTop, (1 / 3 : ℝ) ≤ centerMass (dyadicPrimes R) := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hTwice : Tendsto (fun R : ℕ => 2 * (R : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hCast
  filter_upwards [(ht.comp hCast).eventually_lt_const (by norm_num : (1 : ℝ) < 17 / 16),
    (ht.comp hTwice).eventually_const_lt (by norm_num : (15 / 16 : ℝ) < 1),
    eventually_ge_atTop (1 : ℕ)] with R hSmall hBig hR
  have hPos : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hA := (div_lt_iff₀ hPos).mp hSmall
  have hB := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R : ℝ))).mp hBig
  apply le_trans _ (theta_difference_div_le_centerMass R)
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  linarith

#print axioms weighted_primeBlock_lower
#print axioms primeBlock_eq_neg_center_on_prime_pair
#print axioms avoidanceSet_card_add_least
#print axioms eventually_centerMass_ge_third

end Chen39PrimeBlockDebit
