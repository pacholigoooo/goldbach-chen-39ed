import Chen39HardPairGeometry
import Chen39HardUnion
import Chen39CofactorParity

/-! A signed right weight on the physical A/B union. Each optional right
test keeps its own left Chen endpoint and its own unforced companion. -/

namespace Chen39SharedCoreSign

open Finset ArithmeticFunction Chen39HardPairGeometry
open Chen39CofactorParity (paritySign)
open Chen39HardUnion (select prime_cofactor_of_two_factors)
open scoped Classical
noncomputable section

open private sign_of_factor_count from Chen39CofactorParity

def core (u : ℕ) : Prop := u.Prime ∧ (nearRight u).Prime

def inRightWindow (X q : ℕ) : Prop := q ∈ Ioc (5 * X / 6) (7 * X / 8)

def armA (X n u : ℕ) : Prop :=
  inRightWindow X (farRight u) ∧ farRight u ≤ n ∧ Chen (n - farRight u) ∧ P2 (5 * u - 6)

def armB (X n u : ℕ) : Prop :=
  inRightWindow X (nearRight u) ∧ nearRight u ≤ n ∧ Chen (n - nearRight u) ∧ P2 (5 * u + 6)

def physicalUnion (X n u : ℕ) : Prop :=
  u.Prime ∧ ((inRightWindow X (farRight u) ∧ Witness n (farRight u)) ∨
    (inRightWindow X (nearRight u) ∧ Witness n (nearRight u)))

theorem physical_union_iff {X n u : ℕ} (hu : 5 ≤ u) :
    physicalUnion X n u ↔
      core u ∧ ((armA X n u ∧ (farRight u).Prime) ∨ (armB X n u ∧ (5 * u + 4).Prime)) := by
  unfold physicalUnion core armA armB
  rw [far_right_witness_iff hu,near_right_witness_iff hu]
  tauto

/-- The two reflected left endpoints on the hard target, including the
second exact affine prime pair on branch B. -/
theorem reflected_masks {X n u : ℕ} (h5 : n % 5 = 1) (hu : 5 ≤ u)
    (hp : 5 < n - nearRight u) :
    let v := (n + 4) / 5 - u
    (armA X n u ↔ inRightWindow X (farRight u) ∧ Chen (5 * v + 4) ∧ P2 (5 * u - 6)) ∧
    (armB X n u ↔ inRightWindow X (nearRight u) ∧ core v ∧ P2 (5 * u + 6)) := by
  let v := (n + 4) / 5 - u
  have ha : farRight u ≤ n := by unfold farRight nearRight at *; omega
  have hb : nearRight u ≤ n := by omega
  have hpA : n - farRight u = 5 * v + 4 := by
    dsimp only [v]
    unfold nearRight farRight at *
    omega
  have hv : 1 < v := by dsimp only [v]; unfold nearRight at *; omega
  have hpB : n - nearRight u = nearRight v := by
    dsimp only [v]
    unfold nearRight at *
    omega
  have hp₂ : nearRight v + 2 = 5 * v := by unfold nearRight; omega
  have hB : Chen (nearRight v) ↔ core v := by
    change (nearRight v).Prime ∧ P2 (nearRight v + 2) ↔ v.Prime ∧ (nearRight v).Prime
    rw [hp₂]
    constructor
    · exact fun h => ⟨prime_cofactor_of_two_factors (by decide) hv h.2,h.1⟩
    · exact fun h => ⟨h.2,((show Nat.Prime 5 by decide).mul_isAlmostPrime_two h.1).2.le⟩
  simp only [armA,armB,ha,hb,hpA,hpB,hB,true_and,v]

def oddDebit (m : ℕ) : ℝ :=
  select (2 < m.primeFactorsList.length ∧ Odd m.primeFactorsList.length)

def primeBySign (m : ℕ) : ℝ := (1 - paritySign m) / 2 - oddDebit m

/-- The odd composite term is necessary if the outer form is not known to
be P₂. This test includes all squareful admissible inputs. -/
theorem prime_by_sign_eq {m : ℕ} (hm : 1 < m) : primeBySign m = select m.Prime := by
  have hSign := sign_of_factor_count (zero_lt_one.trans hm)
    (rfl : m.primeFactorsList.length = m.primeFactorsList.length)
  by_cases hP : m.Prime
  · have hOne : m.primeFactorsList.length = 1 := cardFactors_eq_one_iff_prime.mpr hP
    norm_num [primeBySign,oddDebit,select,hP,hSign,hOne]
  · have hLength : 2 ≤ m.primeFactorsList.length := by
      have hNe : m.primeFactorsList.length ≠ 1 := fun h => hP (cardFactors_eq_one_iff_prime.mp h)
      have hPos : 0 < m.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hm
      omega
    rcases Nat.even_or_odd m.primeFactorsList.length with hEven | hOdd
    · have hNot : ¬ Odd m.primeFactorsList.length := Nat.not_odd_iff_even.mpr hEven
      norm_num [primeBySign,oddDebit,select,hP,hSign,hEven.neg_one_pow,hNot]
    · have hLarge : 2 < m.primeFactorsList.length := by
        rcases hOdd with ⟨k,hk⟩
        omega
      norm_num [primeBySign,oddDebit,select,hP,hSign,hOdd.neg_one_pow,hOdd,hLarge]

private theorem odd_debit_zero {m : ℕ} (hm : P2 m) : oddDebit m = 0 := by
  simp [oddDebit,select,not_lt_of_ge hm]

private theorem select_and (P Q : Prop) : select (P ∧ Q) = select P * select Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [select,hp,hq]

private theorem select_or (P Q : Prop) :
    select (P ∨ Q) = select P + select Q - select P * select Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [select,hp,hq]

private theorem select_half_le (P Q : Prop) :
    (select P + select Q) / 2 ≤ select (P ∨ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> norm_num [select,hp,hq]

def scoreA (X n u : ℕ) : ℝ := select (armA X n u) * primeBySign (farRight u)
def scoreB (X n u : ℕ) : ℝ := select (armB X n u) * primeBySign (5 * u + 4)

theorem union_eq_corrected_sign {X n u : ℕ} (hu : 5 ≤ u) :
    select (physicalUnion X n u) =
      select (core u) * (scoreA X n u + scoreB X n u - scoreA X n u * scoreB X n u) := by
  have hA : 1 < farRight u := by unfold farRight; omega
  have hB : 1 < 5 * u + 4 := by omega
  rw [physical_union_iff hu,select_and,select_or]
  simp only [scoreA,scoreB,prime_by_sign_eq hA,prime_by_sign_eq hB,select_and]

def signedLower (X n u : ℕ) : ℝ := select (core u) * (scoreA X n u + scoreB X n u) / 2

/-- A lower weight with no mixed A/B parity term. It keeps both exact left
masks and only discounts by the possible overlap of successes. -/
theorem signed_lower_le {X n u : ℕ} (hu : 5 ≤ u) :
    signedLower X n u ≤ select (physicalUnion X n u) := by
  have hA : 1 < farRight u := by unfold farRight; omega
  have hB : 1 < 5 * u + 4 := by omega
  simp only [signedLower,scoreA,scoreB,prime_by_sign_eq hA,prime_by_sign_eq hB,
    physical_union_iff hu,select_and]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by by_cases h : core u <;> simp [select,h])
  simpa only [select_and] using
    select_half_le (armA X n u ∧ (farRight u).Prime) (armB X n u ∧ (5 * u + 4).Prime)

/-- Exact decomposition of the signed lower into branch mass, one-form
signs on the actual same-u core, and the two odd composite debits. -/
theorem weighted_signed_lower {X n : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (hU : ∀ u ∈ S, 5 ≤ u) (hw : ∀ u ∈ S, 0 ≤ w u) :
    let a := fun u : ℕ => select (armA X n u)
    let b := fun u : ℕ => select (armB X n u)
    let c := fun u : ℕ => w u * select (core u)
    let M := ∑ u ∈ S, c u * (a u + b u)
    let T := ∑ u ∈ S, c u * (a u * paritySign (farRight u) + b u * paritySign (5 * u + 4))
    let E := ∑ u ∈ S, c u * (a u * oddDebit (farRight u) + b u * oddDebit (5 * u + 4))
    (M - T - 2 * E) / 4 ≤ ∑ u ∈ S, w u * select (physicalUnion X n u) := by
  intro a b c M T E
  calc
    (M - T - 2 * E) / 4 = ∑ u ∈ S, w u * signedLower X n u := by
      dsimp only [M,T,E]
      rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib, sum_div]
      apply sum_congr rfl
      intro u _
      dsimp only [c,a,b,signedLower,scoreA,scoreB,primeBySign]
      ring
    _ ≤ _ := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (signed_lower_le (hU u hu)) (hw u hu)

/-- Starting with only the middle affine form prime requires the mixed
cofactor/outer-form parity. Under the three P₂ bounds the debits vanish. -/
theorem signed_lower_from_single_prime {X n u : ℕ} (hu : 5 ≤ u)
    (hu₂ : P2 u) (hA₂ : P2 (farRight u)) (hB₂ : P2 (5 * u + 4)) :
    select ((nearRight u).Prime) * (1 - paritySign u) *
      (select (armA X n u) * (1 - paritySign (farRight u)) +
        select (armB X n u) * (1 - paritySign (5 * u + 4))) / 8 ≤
          select (physicalUnion X n u) := by
  have hU : select u.Prime = (1 - paritySign u) / 2 := by
    rw [← prime_by_sign_eq (by omega : 1 < u),primeBySign,odd_debit_zero hu₂,sub_zero]
  calc _ = signedLower X n u := by
        simp only [signedLower,core,select_and,hU,scoreA,scoreB,primeBySign,
          odd_debit_zero hA₂,odd_debit_zero hB₂,sub_zero]
        ring
    _ ≤ _ := signed_lower_le hu

theorem physical_core_window {X n u : ℕ} (hX : 64 ≤ X) (h : physicalUnion X n u) :
    core u ∧ 5 < u ∧ u ∈ Ioc ((5 * X / 6 + 2) / 5) ((7 * X / 8 + 8) / 5) := by
  have hRange : 5 < u ∧ u ∈ Ioc ((5 * X / 6 + 2) / 5) ((7 * X / 8 + 8) / 5) := by
    rcases h.2 with ⟨hJ,_⟩ | ⟨hJ,_⟩
    · obtain ⟨hL,hU⟩ := mem_Ioc.mp hJ
      unfold farRight at hL hU
      rw [mem_Ioc]
      omega
    · obtain ⟨hL,hU⟩ := mem_Ioc.mp hJ
      unfold nearRight at hL hU
      rw [mem_Ioc]
      omega
  exact ⟨((physical_union_iff (by omega : 5 ≤ u)).mp h).1,hRange⟩

/-- A positive physical A/B union at arbitrarily large scales already
implies infinitude of the fixed affine prime pair. -/
theorem infinite_core_of_unbounded_union
    (h : ∀ N : ℕ, ∃ X ≥ N, ∃ n u, physicalUnion X n u) :
    {u : ℕ | core u}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨X,hX,n,u,hU⟩ := h (6 * (M + 1) + 120)
  obtain ⟨hC,_,hW⟩ := physical_core_window (by omega : 64 ≤ X) hU
  exact ⟨u,hC,by have := (mem_Ioc.mp hW).1; omega⟩

theorem exists_of_positive_weight {X n : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (h : 0 < ∑ u ∈ S, w u * select (physicalUnion X n u)) :
    ∃ u ∈ S, physicalUnion X n u := by
  by_contra! hNone
  have hZero : (∑ u ∈ S, w u * select (physicalUnion X n u)) = 0 := by
    exact sum_eq_zero fun u hu => by simp [select,hNone u hu]
  exact (ne_of_gt h) hZero

/-- The ordinary shifted Mangoldt weight of the unstripped companion is
zero on the actual two-prime core, except at the legal square 25. -/
theorem unstripped_vonMangoldt_zero {u : ℕ} (hu : u.Prime) (hFive : u ≠ 5) :
    vonMangoldt (5 * u) = 0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  intro h
  obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff _).mp h
  have h₅ : Nat.Prime 5 := by decide
  have hp₅ := (Nat.prime_dvd_prime_iff_eq h₅ hp).mp
    (h₅.dvd_of_dvd_pow (he.symm ▸ dvd_mul_right 5 u))
  have hpu := (Nat.prime_dvd_prime_iff_eq hu hp).mp
    (hu.dvd_of_dvd_pow (he.symm ▸ dvd_mul_left u 5))
  exact hFive (hpu.trans hp₅.symm)

theorem unstripped_liouville_one {u : ℕ} (hu : u.Prime) : paritySign (5 * u) = 1 := by
  have h5 : Nat.Prime 5 := by decide
  rw [sign_of_factor_count (Nat.mul_pos h5.pos hu.pos) (h5.mul_isAlmostPrime_two hu).2]
  norm_num

theorem unstripped_moebius_one {u : ℕ} (hu : u.Prime) (hFive : u ≠ 5) :
    moebius (5 * u) = 1 := by
  have h5 : Nat.Prime 5 := by decide
  have hC : (5 : ℕ).Coprime u := (Nat.coprime_primes h5 hu).mpr hFive.symm
  rw [isMultiplicative_moebius.map_mul_of_coprime hC]
  norm_num [moebius_apply_prime h5,moebius_apply_prime hu]

theorem unstripped_shifts_on_physical_union {X n u : ℕ} (hX : 64 ≤ X) (h : physicalUnion X n u) :
    vonMangoldt (farRight u + 8) = 0 ∧ vonMangoldt (nearRight u + 2) = 0 ∧
      paritySign (farRight u + 8) = 1 ∧ paritySign (nearRight u + 2) = 1 := by
  have hU := (physical_core_window hX h).2.1
  have hA : farRight u + 8 = 5 * u := by unfold farRight; omega
  have hB : nearRight u + 2 = 5 * u := by unfold nearRight; omega
  rw [hA,hB]
  exact ⟨unstripped_vonMangoldt_zero h.1 hU.ne',unstripped_vonMangoldt_zero h.1 hU.ne',
    unstripped_liouville_one h.1,unstripped_liouville_one h.1⟩

def shortMangoldt (D u : ℕ) : ℝ :=
  -∑ d ∈ u.divisors, if d ≤ D then (moebius d : ℝ) * Real.log (d : ℝ) else 0

private theorem short_zero_on_prime {D u : ℕ} (hu : u.Prime) (hD : D < u) :
    shortMangoldt D u = 0 := by
  rw [shortMangoldt,neg_eq_zero]
  apply sum_eq_zero
  intro d hd
  rcases hu.eq_one_or_self_of_dvd d (Nat.dvd_of_mem_divisors hd) with h | h
  · simp [h]
  · simp [h,not_le_of_gt hD]

/-- At every true cofactor in the physical window, the short Möbius-log
truncation misses the entire prime mass. -/
theorem core_log_remainder {X n u D : ℕ} (hX : 64 ≤ X) (h : physicalUnion X n u)
    (hD : D ≤ (5 * X / 6 + 2) / 5) :
    shortMangoldt D u = 0 ∧ vonMangoldt u - shortMangoldt D u = Real.log (u : ℝ) := by
  have hu := hD.trans_lt (mem_Ioc.mp (physical_core_window hX h).2.2).1
  have hZero := short_zero_on_prime h.1 hu
  exact ⟨hZero,by rw [hZero,sub_zero,vonMangoldt_apply_prime h.1]⟩

#print axioms physical_union_iff
#print axioms reflected_masks
#print axioms prime_by_sign_eq
#print axioms union_eq_corrected_sign
#print axioms weighted_signed_lower
#print axioms signed_lower_from_single_prime
#print axioms infinite_core_of_unbounded_union
#print axioms exists_of_positive_weight
#print axioms unstripped_vonMangoldt_zero
#print axioms unstripped_moebius_one
#print axioms unstripped_shifts_on_physical_union
#print axioms core_log_remainder

end
end Chen39SharedCoreSign
