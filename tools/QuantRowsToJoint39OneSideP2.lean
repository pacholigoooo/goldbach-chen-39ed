import QuantRowsToJoint39Squarefree
import ChenBalancedSemiprimeDebit

/-!
# One extra P₂ on the same Chen witnesses

The cube-root decomposition is pointwise on the two squarefree raw shifts.
It isolates a double divisor count and two switched triple counts.
The finite statement uses the existing fixed-power Chen witnesses directly.
-/

namespace QuantRowsToJoint39OneSideP2

open Finset
open ChenAllResidueRows ChenNearRightProductSquarefree
open QuantRowsToJoint39Assembly QuantRowsToJoint39Squarefree
open scoped Classical BigOperators

/-- Prime factors of the value up to the common cube-root line. -/
def cubeMarks (B m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun r => r ^ 3 ≤ B)

/-- The surviving three-factor case with one prime below the cube-root line. -/
def SwitchedTriple (B m : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ^ 3 ≤ B ∧
    B < b ^ 3 ∧ B < c ^ 3 ∧ b ≠ c ∧ m = a * b * c

private theorem high_card_le_two {B m : ℕ} (hB : 0 < B) (hm : m ≤ B)
    (hPos : 0 < m) : (m.primeFactors.filter (fun r => B < r ^ 3)).card ≤ 2 := by
  let H := m.primeFactors.filter (fun r => B < r ^ 3)
  by_contra! hH
  have hH' : 3 ≤ H.card := hH
  have hDvd : (∏ r ∈ H, r) ∣ m :=
    (prod_dvd_prod_of_subset H m.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd m)
  have hProd : (∏ r ∈ H, r) ≤ B := (Nat.le_of_dvd hPos hDvd).trans hm
  have hStrict : B ^ H.card < ∏ r ∈ H, r ^ 3 := by
    rw [← prod_const]
    apply prod_lt_prod_of_nonempty₀ (fun _ _ => hB)
      (fun r hr => (mem_filter.mp hr).2)
    exact card_pos.mp (show 0 < H.card by omega)
  have hLeft : B ^ 3 ≤ B ^ H.card := Nat.pow_le_pow_right hB hH'
  have hRight : (∏ r ∈ H, r ^ 3) ≤ B ^ 3 := by
    rw [prod_pow]
    exact Nat.pow_le_pow_left hProd _
  exact (not_lt_of_ge hRight) (hLeft.trans_lt hStrict)

/-- A squarefree value with at least three factors has two cube-root marks
unless it is exactly one switched triple. No sixth-root precondition is
needed for this pointwise alternative. -/
theorem switch_or_two_marks {B m : ℕ} (hm : m ≤ B) (hSF : Squarefree m)
    (hBad : 2 < m.primeFactorsList.length) :
    SwitchedTriple B m ∨ 2 ≤ (cubeMarks B m).card := by
  let L := cubeMarks B m
  let H := m.primeFactors.filter (fun r => B < r ^ 3)
  by_cases hL : 2 ≤ L.card
  · exact Or.inr hL
  left
  have hPos := Nat.pos_of_ne_zero hSF.ne_zero
  have hH : H.card ≤ 2 := high_card_le_two (hPos.trans_le hm) hm hPos
  have hCards : L.card + H.card = m.primeFactorsList.length := by
    have h := card_filter_add_card_filter_not (s := m.primeFactors) (fun r => r ^ 3 ≤ B)
    have hEq : m.primeFactors.card = m.primeFactorsList.length := by
      rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hSF.nodup_primeFactorsList]
    exact (show L.card + H.card = m.primeFactors.card by
      simpa only [L, cubeMarks, H, not_le] using h).trans hEq
  obtain ⟨a, ha⟩ := card_eq_one.mp (show L.card = 1 by omega)
  obtain ⟨b, c, hbc, hPair⟩ := card_eq_two.mp (show H.card = 2 by omega)
  have haMem : a ∈ L := by simp [ha]
  have hbMem : b ∈ H := by simp [hPair]
  have hcMem : c ∈ H := by simp [hPair]
  have haPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp haMem).1
  have haBound : a ^ 3 ≤ B := (mem_filter.mp haMem).2
  have hbPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp hbMem).1
  have hbBound : B < b ^ 3 := (mem_filter.mp hbMem).2
  have hcPrime := Nat.prime_of_mem_primeFactors (mem_filter.mp hcMem).1
  have hcBound : B < c ^ 3 := (mem_filter.mp hcMem).2
  have hab : a ≠ b := fun h => (not_lt_of_ge (h ▸ haBound)) hbBound
  have hac : a ≠ c := fun h => (not_lt_of_ge (h ▸ haBound)) hcBound
  have hAll : m.primeFactors = insert a {b, c} := by
    have hh : m.primeFactors = L ∪ H := by
      ext r
      by_cases h : r ^ 3 ≤ B
      · simp [L, cubeMarks, H, h]
      · simp [L, cubeMarks, H, h, lt_of_not_ge h]
    rw [hh, ha, hPair]
    ext r
    simp [or_left_comm]
  have hMul : m = a * b * c := by
    rw [← Nat.prod_primeFactors_of_squarefree hSF, hAll,
      prod_insert (by simp [hab, hac]), prod_insert (by simpa using hbc), prod_singleton]
    ring
  exact ⟨a, b, c, haPrime, hbPrime, hcPrime, haBound, hbBound, hcBound, hbc, hMul⟩

/-- In the centered size range, two cube-root marks already certify at
least three prime factors. -/
theorem two_marks_force_three {B m : ℕ} (hSize : B ^ 2 < m ^ 3) (hSF : Squarefree m)
    (hMarks : 2 ≤ (cubeMarks B m).card) :
    2 < m.primeFactorsList.length := by
  by_contra! hΩ
  have hCard : m.primeFactors.card = m.primeFactorsList.length := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hSF.nodup_primeFactorsList]
  have hK : m.primeFactors.card ≤ 2 := hCard.trans_le hΩ
  have hSub : cubeMarks B m ⊆ m.primeFactors := filter_subset ..
  have hEq : cubeMarks B m = m.primeFactors := eq_of_subset_of_card_le hSub (hK.trans hMarks)
  have hTwo : m.primeFactors.card = 2 := le_antisymm hK (hMarks.trans (card_le_card hSub))
  have hAll (p : ℕ) (hp : p ∈ m.primeFactors) : p ^ 3 ≤ B :=
    (mem_filter.mp (show p ∈ cubeMarks B m by rwa [hEq])).2
  have hMajor : m ^ 3 ≤ B ^ 2 := calc
    _ = ∏ p ∈ m.primeFactors, p ^ 3 := by rw [prod_pow, Nat.prod_primeFactors_of_squarefree hSF]
    _ ≤ ∏ _p ∈ m.primeFactors, B := Finset.prod_le_prod hAll
    _ = _ := by rw [prod_const, hTwo]
  exact (not_lt_of_ge hMajor) hSize

/-- On the row with forced factor five, the switched raw octuple shift
is a balanced semiprime of the stripped value. -/
theorem forced_five_switch_iff {B t : ℕ} (hB : 125 ≤ B) (hFive : 5 ∣ t) :
    SwitchedTriple B t ↔ ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ B < b ^ 3 ∧
      B < c ^ 3 ∧ b ≠ c ∧ stripFive t = b * c := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, _, hB₁, hB₂, hbc, hProd⟩
    have h5 : Nat.Prime 5 := by decide
    have hBe : b ≠ 5 := by intro h; subst b; norm_num at hB₁; omega
    have hCe : c ≠ 5 := by intro h; subst c; norm_num at hB₂; omega
    have h5Prod : 5 ∣ a * b * c := hProd ▸ hFive
    have h5ab : 5 ∣ a * b := (h5.dvd_mul.mp h5Prod).resolve_right
      (fun h => hCe ((Nat.prime_dvd_prime_iff_eq h5 hc).mp h).symm)
    have hd : 5 ∣ a := (h5.dvd_mul.mp h5ab).resolve_right
      (fun h => hBe ((Nat.prime_dvd_prime_iff_eq h5 hb).mp h).symm)
    have he : a = 5 := ((Nat.prime_dvd_prime_iff_eq h5 ha).mp hd).symm
    have hEq : stripFive t = b * c := by
      rw [stripFive, ite_eq_left hFive, hProd, he, mul_assoc,
        Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨b, c, hb, hc, hB₁, hB₂, hbc, hEq⟩
  · rintro ⟨b, c, hb, hc, hbB, hcB, hbc, hEq⟩
    have hMul : 5 * stripFive t = t := by
      rw [stripFive, ite_eq_left hFive, Nat.mul_div_cancel' hFive]
    have hProd : t = 5 * b * c := by rw [← hMul, hEq, mul_assoc]
    exact ⟨5, b, c, by decide, hb, hc, by simpa using hB, hbB, hcB, hbc, hProd⟩

/-- The successful outcomes retain the same right index. -/
noncomputable def oneSideP2 (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => (q + 6).primeFactorsList.length ≤ 2 ∨ (q + 8).primeFactorsList.length ≤ 2)

noncomputable def switchedCount (B s : ℕ) (S : Finset ℕ) : ℕ :=
  (S.filter (fun q => SwitchedTriple B (q + s))).card

noncomputable def jointMarkCount (B : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, ((cubeMarks B (q + 6)).card : ℝ) * ((cubeMarks B (q + 8)).card : ℝ)

private theorem switched_has_a_mark {B m : ℕ} (h : SwitchedTriple B m) :
    1 ≤ (cubeMarks B m).card := by
  obtain ⟨a, b, c, ha, hb, hc, hA, _, _, _, hProd⟩ := h
  have hPos : m ≠ 0 := by rw [hProd]; exact mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero
  have hDvd : a ∣ m := by rw [hProd]; exact (dvd_mul_right a b).trans (dvd_mul_right _ _)
  have hMem : a ∈ cubeMarks B m := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha, hDvd, hPos⟩, hA⟩
  exact card_pos.mpr ⟨a, hMem⟩

private theorem bad_indicator_le {B q : ℕ} (hB : q + 8 ≤ B)
    (hSF₆ : Squarefree (q + 6)) (hSF₈ : Squarefree (q + 8)) :
    (if ¬ ((q + 6).primeFactorsList.length ≤ 2 ∨ (q + 8).primeFactorsList.length ≤ 2)
      then (1 : ℝ) else 0) ≤
    ((if SwitchedTriple B (q + 6) then 1 else 0) +
      (if SwitchedTriple B (q + 8) then 1 else 0)) / 2 +
      ((cubeMarks B (q + 6)).card : ℝ) * ((cubeMarks B (q + 8)).card : ℝ) / 4 := by
  have hProd : 0 ≤ ((cubeMarks B (q + 6)).card : ℝ) *
      ((cubeMarks B (q + 8)).card : ℝ) / 4 := by positivity
  by_cases hGood : (q + 6).primeFactorsList.length ≤ 2 ∨ (q + 8).primeFactorsList.length ≤ 2
  · rw [ite_eq_right (not_not.mpr hGood)]
    split_ifs <;> linarith only [hProd]
  have hBad₆ : 2 < (q + 6).primeFactorsList.length := Nat.lt_of_not_ge (fun h => hGood (Or.inl h))
  have hBad₈ : 2 < (q + 8).primeFactorsList.length := Nat.lt_of_not_ge (fun h => hGood (Or.inr h))
  have hAlt₆ := switch_or_two_marks (show q + 6 ≤ B by omega) hSF₆ hBad₆
  have hAlt₈ := switch_or_two_marks hB hSF₈ hBad₈
  have hMarks {a b : ℕ} (ha : a ≤ (cubeMarks B (q + 6)).card)
      (hb : b ≤ (cubeMarks B (q + 8)).card) :
      (a : ℝ) * (b : ℝ) ≤ ((cubeMarks B (q + 6)).card : ℝ) * ((cubeMarks B (q + 8)).card : ℝ) :=
    mul_le_mul (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_cases h₆ : SwitchedTriple B (q + 6) <;> by_cases h₈ : SwitchedTriple B (q + 8)
  · rw [ite_eq_left hGood, ite_eq_left h₆, ite_eq_left h₈]
    linarith only [hProd]
  · rw [ite_eq_left hGood, ite_eq_left h₆, ite_eq_right h₈]
    have h := hMarks (switched_has_a_mark h₆) (hAlt₈.resolve_left h₈)
    norm_num at h
    linarith only [h]
  · rw [ite_eq_left hGood, ite_eq_right h₆, ite_eq_left h₈]
    have h := hMarks (hAlt₆.resolve_left h₆) (switched_has_a_mark h₈)
    norm_num at h
    linarith only [h]
  · rw [ite_eq_left hGood, ite_eq_right h₆, ite_eq_right h₈]
    have h := hMarks (hAlt₆.resolve_left h₆) (hAlt₈.resolve_left h₈)
    norm_num at h
    linarith only [h]

/-- A mixed quantitative criterion. The paired cube-root marks are
charged jointly, with half a unit for each switched triple. -/
theorem one_side_counts_of_switch_and_joint_marks {B : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q + 8 ≤ B ∧ Squarefree (q + 6) ∧ Squarefree (q + 8)) :
    (S.card : ℝ) - ((switchedCount B 6 S : ℝ) + (switchedCount B 8 S : ℝ)) / 2 -
      jointMarkCount B S / 4 ≤ ((oneSideP2 S).card : ℝ) := by
  let P (q : ℕ) := (q + 6).primeFactorsList.length ≤ 2 ∨ (q + 8).primeFactorsList.length ≤ 2
  let F := S.filter (fun q => ¬ P q)
  have hPartition : ((oneSideP2 S).card : ℝ) + (F.card : ℝ) = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) P
  have hSum : (F.card : ℝ) ≤ ((switchedCount B 6 S : ℝ) +
      (switchedCount B 8 S : ℝ)) / 2 + jointMarkCount B S / 4 := calc
    _ = ∑ q ∈ S, (if ¬ P q then (1 : ℝ) else 0) := by
      rw [← sum_filter]; simp [F]
    _ ≤ ∑ q ∈ S, (((if SwitchedTriple B (q + 6) then (1 : ℝ) else 0) +
        (if SwitchedTriple B (q + 8) then 1 else 0)) / 2 +
        ((cubeMarks B (q + 6)).card : ℝ) * ((cubeMarks B (q + 8)).card : ℝ) / 4) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hB, hSix, hEight⟩ := hS q hq
      exact bad_indicator_le hB hSix hEight
    _ = _ := by
      rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp [switchedCount, jointMarkCount]
  linarith only [hPartition, hSum]

theorem fixed_power_one_side_counts {X T : ℕ} {γ : ℝ} (hX : 20 ≤ X) :
    let S := squarefreeFixedPowerRight X T γ
    let B := 2 * X
    (S.card : ℝ) - ((switchedCount B 6 S : ℝ) + (switchedCount B 8 S : ℝ)) / 2 -
      jointMarkCount B S / 4 ≤ ((oneSideP2 S).card : ℝ) := by
  intro S B
  apply one_side_counts_of_switch_and_joint_marks
  intro q hq
  obtain ⟨hLocal, hSF⟩ := mem_filter.mp (show q ∈ squarefreeFixedPowerRight X T γ from hq)
  have hBox : q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) := by
    exact (mem_filter.mp (show q ∈ jointRight _ T _ _ from hLocal)).1
  have hBound : q + 8 ≤ B := by have := (mem_Ioc.mp hBox).2; dsimp only [B]; omega
  have hDiv : (q + 6) * (q + 8) ∣ fullProduct T q :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hBoth := hSF.squarefree_of_dvd hDiv
  exact ⟨hBound, hBoth.squarefree_of_dvd (dvd_mul_right _ _),
    hBoth.squarefree_of_dvd (dvd_mul_left _ _)⟩

#print axioms switch_or_two_marks
#print axioms forced_five_switch_iff
#print axioms one_side_counts_of_switch_and_joint_marks
#print axioms fixed_power_one_side_counts

section TaggedRows

open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor
open QuantRowsToJoint39FourMoment ChenBalancedSemiprimeDebit

/-- For the primes coprime to the fixed multiplier, the c-root of a
switched product is the original divisibility root. -/
theorem switched_root_eq {p a c t : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hEq : t = a * c) :
    (¬ p ∣ t) ↔ (¬ p ∣ c) := by
  rw [hEq, hp.dvd_mul, or_iff_right hpa]

/-- All primes admitted as a cube-root mark at the common size B. -/
def markingPrimes (B : ℕ) : Finset ℕ :=
  B.primesLE.filter (fun r => r ^ 3 ≤ B)

noncomputable def markedRow (S : Finset ℕ) (r s : ℕ) : Finset ℕ :=
  S.filter (fun q => r ∣ q + 6 ∧ s ∣ q + 8)

private theorem cubeMarks_eq_divisibility {B m : ℕ} (hPos : 0 < m) (hm : m ≤ B) :
    cubeMarks B m = (markingPrimes B).filter (fun r => r ∣ m) := by
  ext r
  simp only [cubeMarks, markingPrimes, mem_filter]
  constructor
  · rintro ⟨hr, hCube⟩
    obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hr
    exact ⟨⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hPos hDvd).trans hm, hPrime⟩, hCube⟩, hDvd⟩
  · rintro ⟨⟨hr, hCube⟩, hDvd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hr, hDvd, hPos.ne'⟩, hCube⟩

private theorem cast_filter_card {S : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ q ∈ S, if P q then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- The mixed bill counts exact marked residue rows, with ordered primes
attached to the two different shifts. -/
theorem joint_marks_eq_rows {B : ℕ} {S : Finset ℕ} (hB : ∀ q ∈ S, q + 8 ≤ B) :
    jointMarkCount B S =
      ∑ r ∈ markingPrimes B, ∑ s ∈ markingPrimes B, ((markedRow S r s).card : ℝ) := by
  unfold jointMarkCount
  calc
    _ = ∑ q ∈ S, ∑ r ∈ markingPrimes B, ∑ s ∈ markingPrimes B,
        (if r ∣ q + 6 ∧ s ∣ q + 8 then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro q hq
      have hq8 := hB q hq
      have hq6 : q + 6 ≤ B := by omega
      rw [cubeMarks_eq_divisibility (by omega) hq6, cubeMarks_eq_divisibility (by omega) hq8,
        cast_filter_card, cast_filter_card, sum_mul_sum]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      by_cases hr : r ∣ q + 6 <;> by_cases hs : s ∣ q + 8 <;> simp [hr, hs]
    _ = ∑ r ∈ markingPrimes B, ∑ s ∈ markingPrimes B, ∑ q ∈ S,
        (if r ∣ q + 6 ∧ s ∣ q + 8 then (1 : ℝ) else 0) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      simp only [markedRow, cast_filter_card]

private theorem mem_fixed_mark_base {X T q : ℕ} {γ : ℝ} (hX : 20 ≤ X)
    (hq : q ∈ squarefreeFixedPowerRight X T γ) :
    q ∈ sifted (rightRoots T) (powerFloor X γ) 0 (2 * X) := by
  let N := 3 * X / 5
  let Y := powerFloor X γ
  obtain ⟨hqI, hpI, _, _, hq₀, hq₂, hp₀, hp₂, _, _, hSix, hEight, _⟩ :=
    mem_filter.mp (show q ∈ jointRight N T Y Y from (mem_filter.mp hq).1)
  have hqT : q ≤ T := by have := (mem_Ioc.mp hpI).1; omega
  have hqX : q ≤ 2 * X := by
    have h := (mem_Ioc.mp hqI).2
    dsimp only [N] at h
    omega
  refine (mem_sifted_rightRoots_iff hqT).mpr ⟨hqX, ?_⟩
  intro r hr h7
  have hNotFive : r ≠ 5 := by omega
  have h₈ : ¬ r ∣ q + 8 := fun h =>
    hEight r hr ((prime_dvd_strip_iff (Nat.prime_of_mem_primesLE hr) hNotFive).mpr h)
  exact ⟨hq₀ r hr, hq₂ r hr, hSix r hr, h₈, hp₀ r hr, hp₂ r hr⟩

private theorem punctures_do_not_change_density {T w r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hrw : w < r) (hsw : s = 5 ∨ w < s) :
    puncturedDensity (rightRoots T) w (r * s) = density (rightRoots T) w := by
  unfold puncturedDensity density
  apply prod_subset (filter_subset ..)
  intro p hp hNo
  have hD : p ∣ r * s := by
    by_contra hN
    exact hNo (mem_filter.mpr ⟨hp, hN⟩)
  have hpPrime := Nat.prime_of_mem_primesLE hp
  have hpw := (Nat.mem_primesLE.mp hp).1
  have h5 : p = 5 := by
    rcases hpPrime.dvd_mul.mp hD with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hpPrime hr).mp h
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hpPrime hs).mp h
      rcases hsw with hsw | hsw <;> omega
  subst p
  norm_num [rightRoots, localMass]

/-- For the actual squarefree Chen witnesses the two labels leave the
same six-root Euler factor. A tag at five deletes a root set that is
already empty, and every other tag lies above the genuine cutoff. -/
theorem fixed_marked_row_upper {X T r s : ℕ} {γ : ℝ} (hX : 20 ≤ X)
    (hr : r.Prime) (hs : s.Prime) (hNe : r ≠ s)
    (hrY : powerFloor X γ < r) (hsY : s = 5 ∨ powerFloor X γ < s) :
    let Y := powerFloor X γ
    let B := 2 * X
    let S := squarefreeFixedPowerRight X T γ
    ((markedRow S r s).card : ℝ) ≤
      4 * ((B : ℝ) / ((r * s : ℕ) : ℝ) + 1) * density (rightRoots T) Y + (Y : ℝ) ^ 4128 := by
  intro Y B S
  have hS : markedRow S r s ⊆ sifted (puncturedRoots (rightRoots T) (r * s)) Y 0 B := by
    intro q hq
    have hOld := mem_fixed_mark_base hX (mem_filter.mp hq).1
    obtain ⟨hInt, hSift⟩ := mem_filter.mp hOld
    refine mem_filter.mpr ⟨hInt, ?_⟩
    intro p hp
    by_cases hP : p ∣ r * s
    · simp [puncturedRoots, hP]
    · simpa only [puncturedRoots, ite_eq_right hP] using hSift p hp
  have h := punctured_two_shift_slice_card_le hr hs hNe (rightRoots_local T) hS
    (fun q hq => (mem_filter.mp hq).2.1) (fun q hq => (mem_filter.mp hq).2.2)
  rwa [punctures_do_not_change_density hr hs hrY hsY] at h

#print axioms joint_marks_eq_rows
#print axioms fixed_marked_row_upper

/-- Removing impossible labels keeps the forced factor-five row visible. -/
def optionalLargeMarks (B Y : ℕ) : Finset ℕ :=
  (markingPrimes B).filter (fun r => r = 5 ∨ Y < r)

def largeMarks (B Y : ℕ) : Finset ℕ :=
  (markingPrimes B).filter (fun r => Y < r)

/-- A finite upper bound for the actual paired mark count. The root product
is the full common six-root density at the same cutoff, including when
the second label is forced to be five. -/
theorem fixed_joint_marks_upper {X T : ℕ} {γ : ℝ} (hX : 20 ≤ X)
    (hY : 5 ≤ powerFloor X γ) :
    let Y := powerFloor X γ
    let B := 2 * X
    let S := squarefreeFixedPowerRight X T γ
    jointMarkCount B S ≤
      ∑ r ∈ largeMarks B Y, ∑ s ∈ optionalLargeMarks B Y,
        (4 * ((B : ℝ) / ((r * s : ℕ) : ℝ) + 1) * density (rightRoots T) Y + (Y : ℝ) ^ 4128) := by
  intro Y B S
  let P := markingPrimes B
  let R := largeMarks B Y
  let U := optionalLargeMarks B Y
  let k (r s : ℕ) := ((markedRow S r s).card : ℝ)
  have hV : 0 ≤ density (rightRoots T) Y := by
    unfold density
    apply prod_nonneg
    intro p hp
    linarith only [(rightRoots_local T p (Nat.prime_of_mem_primesLE hp)).2]
  have hSize (q : ℕ) (hq : q ∈ S) : q + 8 ≤ B := by
    have h := (mem_Ioc.mp (mem_filter.mp (show q ∈ jointRight (3 * X / 5) T Y Y from
      (mem_filter.mp hq).1)).1).2
    dsimp only [B]
    omega
  have hPr (r : ℕ) (hr : r ∈ P) : r.Prime := Nat.prime_of_mem_primesLE (mem_filter.mp hr).1
  have hOnly (r s : ℕ) (hr : r.Prime) (hs : s.Prime) {q : ℕ} (hq : q ∈ markedRow S r s) :
      Y < r ∧ (s = 5 ∨ Y < s) := by
    obtain ⟨hqS, hrQ, hsQ⟩ := mem_filter.mp hq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hSix, hEight, _⟩ :=
      mem_filter.mp (show q ∈ jointRight (3 * X / 5) T Y Y from (mem_filter.mp hqS).1)
    refine ⟨lt_of_not_ge (fun h => hSix r (Nat.mem_primesLE.mpr ⟨h, hr⟩) hrQ), ?_⟩
    by_cases h5 : s = 5
    · exact Or.inl h5
    · exact Or.inr (lt_of_not_ge (fun h =>
        hEight s (Nat.mem_primesLE.mpr ⟨h, hs⟩) ((prime_dvd_strip_iff hs h5).mpr hsQ)))
  have hEraseR : (∑ r ∈ P, ∑ s ∈ P, k r s) = ∑ r ∈ R, ∑ s ∈ P, k r s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hR
    apply sum_eq_zero
    intro s hs
    have hempty : markedRow S r s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hR (mem_filter.mpr ⟨hr, (hOnly r s (hPr r hr) (hPr s hs) hq).1⟩)
    simp [k, hempty]
  have hEraseS : (∑ r ∈ R, ∑ s ∈ P, k r s) = ∑ r ∈ R, ∑ s ∈ U, k r s := by
    apply sum_congr rfl
    intro r hr
    symm
    apply sum_subset (filter_subset _ _)
    intro s hs hU
    have hempty : markedRow S r s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hU (mem_filter.mpr ⟨hs, (hOnly r s (hPr r (mem_filter.mp hr).1) (hPr s hs) hq).2⟩)
    simp [k, hempty]
  calc
    _ = ∑ r ∈ P, ∑ s ∈ P, k r s := joint_marks_eq_rows hSize
    _ = ∑ r ∈ R, ∑ s ∈ U, k r s := hEraseR.trans hEraseS
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      apply sum_le_sum
      intro s hs
      obtain ⟨hrP, hrY⟩ := mem_filter.mp hr
      obtain ⟨hsP, hsY⟩ := mem_filter.mp hs
      by_cases hEq : r = s
      · subst s
        have hempty : markedRow S r r = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨_, h1, h2⟩ := mem_filter.mp hq
          have hD := Nat.dvd_sub h2 h1
          have hLe := Nat.le_of_dvd (by omega : 0 < q + 8 - (q + 6)) hD
          have hRy : 5 < r := hY.trans_lt hrY
          omega
        simp only [k, hempty, card_empty, Nat.cast_zero]
        positivity
      · exact fixed_marked_row_upper hX (hPr r hrP) (hPr s hsP) hEq hrY hsY

#print axioms fixed_joint_marks_upper


end TaggedRows

section Example

open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39FourMoment

private theorem prime_set_product_squarefree {P : Finset ℕ} {m : ℕ}
    (hPrime : ∀ p ∈ P, p.Prime) (hProduct : (∏ p ∈ P, p) = m) : Squarefree m := by
  rw [← hProduct]
  simpa only [Nat.primeFactors_prod hPrime] using Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)

private theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem omega_two_prime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a * b).primeFactorsList.length = 2 := by
  rw [omega_mul ha.ne_zero hb.ne_zero, Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
  rfl

private theorem omega_three_prime {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    (a * b * c).primeFactorsList.length = 3 := by
  rw [omega_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero, omega_two_prime ha hb,
    Nat.primeFactorsList_prime hc]
  rfl

private theorem cutoff_example : powerFloor 100000 (1 / 5 : ℝ) = 10 := by
  have h : (100000 : ℝ) ^ (1 / 5 : ℝ) = 10 := by
    rw [show (100000 : ℝ) = (10 : ℝ) ^ (5 : ℝ) by norm_num [Real.rpow_ofNat]]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (10 : ℝ))]
    norm_num
  unfold powerFloor
  rw [Nat.cast_ofNat, h]
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- This actual centered Chen witness has cutoff ten and a squarefree full
product. Each additional raw shift nevertheless has three prime factors. -/
theorem one_side_pointwise_counterexample :
    68147 ∈ squarefreeFixedPowerRight 100000 150454 (1 / 5 : ℝ) ∧
      68147 ∉ oneSideP2 (squarefreeFixedPowerRight 100000 150454 (1 / 5 : ℝ)) := by
  have hq : 68147 ∈ fixedPowerRight 100000 150454 (1 / 5 : ℝ) := by
    unfold fixedPowerRight
    rw [cutoff_example]
    change 68147 ∈ (Ioc 60000 120000).filter (fun q => _)
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by decide, by decide⟩, ?_⟩
    change 82307 ∈ Ioc 60000 120000 ∧ IsChen 68147 ∧ IsChen 82307 ∧
      Clean 10 68147 ∧ Clean 10 68149 ∧ Clean 10 82307 ∧ Clean 10 82309 ∧
      68147 % 6 = 5 ∧ 68155 % 25 ≠ 0 ∧ Clean 10 68153 ∧ Clean 10 (stripFive 68155) ∧
      rightWheel 68147
    have hClean (n : ℕ) (h₂ : ¬ 2 ∣ n) (h₃ : ¬ 3 ∣ n)
        (h₅ : ¬ 5 ∣ n) (h₇ : ¬ 7 ∣ n) : Clean 10 n := by
      intro r hr
      have hpr : (10 : ℕ).primesLE = {2, 3, 5, 7} := by decide +kernel
      rw [hpr] at hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h₂
      · exact h₃
      · exact h₅
      · exact h₇
    refine ⟨mem_Ioc.mpr ⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, ?_⟩
      change (68149 : ℕ).primeFactorsList.length ≤ 2
      rw [show (68149 : ℕ) = 23 * 2963 by decide, omega_two_prime (by norm_num) (by norm_num)]
    · refine ⟨by norm_num, ?_⟩
      change (82309 : ℕ).primeFactorsList.length ≤ 2
      rw [show (82309 : ℕ) = 53 * 1553 by decide, omega_two_prime (by norm_num) (by norm_num)]
    · exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · have hG : stripFive 68155 = 13631 := by norm_num [stripFive]
      rw [hG]
      exact hClean _ (by decide) (by decide) (by decide) (by decide)
    · exact ⟨Or.inr (by decide), by decide, by decide, by decide, by decide⟩
  let F : Finset ℕ := {82307, 53, 1553, 68147, 23, 2963, 17, 19, 211, 5, 43, 317}
  have hP : ∀ p ∈ F, p.Prime := by
    intro p hp
    simp only [F, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hProd : (∏ p ∈ F, p) = fullProduct 150454 68147 := by decide +kernel
  refine ⟨mem_filter.mpr ⟨hq, prime_set_product_squarefree hP hProd⟩, ?_⟩
  intro hBad
  obtain h₆ | h₈ := (mem_filter.mp hBad).2
  · change (68153 : ℕ).primeFactorsList.length ≤ 2 at h₆
    rw [show (68153 : ℕ) = 17 * 19 * 211 by decide,
      omega_three_prime (by norm_num) (by norm_num) (by norm_num)] at h₆
    omega
  · change (68155 : ℕ).primeFactorsList.length ≤ 2 at h₈
    rw [show (68155 : ℕ) = 5 * 43 * 317 by decide,
      omega_three_prime (by norm_num) (by norm_num) (by norm_num)] at h₈
    omega

end Example

#print axioms one_side_pointwise_counterexample

end QuantRowsToJoint39OneSideP2

