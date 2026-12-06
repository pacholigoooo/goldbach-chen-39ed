import QuantRowsToJoint39Auxiliary

/-! Factor counts with multiplicity at the unfloored power cutoff. -/

namespace Chen39JointFactorCount

open Finset Filter ArithmeticFunction ChenSquareSample.BrunCut ChenAllResidueRows
open QuantRowsToJoint39Auxiliary QuantRowsToJoint39FourMoment
open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open scoped Classical Topology

private theorem product_ge_power {A : ℝ} (hA : 0 < A) (xs : List ℕ)
    (h : ∀ p ∈ xs, A < (p : ℝ)) : A ^ xs.length ≤ (xs.prod : ℝ) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have ht := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have hp := (h p List.mem_cons_self).le
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ]
    exact (mul_le_mul ht hp hA.le (Nat.cast_nonneg xs.prod)).trans_eq (mul_comm ..)

theorem factor_count_lt_inverse {B t : ℕ} {γ : ℝ} (hB : 1 < B) (hγ : 0 < γ)
    (ht : 0 < t) (htB : t ≤ B) (hclean : Clean ⌊(B : ℝ) ^ γ⌋₊ t) :
    (t.primeFactorsList.length : ℝ) < 1 / γ := by
  let A := (B : ℝ) ^ γ
  have hBr : (1 : ℝ) < B := Nat.one_lt_cast.mpr hB
  have hA : 0 < A := Real.rpow_pos_of_pos (zero_lt_one.trans hBr) _
  have hlarge (p : ℕ) (hp : p ∈ t.primeFactorsList) : A < p := by
    apply Nat.lt_of_floor_lt
    by_contra! hle
    exact hclean p (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactorsList hp⟩)
      (Nat.dvd_of_mem_primeFactorsList hp)
  cases heq : t.primeFactorsList with
  | nil => simpa only [List.length_nil, Nat.cast_zero] using one_div_pos.mpr hγ
  | cons p xs =>
    have hp : A < p := hlarge p (heq ▸ List.mem_cons_self)
    have htail := product_ge_power hA xs (fun s hs => hlarge s (heq ▸ List.mem_cons_of_mem _ hs))
    have hpr : (p : ℝ) * (xs.prod : ℝ) = t := by
      have hnat := Nat.prod_primeFactorsList ht.ne'
      rw [heq, List.prod_cons] at hnat
      exact_mod_cast hnat
    have hprod : A ^ (p :: xs).length < (B : ℝ) := calc
      _ = A * A ^ xs.length := by simp [pow_succ, mul_comm]
      _ < (p : ℝ) * A ^ xs.length := mul_lt_mul_of_pos_right hp (pow_pos hA _)
      _ ≤ (p : ℝ) * (xs.prod : ℝ) := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg p)
      _ = t := hpr
      _ ≤ _ := Nat.cast_le.mpr htB
    have hex : (B : ℝ) ^ (γ * ((p :: xs).length : ℝ)) < (B : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_mul (Nat.cast_nonneg B), Real.rpow_natCast, Real.rpow_one]
      exact hprod
    exact (lt_div_iff₀ hγ).mpr (by simpa only [mul_comm] using (Real.rpow_lt_rpow_left_iff hBr).mp hex)

private theorem small_shifts {q : ℕ} (h : q % 150 = 11 ∨ q % 150 = 47) :
    (¬ 2 ∣ q + 6 ∧ ¬ 2 ∣ stripFive (q + 8)) ∧
    (¬ 3 ∣ q + 6 ∧ ¬ 3 ∣ stripFive (q + 8)) ∧
    (¬ 5 ∣ q + 6 ∧ ¬ 5 ∣ stripFive (q + 8)) ∧ ¬ 25 ∣ q + 8 := by
  rcases h with h | h <;> unfold stripFive <;> split_ifs <;> omega

theorem clean_shifts {Y q : ℕ} (hw : rightWheel q) (h : RightClean Y q) :
    Clean Y (q + 6) ∧ Clean Y (stripFive (q + 8)) ∧ ¬25 ∣ q + 8 := by
  have hs := small_shifts hw.1
  have hall (p : ℕ) (hp : p ∈ Y.primesLE) : ¬p ∣ q + 6 ∧ ¬p ∣ stripFive (q + 8) := by
    by_cases h7 : 7 < p
    · obtain ⟨_, _, h6, h8⟩ := h p hp h7
      exact ⟨h6, fun hd => h8 (hd.trans (ChenAllResidueRows.strip_dvd _))⟩
    have hprime := Nat.prime_of_mem_primesLE hp
    have hp7 := Nat.le_of_not_gt h7
    have hor : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> norm_num at *
    rcases hor with rfl | rfl | rfl | rfl
    · exact hs.1
    · exact hs.2.1
    · exact hs.2.2.1
    · exact ⟨hw.2.2.2.1, fun hd => hw.2.2.2.2 (hd.trans (ChenAllResidueRows.strip_dvd _))⟩
  exact ⟨fun p hp => (hall p hp).1, fun p hp => (hall p hp).2, hs.2.2.2⟩

theorem omega_eight_le_strip_add_one (q : ℕ) :
    (q + 8).primeFactorsList.length ≤ (stripFive (q + 8)).primeFactorsList.length + 1 := by
  by_cases h : 5 ∣ q + 8
  · obtain ⟨k, hk⟩ := h
    have hk₀ : k ≠ 0 := by omega
    have hs : stripFive (q + 8) = k := by simp [stripFive, hk]
    change cardFactors (q + 8) ≤ cardFactors (stripFive (q + 8)) + 1
    rw [hs, hk, cardFactors_mul (by decide : 5 ≠ 0) hk₀,
      cardFactors_eq_one_iff_prime.mpr (by decide : Nat.Prime 5)]
    omega
  · simp [stripFive, h]

theorem both_factor_counts {B q : ℕ} {γ : ℝ} (hB : q + 8 ≤ B) (hγ : 0 < γ)
    (hw : rightWheel q) (h : RightClean ⌊(B : ℝ) ^ γ⌋₊ q) :
    ((q + 6).primeFactorsList.length : ℝ) < 1 / γ ∧
    ((stripFive (q + 8)).primeFactorsList.length : ℝ) < 1 / γ ∧
    ((q + 8).primeFactorsList.length : ℝ) < 1 / γ + 1 ∧ ¬25 ∣ q + 8 := by
  obtain ⟨h6, hs, h25⟩ := clean_shifts hw h
  have hB' : 1 < B := by omega
  have hpos : 0 < stripFive (q + 8) := by unfold stripFive; split_ifs <;> omega
  have hsb := (Nat.le_of_dvd (by omega : 0 < q + 8) (ChenAllResidueRows.strip_dvd _)).trans hB
  have hsmall := factor_count_lt_inverse hB' hγ hpos hsb hs
  have hm : ((q + 8).primeFactorsList.length : ℝ) ≤ (stripFive (q + 8)).primeFactorsList.length + 1 := by
    exact_mod_cast omega_eight_le_strip_add_one q
  exact ⟨factor_count_lt_inverse hB' hγ (by omega) (by omega) h6, hsmall,
    by linarith only [hm, hsmall], h25⟩

/-- The upper end may be twice the scale in the original target window.
    The factor of two still permits the integer bound floor(1/γ). -/
theorem eventually_factor_count_double {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ 2 * X →
      Clean ⌊(X : ℝ) ^ γ⌋₊ t → t.primeFactorsList.length ≤ ⌊1 / γ⌋₊ := by
  let K := ⌊1 / γ⌋₊ + 1
  have hk : (1 : ℝ) < γ * K := by
    have hx := Nat.lt_floor_add_one (1 / γ)
    have hh := (div_lt_iff₀ hγ).mp hx
    dsimp only [K]
    push_cast
    linarith only [hh]
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hk)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop 3, eventually_ge_atTop (2 : ℕ)] with X hXpow hX
  intro t hpos hbound hclean
  by_contra! hlong
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hK : (K : ℝ) ≤ t.primeFactorsList.length := by exact_mod_cast (show K ≤ _ from hlong)
  have hlarge (p : ℕ) (hp : p ∈ t.primeFactorsList) : (X : ℝ) ^ γ < p := by
    apply Nat.lt_of_floor_lt
    by_contra! hl
    exact hclean p (Nat.mem_primesLE.mpr ⟨hl, Nat.prime_of_mem_primeFactorsList hp⟩)
      (Nat.dvd_of_mem_primeFactorsList hp)
  have hprod := product_ge_power (Real.rpow_pos_of_pos hx₀ γ) _ hlarge
  rw [Nat.prod_primeFactorsList hpos.ne'] at hprod
  change 3 ≤ (X : ℝ) ^ (γ * K - 1) at hXpow
  have hc : (2 : ℝ) * X < t := calc
    _ < 3 * (X : ℝ) := by linarith only [hx₀]
    _ ≤ (X : ℝ) ^ (γ * K - 1) * X := mul_le_mul_of_nonneg_right hXpow hx₀.le
    _ = (X : ℝ) ^ (γ * K) := by rw [← Real.rpow_add_one hx₀.ne', sub_add_cancel]
    _ ≤ (X : ℝ) ^ (γ * (t.primeFactorsList.length : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hx (mul_le_mul_of_nonneg_left hK hγ.le)
    _ ≤ _ := by rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]; exact hprod
  exact (not_lt_of_ge (by exact_mod_cast hbound : (t : ℝ) ≤ 2 * X)) hc

#print axioms factor_count_lt_inverse
#print axioms clean_shifts
#print axioms both_factor_counts
#print axioms eventually_factor_count_double

end Chen39JointFactorCount
