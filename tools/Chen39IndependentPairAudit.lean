import ChenZeroTransfer
import Chen39NextPositive

/-!
# Independent Chen pairs on targets separated by six

Both pairs below use actual Chen primes from the same calibrated block. A
prescribed gap of six on the right occurs precisely on the shared-left diagonal.
-/

namespace Chen39IndependentPairAudit

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenZeroTransfer
open scoped Classical Topology

open private Chen39NextPositive.block_square_energy from Chen39NextPositive

/-- Possible left summands of a true ordinary Chen representation in the block. -/
noncomputable def leftSummands (N T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter (fun p =>
    p ∈ Ioc N (2 * N) ∧ T - p ∈ Ioc N (2 * N) ∧ IsChen p ∧ IsChen (T - p))

noncomputable def independentPairs (N T : ℕ) : Finset (ℕ × ℕ) :=
  leftSummands N T ×ˢ leftSummands N (T + 6)

noncomputable def sameLeft (N T : ℕ) : Finset (ℕ × ℕ) :=
  (independentPairs N T).filter fun z => z.1 = z.2

noncomputable def differentLeft (N T : ℕ) : Finset (ℕ × ℕ) :=
  (independentPairs N T).filter fun z => z.1 ≠ z.2

theorem right_gap_six_iff_same_left {N T : ℕ} {z : ℕ × ℕ} (hz : z ∈ independentPairs N T) :
    T + 6 - z.2 = (T - z.1) + 6 ↔ z ∈ sameLeft N T := by
  obtain ⟨hFirst, hSecond⟩ := mem_product.mp hz
  have h₁ := mem_range.mp (mem_filter.mp hFirst).1
  have h₂ := mem_range.mp (mem_filter.mp hSecond).1
  simp only [sameLeft, mem_filter, hz, true_and]
  omega

theorem same_left_card_le (N T : ℕ) : (sameLeft N T).card ≤ N := by
  have h : (sameLeft N T).card ≤ (Ioc N (2 * N)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      have hFirst := (mem_product.mp (mem_filter.mp hz).1).1
      exact (mem_filter.mp hFirst).2.1
    · intro z hz w hw hEq
      have h₁ := (mem_filter.mp hz).2
      have h₂ := (mem_filter.mp hw).2
      exact Prod.ext hEq (h₁.symm.trans (hEq.trans h₂))
  simpa only [Nat.card_Ioc, show 2 * N - N = N by omega] using h

/-- In the actual upper calibration band a single residue mask does not collapse
    the physical positions of the two potential left summands. -/
theorem common_residue_has_distinct_positions {N T d a : ℕ} (hd : 0 < d)
    (hBig : 40 * (d + 1) ≤ N) (hLo : 3 * N ≤ T) (hHi : 4 * (T + 6) ≤ 7 * (2 * N))
    (ha6 : a % 6 = 5) :
    ∃ p p' : ℕ, p ≠ p' ∧ p % d = a % d ∧ p' % d = a % d ∧ p % 6 = 5 ∧ p' % 6 = 5 ∧
      p ∈ Ioc N (2 * N) ∧ p' ∈ Ioc N (2 * N) ∧ T - p ∈ Ioc N (2 * N) ∧ T + 6 - p' ∈ Ioc N (2 * N) := by
  let D := d.lcm 6
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hDmax : D ≤ 6 * d := by
    simpa only [Nat.mul_comm] using
      Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0 < 6)) (Nat.lcm_dvd_mul d 6)
  let lo := T + 6 - 2 * N + 1
  let p := D * (lo / D + 1) + a % D
  have hUpper := Nat.mul_div_le lo D
  have hLower := Nat.lt_mul_div_succ lo hD
  have hRem := Nat.mod_lt a hD
  have hp : lo < p ∧ p ≤ lo + 2 * D := by
    dsimp only [p]
    rw [Nat.mul_add, mul_one] at hLower ⊢
    omega
  have hpMod : p ≡ a [MOD D] := by
    change (D * (lo / D + 1) + a % D) % D = a % D
    simp [Nat.add_mod]
  have hp'Mod : p + D ≡ a [MOD D] := by
    change (p + D) % D = a % D
    rw [Nat.add_mod_right]
    exact hpMod
  have hp6 : p % 6 = 5 := by
    have h := hpMod.of_dvd (Nat.dvd_lcm_right d 6)
    change p % 6 = a % 6 at h
    exact h.trans ha6
  have hp'6 : (p + D) % 6 = 5 := by
    have h := hp'Mod.of_dvd (Nat.dvd_lcm_right d 6)
    change (p + D) % 6 = a % 6 at h
    exact h.trans ha6
  refine ⟨p, p + D, by omega, hpMod.of_dvd (Nat.dvd_lcm_left d 6),
    hp'Mod.of_dvd (Nat.dvd_lcm_left d 6), hp6, hp'6, ?_, ?_, ?_, ?_⟩
  all_goals apply mem_Ioc.mpr; dsimp only [lo] at hp; omega

private theorem genuine_zero_outside {N : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) {p : ℕ} (hp : p ∉ Ioc N (2 * N)) : ν p = 0 := by
  linarith only [(hb.1 p).1, (hb.1 p).2, (hb.2.2.2.1 p hp).2]

private theorem pairValue_le_weighted_left_count {N T : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) :
    pairValue T ν ν ≤ ((leftSummands N T).card : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
  have hBound (p : ℕ) (hp : p ∈ Ioc N (2 * N)) : 0 ≤ ν p ∧ ν p ≤ (N : ℝ) ^ e :=
    ⟨(hb.1 p).1, (le_add_of_nonneg_right (hb.1 p).2).trans
      ((le_abs_self _).trans (hb.2.2.2.2.1 p hp).2)⟩
  have hs : (∑ p ∈ leftSummands N T, ν p * ν (T - p)) = pairValue T ν ν := by
    apply sum_subset (filter_subset _ _)
    intro p hp hOutside
    by_contra hNonzero
    have hpν := left_ne_zero_of_mul hNonzero
    have hqν := right_ne_zero_of_mul hNonzero
    have hpIn : p ∈ Ioc N (2 * N) := by
      by_contra h
      exact hpν (genuine_zero_outside hb h)
    have hqIn : T - p ∈ Ioc N (2 * N) := by
      by_contra h
      exact hqν (genuine_zero_outside hb h)
    exact hOutside (mem_filter.mpr ⟨hp, hpIn, hqIn, (hb.2.1 p hpν).2, (hb.2.1 _ hqν).2⟩)
  rw [← hs]
  calc
    _ ≤ ∑ _p ∈ leftSummands N T, ((N : ℝ) ^ e) ^ 2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, hpI, hqI, _, _⟩ := mem_filter.mp hp
      rw [sq]
      exact mul_le_mul (hBound p hpI).2 (hBound _ hqI).2 (hBound _ hqI).1 (by positivity)
    _ = _ := by simp

private def errorValue (u ν m : ℕ → ℝ) (T : ℕ) : ℝ := pairValue T u (fun p => ν p + m p)

private noncomputable def largeError (N : ℕ) (e : ℝ) (u ν m : ℕ → ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T => (N : ℝ) ^ (1 - e) / 2 ≤ |errorValue u ν m T|)

private theorem large_error_bound {N : ℕ} (hN : 0 < N) {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) :
    ((largeError N e u ν m).card : ℝ) ≤ 4 * (N : ℝ) ^ (1 - 2 * κ + 4 * e) := by
  let M := (N : ℝ) ^ (1 - κ)
  let H := (N : ℝ) ^ (1 - e) / 2
  let w : ℕ → ℝ := fun p => ν p + m p
  let A := largeError N e u ν m
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hH : 0 < H := div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)
  have hL2 := Chen39NextPositive.block_convolution_energy N u w
    (fun p hp => (hb.2.2.2.1 p hp).1) (fun p hp => (hb.2.2.2.1 p hp).2) hb.2.2.2.2.2.1
  have hEnergy := Chen39NextPositive.block_square_energy N e hN w (fun p hp => (hb.2.2.2.2.1 p hp).2)
  have hLo : (A.card : ℝ) * H ^ 2 ≤ M ^ 2 * (N : ℝ) ^ (1 + 2 * e) := calc
    _ = ∑ _T ∈ A, H ^ 2 := by simp
    _ ≤ ∑ T ∈ A, (errorValue u ν m T) ^ 2 := by
      apply sum_le_sum
      intro T hT
      simpa only [sq_abs] using pow_le_pow_left₀ hH.le (mem_filter.mp hT).2 2
    _ ≤ ∑ T ∈ range (4 * N + 1), (errorValue u ν m T) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hL2.trans (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _))
  have hPower : M ^ 2 * (N : ℝ) ^ (1 + 2 * e) =
      (4 * (N : ℝ) ^ (1 - 2 * κ + 4 * e)) * H ^ 2 := by
    dsimp [M, H]
    calc
      _ = (N : ℝ) ^ (((1 - κ) + (1 - κ)) + (1 + 2 * e)) := by
        rw [Real.rpow_add hx ((1 - κ) + (1 - κ)) (1 + 2 * e), Real.rpow_add hx (1 - κ) (1 - κ), sq]
      _ = (N : ℝ) ^ ((1 - 2 * κ + 4 * e) + ((1 - e) + (1 - e))) := by congr 1; ring
      _ = _ := by
        rw [Real.rpow_add hx (1 - 2 * κ + 4 * e) ((1 - e) + (1 - e)), Real.rpow_add hx (1 - e) (1 - e)]
        ring
  rw [hPower] at hLo
  exact le_of_mul_le_mul_right hLo (pow_pos hH 2)

private theorem row_count_lower {N T : ℕ} (hN : 0 < N) {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (hLo : 5 * (2 * N) ≤ 4 * T) (hHi : 4 * T ≤ 7 * (2 * N))
    (hSix : T % 6 = 4) (hErr : |errorValue u ν m T| < (N : ℝ) ^ (1 - e) / 2) :
    (N : ℝ) ^ (1 - 3 * e) / 2 ≤ ((leftSummands N T).card : ℝ) := by
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hModel := hb.2.2.2.2.2.2 T hLo hHi hSix
  have hSieve := lower_sieve_pair T ν m u v (fun p => (hb.1 p).1) (fun p => (hb.1 p).2) hb.2.2.1
  change pairValue T m m + errorValue u ν m T - pairValue T v (fun p => ν p + m p) ≤ pairValue T ν ν at hSieve
  have hMass : (N : ℝ) ^ (1 - e) / 2 ≤ pairValue T ν ν := by
    have hLeft := (neg_le_abs (errorValue u ν m T)).trans_lt hErr
    linarith only [hModel, hSieve, hLeft]
  have hWeight : ((N : ℝ) ^ (1 - 3 * e) / 2) * ((N : ℝ) ^ e) ^ 2 = (N : ℝ) ^ (1 - e) / 2 := by
    rw [div_mul_eq_mul_div, sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 2
    ring
  have hh := hMass.trans (pairValue_le_weighted_left_count (T := T) hb)
  rw [← hWeight] at hh
  exact le_of_mul_le_mul_right hh (sq_pos_of_pos (Real.rpow_pos_of_pos hx e))

private theorem both_calibrated {X T s : ℕ} (hX : 120 ≤ X) (hT : T ∈ window X) (hs : s ≤ 6) :
    5 * (2 * scale X) ≤ 4 * (T + s) ∧ 4 * (T + s) ≤ 7 * (2 * scale X) ∧
      T + s ∈ range (4 * scale X + 1) := by
  obtain ⟨hI, _⟩ := mem_filter.mp hT
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hI
  unfold scale
  exact ⟨by omega, by omega, mem_range.mpr (by omega)⟩

private noncomputable def expandedBad (X : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((window X).filter (· ∈ B)) ∪ ((window X).filter (fun T => T + 6 ∈ B))

private theorem expanded_bad_card (X : ℕ) (B : Finset ℕ) : (expandedBad X B).card ≤ 2 * B.card := by
  have hFirst : ((window X).filter (· ∈ B)).card ≤ B.card :=
    card_le_card fun _ hn => (mem_filter.mp hn).2
  have hSecond : ((window X).filter (fun T => T + 6 ∈ B)).card ≤ B.card := by
    apply card_le_card_of_injOn (fun T => T + 6)
    · intro T hT
      exact (mem_filter.mp hT).2
    · intro T _ T' _ he
      change T + 6 = T' + 6 at he
      omega
  exact (card_union_le _ _).trans (by omega)

/-- The ordinary sieve supplies a large product of two actual representation families
    even after removing all of their potential shared-left matches. -/
theorem eventually_many_independent_pairs :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ B : Finset ℕ, (B.card : ℝ) ≤ 8 * (X : ℝ) ^ (1 - 3 * κ / 2) ∧
        ∀ T ∈ window X, T ∉ B →
          (scale X : ℝ) ^ (2 - 3 * κ / 4) / 4 ≤ ((independentPairs (scale X) T).card : ℝ) ∧
          (scale X : ℝ) ^ (2 - 3 * κ / 4) / 4 - (scale X : ℝ) ≤
            ((differentLeft (scale X) T).card : ℝ) := by
  obtain ⟨κ, hκ, hκ₁, hModel⟩ := sieve_blocks_exist
  let e := κ / 8
  refine ⟨κ, hκ, hκ₁, ?_⟩
  have he : 0 < e := by dsimp [e]; positivity
  have hs : Tendsto scale atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2 * b + 5)] with X hX
    unfold scale
    omega
  filter_upwards [eventually_ge_atTop (120 : ℕ), hs.eventually (hModel e he)] with X hX hBlock
  obtain ⟨ν, m, u, v, hb⟩ := hBlock
  let N := scale X
  let A := largeError N e u ν m
  let B := expandedBad X A
  have hN : 0 < N := by dsimp [N, scale]; omega
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (show N ≤ X by dsimp [N, scale]; omega)
  have hCut : ((A.card : ℝ)) ≤ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
    have hExpr : 1 - 2 * κ + 4 * e = 1 - 3 * κ / 2 := by dsimp [e]; ring
    have hCap := large_error_bound hN hb
    rw [hExpr] at hCap
    exact hCap.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hNX (by linarith)) (by norm_num))
  have hBad : (B.card : ℝ) ≤ 8 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
    have h := (Nat.cast_le.mpr (expanded_bad_card X A) : (B.card : ℝ) ≤ ↑(2 * A.card))
    push_cast at h
    linarith only [h, hCut]
  refine ⟨B, hBad, ?_⟩
  intro T hT hNo
  obtain ⟨h₁, h₂, hR⟩ := both_calibrated hX hT (s := 0) (by decide)
  have h₆ := (mem_filter.mp hT).2
  obtain ⟨h₃, h₄, hR₆⟩ := both_calibrated hX hT (s := 6) le_rfl
  have hNo₁ : T ∉ A := fun h => hNo (mem_union_left _ (mem_filter.mpr ⟨hT, h⟩))
  have hNo₂ : T + 6 ∉ A := fun h => hNo (mem_union_right _ (mem_filter.mpr ⟨hT, h⟩))
  have hErr₁ : |errorValue u ν m T| < (N : ℝ) ^ (1 - e) / 2 := lt_of_not_ge fun h => hNo₁
    (mem_filter.mpr ⟨by simpa using hR, h⟩)
  have hErr₂ : |errorValue u ν m (T + 6)| < (N : ℝ) ^ (1 - e) / 2 := lt_of_not_ge fun h => hNo₂
    (mem_filter.mpr ⟨hR₆, h⟩)
  have hLeft := row_count_lower hN hb (T := T) (by simpa using h₁) (by simpa using h₂) h₆ hErr₁
  have hRight := row_count_lower hN hb (T := T + 6) h₃ h₄ (by omega) hErr₂
  have hProduct : (N : ℝ) ^ (2 - 3 * κ / 4) / 4 ≤ ((independentPairs N T).card : ℝ) := by
    have heq : 2 - 3 * κ / 4 = (1 - 3 * e) + (1 - 3 * e) := by dsimp [e]; ring
    rw [heq, Real.rpow_add hx]
    calc
      _ = ((N : ℝ) ^ (1 - 3 * e) / 2) * ((N : ℝ) ^ (1 - 3 * e) / 2) := by ring
      _ ≤ _ := by
        rw [independentPairs, card_product, Nat.cast_mul]
        exact mul_le_mul hLeft hRight (by positivity) (Nat.cast_nonneg _)
  refine ⟨hProduct, ?_⟩
  have hSplit : ((sameLeft N T).card : ℝ) + ((differentLeft N T).card : ℝ) =
      ((independentPairs N T).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := independentPairs N T) (fun z => z.1 = z.2)
  have hDiag : ((sameLeft N T).card : ℝ) ≤ N := Nat.cast_le.mpr (same_left_card_le N T)
  linarith only [hSplit, hDiag, hProduct]

noncomputable def shortDivisorWeight (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (· ≤ D), -(ArithmeticFunction.moebius d : ℝ) * Real.log d

/-- A truncated divisor coefficient below a prime cannot see that prime. -/
theorem short_divisor_weight_prime_zero {D n : ℕ} (hD : D < n) (hn : n.Prime) :
    shortDivisorWeight D n = 0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd, hle⟩ := mem_filter.mp hd
  rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mem_divisors hd) with rfl | rfl
  · simp
  · omega

#print axioms right_gap_six_iff_same_left
#print axioms common_residue_has_distinct_positions
#print axioms eventually_many_independent_pairs
#print axioms short_divisor_weight_prime_zero

end Chen39IndependentPairAudit
