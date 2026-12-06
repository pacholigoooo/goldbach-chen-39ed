import ChenRightWindowLogTwo

/-!
A two-linear-form Brun upper bound for the number of genuine candidate
right endpoints. Only primality of q and q+6 is used here.
-/

namespace ChenGapSixUpper

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenRightWindowLogTwo
open scoped Classical Topology
open private ChenRightWindowLogTwo.twinRoots ChenRightWindowLogTwo.twin_roots_card_two
  ChenRightWindowLogTwo.twin_roots_admissible ChenRightWindowLogTwo.twin_density_le
  ChenRightWindowLogTwo.primes_eq from ChenRightWindowLogTwo
open private ChenSquareSample.RoughModel.interval_upper_zero from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def primePairs (N : ℕ) : Finset ℕ :=
  (range N).filter (fun s => s.Prime ∧ (s + 6).Prime)

private def gapRoots (p : ℕ) : Finset (ZMod p) := {0, -6}

private theorem same_card {p : ℕ} (hp : p.Prime) (h₃ : p ≠ 3) :
    (gapRoots p).card = (ChenRightWindowLogTwo.twinRoots p).card := by
  by_cases h₂ : p = 2
  · subst p
    decide
  have hNe : (0 : ZMod p) ≠ -6 := by
    intro h
    have hz : ((6 : ℕ) : ZMod p) = 0 := by linear_combination h
    have hd := (ZMod.natCast_eq_zero_iff 6 p).mp hz
    rw [show 6 = 2 * 3 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  rw [gapRoots, card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton,
    ChenRightWindowLogTwo.twin_roots_card_two hp h₂]

private theorem admissible (p : ℕ) (hp : p.Prime) :
    (gapRoots p).card ≤ 4 ∧ localMass gapRoots p ≤ 4 / 5 := by
  by_cases h₃ : p = 3
  · subst p
    have h : (gapRoots 3).card = 1 := by decide
    norm_num [h, localMass]
  simpa only [localMass, same_card hp h₃] using ChenRightWindowLogTwo.twin_roots_admissible p hp

private theorem density_le {w : ℕ} (hw : 3 ≤ w) :
    density gapRoots w ≤ 4 / Real.log ((w : ℝ) + 1) ^ 2 := by
  let f := fun p => 1 - localMass ChenRightWindowLogTwo.twinRoots p
  have hProd : density gapRoots w = (∏ p ∈ w.primesLE, (if p = 3 then (2 : ℝ) else 1) * f p) := by
    apply prod_congr rfl
    intro p hp
    by_cases h₃ : p = 3
    · subst p
      have hS : (gapRoots 3).card = 1 := by decide
      have hT : (ChenRightWindowLogTwo.twinRoots 3).card = 2 := by decide
      norm_num [f, localMass, hS, hT]
    · simp only [h₃, ite_false, one_mul, f, localMass, same_card (Nat.prime_of_mem_primesLE hp) h₃]
  have h₃ : (3 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, Nat.prime_three⟩
  have hExc : (∏ p ∈ w.primesLE, (if p = 3 then (2 : ℝ) else 1)) = 2 := by simp [h₃]
  rw [hProd, prod_mul_distrib, hExc]
  change 2 * density ChenRightWindowLogTwo.twinRoots w ≤ _
  calc
    _ ≤ 2 * (2 / Real.log ((w : ℝ) + 1) ^ 2) := by
      exact mul_le_mul_of_nonneg_left (ChenRightWindowLogTwo.twin_density_le w (by omega)) (by norm_num)
    _ = _ := by ring

private theorem finite_upper (N w : ℕ) (hw : 3 ≤ w) :
    ((primePairs N).card : ℝ) ≤ w + 1 + 4 * ((N : ℝ) + 1) *
      (4 / Real.log ((w : ℝ) + 1) ^ 2) + ((w : ℝ) ^ 1040) ^ 2 := by
  have hs : primePairs N ⊆ range (w + 1) ∪ sifted gapRoots w 0 N := by
    intro s hs
    obtain ⟨hsN, hP, hS⟩ := mem_filter.mp hs
    by_cases hsw : s ≤ w
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_range.mp hsN).le⟩, ?_⟩
    intro p hp hbad
    rw [ChenRightWindowLogTwo.primes_eq] at hp
    obtain ⟨hpw, hpP⟩ := Nat.mem_primesLE.mp hp
    simp only [gapRoots, mem_insert, mem_singleton] at hbad
    rcases hbad with hz | hz
    · have he := (Nat.prime_dvd_prime_iff_eq hpP hP).mp ((ZMod.natCast_eq_zero_iff s p).mp hz)
      omega
    · have he : ((s + 6 : ℕ) : ZMod p) = 0 := by push_cast; rw [hz]; ring
      have hEq := (Nat.prime_dvd_prime_iff_eq hpP hS).mp ((ZMod.natCast_eq_zero_iff _ _).mp he)
      omega
  have hNat := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hNat
  have hR : ((primePairs N).card : ℝ) ≤ (w : ℝ) + 1 + ((sifted gapRoots w 0 N).card : ℝ) := by
    exact_mod_cast hNat
  have hU := ChenSquareSample.RoughModel.interval_upper_zero gapRoots w N admissible
  rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow] at hU
  have hd := mul_le_mul_of_nonneg_left (density_le hw) (show 0 ≤ 4 * ((N : ℝ) + 1) by positivity)
  linarith only [hR, hU, hd]

/-- A fixed separation of six admits the usual two-dimensional prime-pair upper sieve. -/
theorem gap_six_capacity :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ((primePairs N).card : ℝ) * Real.log (N : ℝ) ^ 2 ≤ K * N := by
  let e : ℝ := 1 / 8192
  have he : 0 < e := by norm_num [e]
  refine ⟨3 + 32 / e ^ 2, by positivity, ?_⟩
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := (tendsto_rpow_atTop he).comp hn
  filter_upwards [eventually_ge_atTop (2 : ℕ), hpow.eventually_ge_atTop 3,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)] with N hN hCut hLogSmall
  let w : ℕ := ⌊(N : ℝ) ^ e⌋₊
  have hx₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx : (0 : ℝ) < N := zero_lt_one.trans_le hx₁
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw : 3 ≤ w := Nat.le_floor hCut
  have hwr : (w : ℝ) ≤ (N : ℝ) ^ e := Nat.floor_le (by positivity)
  have hShort : e * Real.log (N : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx e) (Nat.lt_floor_add_one ((N : ℝ) ^ e)).le
    simpa only [Real.log_rpow hx] using h
  have hHalf : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
    rw [← Real.rpow_add hx]; norm_num
  have hNlog : Real.log (N : ℝ) ≤ scaleLog N := by
    exact (Real.log_le_log hx (by exact_mod_cast (show N ≤ 3 * N by omega))).trans (scale_log_ge_block_log N)
  have hSQ : Real.log (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [one_mul] using (pow_le_pow_left₀ hL.le hNlog 2).trans hLogSmall
  have hErr₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hwr _).trans ?_
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [e])
  have hErr₂ : (w : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
    hwr.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num [e]))
  have hOne : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hx₁ (by norm_num)
  have hSmall : ((w : ℝ) + 1 + ((w : ℝ) ^ 1040) ^ 2) * Real.log (N : ℝ) ^ 2 ≤ 3 * N := by
    calc
      _ ≤ (3 * (N : ℝ) ^ (1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul (by linarith only [hErr₁, hErr₂, hOne]) hSQ (sq_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, hHalf]
  have hDense := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
    (sq_pos_of_pos (mul_pos he hL)) (pow_le_pow_left₀ (mul_nonneg he.le hL.le) hShort 2)
  have hMain : (4 * ((N : ℝ) + 1) * (4 / Real.log ((w : ℝ) + 1) ^ 2)) * Real.log (N : ℝ) ^ 2 ≤
      (32 / e ^ 2) * N := by
    calc
      _ ≤ (4 * (2 * (N : ℝ)) * (4 / (e * Real.log (N : ℝ)) ^ 2)) * Real.log (N : ℝ) ^ 2 := by
        have hh : 4 * ((N : ℝ) + 1) ≤ 4 * (2 * (N : ℝ)) := by linarith only [hx₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hh hDense (by positivity) (by positivity)) (sq_nonneg _)
      _ = _ := by field_simp [he.ne', hL.ne']; ring
  have hTotal := mul_le_mul_of_nonneg_right (finite_upper N w hw) (sq_nonneg (Real.log (N : ℝ)))
  linarith only [hTotal, hSmall, hMain]

end ChenGapSixUpper
