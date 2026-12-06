import Chen39UniformShiftOverlap

/-! Four-prime repeat hits for the B branch of 39ed. Reusing the four-root
sieve in the coordinate \(b=5v-2\) requires omitting only the prime five. -/

namespace Chen39FastBPrimeOverlap

open Finset Filter
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open ChenTripleBrunOverlap ChenCommonRoughLeft Chen39UniformShiftOverlap
open scoped Classical Topology

open private ChenTripleBrunOverlap.primes_eq from ChenTripleBrunOverlap
open private Chen39UniformShiftOverlap.four_roots_of_dvd from Chen39UniformShiftOverlap
open private Chen39UniformShiftOverlap.four_roots_local from Chen39UniformShiftOverlap

noncomputable section

/-- The left prime \(b\) and its forced-five cofactor \((b+2)/5\) are prime. -/
def primeCofactor (b : ℕ) : Prop :=
  b.Prime ∧ ∃ v : ℕ, v.Prime ∧ b + 2 = 5 * v

theorem primeCofactor_iff {b : ℕ} :
    primeCofactor b ↔ b.Prime ∧ ∃ v : ℕ, v.Prime ∧ b = 5 * v - 2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hb, v, hv, hvEq⟩
    exact ⟨hb, v, hv, by omega⟩
  · rintro ⟨hb, v, hv, hvEq⟩
    have := hv.two_le
    exact ⟨hb, v, hv, by omega⟩

/-- Both \(b\) and \(b+\Delta\) satisfy the B-branch prime condition.
The common counting interval is \(N<b\le 2N\). -/
def primeOverlap (N delta : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter fun b => primeCofactor b ∧ primeCofactor (b + delta)

/-- The usual four roots for \(b,b+2,b+\Delta,b+\Delta+2\), with no
constraint at five, since the latter cofactor forms come with a factor five. -/
def skipFiveRoots (delta p : ℕ) : Finset (ZMod p) :=
  if p = 5 then ∅ else fourRoots delta p

theorem skipFive_local {delta : ℕ} (h6 : 6 ∣ delta) (p : ℕ) (hp : p.Prime) :
    (skipFiveRoots delta p).card ≤ 4 ∧ localMass (skipFiveRoots delta) p ≤ 4 / 5 := by
  by_cases h : p = 5
  · constructor
    · simp [skipFiveRoots, h]
    · norm_num [localMass, skipFiveRoots, h]
  · simpa only [localMass, skipFiveRoots, ite_eq_right h] using
      Chen39UniformShiftOverlap.four_roots_local h6 p hp

/-- If five divides the shift, its old local density was exactly \(3/5\). -/
theorem density_skipFive_eq {delta : ℕ} (h5 : 5 ∣ delta) (z : ℕ) :
    density (skipFiveRoots delta) z =
      (if 5 ≤ z then (5 : ℝ) / 3 else 1) * density (fourRoots delta) z := by
  have hCard : (fourRoots delta 5).card = 2 := by
    rw [Chen39UniformShiftOverlap.four_roots_of_dvd h5]
    decide
  have hLocal (p : ℕ) :
      1 - localMass (skipFiveRoots delta) p =
        (if p = 5 then (5 : ℝ) / 3 else 1) * (1 - localMass (fourRoots delta) p) := by
    by_cases h : p = 5
    · subst p
      norm_num [localMass, skipFiveRoots, hCard]
    · simp only [localMass, skipFiveRoots, ite_eq_right h, one_mul]
  have hmem : 5 ∈ z.primesLE ↔ 5 ≤ z := by
    simp [Nat.mem_primesLE, show Nat.Prime 5 by decide]
  unfold density
  rw [Finset.prod_congr rfl (fun p _ => hLocal p), Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' z.primesLE 5 (fun _ => (5 : ℝ) / 3)]
  simp only [hmem]

theorem density_skipFive_le {delta : ℕ} (h30 : 30 ∣ delta) (z : ℕ) :
    density (skipFiveRoots delta) z ≤ (5 : ℝ) / 3 * density (fourRoots delta) z := by
  rw [density_skipFive_eq (dvd_trans (by decide : 5 ∣ 30) h30)]
  have hNonneg : 0 ≤ density (fourRoots delta) z := by
    unfold density
    apply Finset.prod_nonneg
    intro p hp
    have h := (Chen39UniformShiftOverlap.four_roots_local (dvd_trans (by decide : 6 ∣ 30) h30)
      p (Nat.prime_of_mem_primesLE hp)).2
    linarith
  apply mul_le_mul_of_nonneg_right _ hNonneg
  split <;> norm_num

private theorem prime_not_dvd_of_lt {p b : ℕ} (hp : p.Prime) (hb : b.Prime)
    (hlt : p < b) : ¬ p ∣ b :=
  fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hb).mp h)

theorem primeOverlap_subset_sifted {N z delta : ℕ} (hSmall : 5 * z ≤ N) :
    primeOverlap N delta ⊆ sifted (skipFiveRoots delta) z N (2 * N) := by
  intro b hb
  obtain ⟨hI, ⟨hbP, v, hvP, hvEq⟩, ⟨hbDP, w, hwP, hwEq⟩⟩ := mem_filter.mp hb
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.le, hhi⟩, ?_⟩
  intro p hp hHit
  rw [ChenTripleBrunOverlap.primes_eq] at hp
  obtain ⟨hpz, hpP⟩ := Nat.mem_primesLE.mp hp
  by_cases hp5 : p = 5
  · simp [skipFiveRoots, hp5] at hHit
  have hpNotFive : ¬ p ∣ 5 :=
    fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hpP (by decide : Nat.Prime 5)).mp h)
  have h0 : ¬ p ∣ b := prime_not_dvd_of_lt hpP hbP (by omega)
  have hd : ¬ p ∣ b + delta := prime_not_dvd_of_lt hpP hbDP (by omega)
  have h2 : ¬ p ∣ b + 2 := by
    rw [hvEq, hpP.dvd_mul]
    exact not_or.mpr ⟨hpNotFive, prime_not_dvd_of_lt hpP hvP (by omega)⟩
  have hd2 : ¬ p ∣ b + delta + 2 := by
    rw [hwEq, hpP.dvd_mul]
    exact not_or.mpr ⟨hpNotFive, prime_not_dvd_of_lt hpP hwP (by omega)⟩
  simp only [skipFiveRoots, ite_eq_right hp5, fourRoots, tripleRoots, mem_insert, mem_singleton] at hHit
  rcases hHit with h | h | h | h
  · apply hd2 ((ZMod.natCast_eq_zero_iff (b + delta + 2) p).1 ?_)
    push_cast at h ⊢
    linear_combination h
  · exact h0 ((ZMod.natCast_eq_zero_iff b p).1 h)
  · apply h2 ((ZMod.natCast_eq_zero_iff (b + 2) p).1 ?_)
    push_cast
    linear_combination h
  · apply hd ((ZMod.natCast_eq_zero_iff (b + delta) p).1 ?_)
    push_cast
    linear_combination h

theorem primeOverlap_card_le {N z delta : ℕ} (hz : 2 ≤ z) (hSmall : 5 * z ≤ N)
    (h6 : 6 ∣ delta) :
    ((primeOverlap N delta).card : ℝ) ≤
      4 * ((N : ℝ) + 1) * density (skipFiveRoots delta) z + (z : ℝ) ^ 2080 := by
  refine (Nat.cast_le.mpr (card_le_card (primeOverlap_subset_sifted hSmall))).trans ?_
  simpa only [show 2 * N - N + 1 = N + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    ChenTripleBrunOverlap.primes_eq, density, ← pow_mul,
    show 8 * (128 + 2) * 2 = 2080 by decide] using
    interval_upper (skipFiveRoots delta) hz (lo := N) (hi := 2 * N) (by omega)
      (skipFive_local h6)

/-- One bound and scale threshold for all positive shifts \(\Delta\le3N\)
with \(30\mid\Delta\), on a common left block. -/
theorem eventually_card_primeOverlap_le_log_four :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ delta : ℕ,
      0 < delta → 30 ∣ delta → delta ≤ 3 * N →
      ((primeOverlap N delta).card : ℝ) ≤
        C * (N : ℝ) * logLogScale N ^ 2 / Real.log (N : ℝ) ^ 4 := by
  obtain ⟨B, hB, hDensity⟩ := four_density_uniform
  let β : ℝ := 1 / 131072
  have hβ : 0 < β := by norm_num [β]
  refine ⟨8 * ((5 : ℝ) / 3 * B) / β^4 + 1, by positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogGrow := Real.tendsto_log_atTop.comp hCast
  have hPowerGrow := (tendsto_rpow_atTop hβ).comp hCast
  have hSmallLog := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1/2 by norm_num)).bound
    (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (90 : ℕ), hLogGrow.eventually_ge_atTop 1,
    hPowerGrow.eventually_ge_atTop 5, hCast.eventually hSmallLog]
    with N hN hLog₁ hPower hErrLog delta hDelta h30 hDeltaN
  let z := ⌊(N : ℝ) ^ β⌋₊
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  change 5 ≤ (N : ℝ) ^ β at hPower
  have hz₅ : 5 ≤ z := Nat.le_floor (by simpa using hPower)
  have hzR : (z : ℝ) ≤ (N : ℝ) ^ β := Nat.floor_le (by positivity)
  have hzSq : (z : ℝ)^2 ≤ N := by
    calc
      _ ≤ ((N : ℝ) ^ β)^2 := pow_le_pow_left₀ (Nat.cast_nonneg z) hzR _
      _ ≤ (N : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_mul_natCast hN₀.le]
        exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [β])
      _ = N := Real.rpow_one _
  have hzN : 5 * z ≤ N := by
    have hzSqN : z^2 ≤ N := by exact_mod_cast hzSq
    exact (Nat.mul_le_mul_right z hz₅).trans (by simpa only [pow_two] using hzSqN)
  have hLogZ : β * Real.log (N : ℝ) ≤ Real.log ((z : ℝ) + 1) := by
    rw [← Real.log_rpow hN₀]
    exact Real.log_le_log (Real.rpow_pos_of_pos hN₀ _) (Nat.lt_floor_add_one _).le
  change 1 ≤ Real.log (N : ℝ) at hLog₁
  have hLog : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLog₁
  have hScale : 1 ≤ logLogScale N ^ 2 := by
    nlinarith only [one_le_logLogScale N, sq_nonneg (logLogScale N - 1)]
  change ‖Real.log (N : ℝ) ^ (4 : ℝ)‖ ≤ (1 : ℝ) * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hErrLog
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hLog.le 4), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _)] at hErrLog
  have hErr : (z : ℝ)^2080 ≤ (N : ℝ) * logLogScale N ^ 2 / Real.log (N : ℝ)^4 := by
    have hRoot : (z : ℝ)^2080 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg z) hzR _).trans ?_
      rw [← Real.rpow_mul_natCast hN₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [β])
    apply (le_div_iff₀ (pow_pos hLog 4)).2
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hRoot hErrLog (by positivity) (by positivity)
      _ = N := by rw [← Real.rpow_add hN₀]; norm_num
      _ ≤ _ := le_mul_of_one_le_right hN₀.le hScale
  have h6 : 6 ∣ delta := dvd_trans (by decide : 6 ∣ 30) h30
  have hd : density (skipFiveRoots delta) z ≤
      ((5 : ℝ) / 3 * B) * logLogScale N ^ 2 / (β * Real.log (N : ℝ)) ^ 4 := by
    calc
      _ ≤ (5 : ℝ) / 3 * density (fourRoots delta) z := density_skipFive_le h30 z
      _ ≤ (5 : ℝ) / 3 * (B * logLogScale N ^ 2 / Real.log ((z : ℝ) + 1)^4) :=
        mul_le_mul_of_nonneg_left (hDensity N delta z hN hLog₁ hDelta h6 hDeltaN (by omega))
          (by norm_num)
      _ = ((5 : ℝ) / 3 * B) * logLogScale N ^ 2 / Real.log ((z : ℝ) + 1)^4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hβ hLog) 4)
        (pow_le_pow_left₀ (mul_pos hβ hLog).le hLogZ 4)
  have hd₀ : 0 ≤ density (skipFiveRoots delta) z := by
    unfold density
    apply Finset.prod_nonneg
    intro p hp
    have h := (skipFive_local h6 p (Nat.prime_of_mem_primesLE hp)).2
    linarith
  have hSize : 4 * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) := by linarith
  calc
    _ ≤ 4 * ((N : ℝ) + 1) * density (skipFiveRoots delta) z + (z : ℝ)^2080 :=
      primeOverlap_card_le (by omega) hzN h6
    _ ≤ 8 * (N : ℝ) * (((5 : ℝ) / 3 * B) * logLogScale N ^ 2 /
          (β * Real.log (N : ℝ)) ^ 4) +
          (N : ℝ) * logLogScale N ^ 2 / Real.log (N : ℝ)^4 :=
      add_le_add (mul_le_mul hSize hd hd₀ (by positivity)) hErr
    _ = _ := by field_simp [hβ.ne', hLog.ne']

/-- The common left window is imposed on the smaller left endpoint \(n-r\).
The membership hypotheses can be supplied by any subsets of the two rows. -/
theorem card_inter_le_primeOverlap {N q r : ℕ} {A B : Finset ℕ}
    (hqr : q ≤ r) (hA : ∀ n ∈ A, primeCofactor (n - q))
    (hB : ∀ n ∈ B, n - r ∈ Ioc N (2 * N) ∧ primeCofactor (n - r)) :
    (A ∩ B).card ≤ (primeOverlap N (r - q)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n - r)
  · intro n hn
    obtain ⟨hnA, hnB⟩ := mem_inter.mp hn
    obtain ⟨hI, hP⟩ := hB n hnB
    have hLo := (mem_Ioc.mp hI).1
    exact mem_filter.mpr ⟨hI, hP, by
      rw [show n - r + (r - q) = n - q by omega]
      exact hA n hnA⟩
  · intro n hn m hm hEq
    have hnLo := (mem_Ioc.mp (hB n (mem_inter.mp hn).2).1).1
    have hmLo := (mem_Ioc.mp (hB m (mem_inter.mp hm).2).1).1
    change n - r = m - r at hEq
    omega

/-- The uniform estimate in the form used by a two-row second moment. -/
theorem eventually_card_inter_le_log_four :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (q r : ℕ) (A B : Finset ℕ),
      q < r → 30 ∣ r - q → r - q ≤ 3 * N →
      (∀ n ∈ A, primeCofactor (n - q)) →
      (∀ n ∈ B, n - r ∈ Ioc N (2 * N) ∧ primeCofactor (n - r)) →
      ((A ∩ B).card : ℝ) ≤ C * (N : ℝ) * logLogScale N ^ 2 / Real.log (N : ℝ)^4 := by
  obtain ⟨C, hC, hBound⟩ := eventually_card_primeOverlap_le_log_four
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBound] with N hN q r A B hqr h30 hDelta hA hB
  exact (Nat.cast_le.mpr (card_inter_le_primeOverlap hqr.le hA hB)).trans
    (hN (r - q) (by omega) h30 hDelta)

#print axioms density_skipFive_eq
#print axioms primeOverlap_card_le
#print axioms eventually_card_primeOverlap_le_log_four
#print axioms eventually_card_inter_le_log_four

end
end Chen39FastBPrimeOverlap

