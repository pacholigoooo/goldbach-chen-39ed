import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# Mass of the genuine Chen weight in a dyadic block
-/

namespace Chen39NextPositive

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open scoped Classical Topology

noncomputable def scaleLog (N : ℕ) : ℝ := 1 + Real.log (((3 * N : ℕ) : ℝ) + 1)

theorem scale_log_pos (N : ℕ) : 0 < scaleLog N := by
  unfold scaleLog
  have h := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (3 * N)))
  linarith

theorem scale_log_ge_block_log (N : ℕ) : Real.log ((3 * N : ℕ) : ℝ) ≤ scaleLog N := by
  by_cases hN : N = 0
  · simp [hN, scaleLog]
  have hPos : 0 < ((3 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := Real.log_le_log hPos (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 1 by linarith)
  unfold scaleLog
  linarith

theorem eventually_scale_log_pow_le (k : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, scaleLog N ^ k ≤ c * (N : ℝ) ^ ε := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound
    (show 0 < c / (4 : ℝ) ^ k by positivity)
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hSmallN hLogN hN
  change 1 ≤ Real.log (N : ℝ) at hLogN
  change ‖Real.log (N : ℝ) ^ (k : ℝ)‖ ≤ c / (4 : ℝ) ^ k * ‖(N : ℝ) ^ ε‖ at hSmallN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLogN) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmallN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hArg : ((3 * N : ℕ) : ℝ) + 1 ≤ 4 * (N : ℝ) := by push_cast; linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hNPos.ne'] at hLogLe
  have hLog₄ : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hDen : scaleLog N ≤ 4 * Real.log (N : ℝ) := by
    unfold scaleLog
    linarith only [hLogLe, hLog₄, hLogN]
  calc
    _ ≤ (4 * Real.log (N : ℝ)) ^ k := pow_le_pow_left₀ (scale_log_pos N).le hDen _
    _ = (4 : ℝ) ^ k * Real.log (N : ℝ) ^ k := mul_pow ..
    _ ≤ (4 : ℝ) ^ k * (c / (4 : ℝ) ^ k * (N : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hSmallN (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]

private def twinRoots (p : ℕ) : Finset (ZMod p) := {0, -2}

private theorem twin_roots_card_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (twinRoots p).card = 2 := by
  have hNe : (0 : ZMod p) ≠ -2 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      linear_combination h
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  rw [twinRoots, card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton]

private theorem twin_roots_admissible (p : ℕ) (hp : p.Prime) :
    (twinRoots p).card ≤ 4 ∧ localMass twinRoots p ≤ 4 / 5 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  have hCard := twin_roots_card_two hp h₂
  rw [localMass, hCard]
  have h₃ : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
  refine ⟨by decide, (div_le_iff₀ (show (0 : ℝ) < p by linarith)).mpr ?_⟩
  push_cast
  linarith

private theorem twin_factor_le (p : ℕ) (hp : p.Prime) :
    (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ if p = 2 then 2 else 1 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  rw [ite_eq_right h₂, localMass, twin_roots_card_two hp h₂]
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hPos : 0 < (p : ℝ) := by linarith
  have hM : 0 < (p : ℝ) - 1 := by linarith
  have hEq : (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 =
      1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hPos.ne', hM.ne']
    ring
  change (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ 1
  rw [hEq]
  have := one_div_nonneg.mpr (sq_nonneg ((p : ℝ) - 1))
  linarith

private theorem twin_density_le (w : ℕ) (hw : 2 ≤ w) :
    density twinRoots w ≤ 2 / (Real.log ((w : ℝ) + 1)) ^ 2 := by
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  have hProdLe := prod_le_prod₀ (s := w.primesLE)
    (f := fun p => (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2)
    (g := fun p => if p = 2 then 2 else 1) (fun p hp =>
      mul_nonneg (by linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]) (sq_nonneg _))
    (fun p hp => twin_factor_le p (Nat.prime_of_mem_primesLE hp))
  have hTwoProd : (∏ p ∈ w.primesLE, (if p = 2 then (2 : ℝ) else 1)) = 2 := by
    classical
    rw [← insert_erase hTwo, prod_insert (notMem_erase _ _), ite_eq_left rfl]
    have hRest : (∏ p ∈ w.primesLE.erase 2, (if p = 2 then (2 : ℝ) else 1)) = 1 :=
      prod_eq_one fun p hp => ite_eq_right (mem_erase.mp hp).1
    simp [hRest]
  rw [prod_mul_distrib, Finset.prod_pow, hTwoProd] at hProdLe
  change density twinRoots w * primeProduct w.primesLE ^ 2 ≤ 2 at hProdLe
  have hLog : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hDen : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  apply (le_div_iff₀ (sq_pos_of_pos hLog)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 2) hDen).trans hProdLe

private theorem primes_eq (w : ℕ) : FareyBrun.primes w = w.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem clean_pair_card_le (N w : ℕ) (hw : 2 ≤ w) :
    (((Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))).card : ℝ) ≤
      4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 := by
  have hs : (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2)) ⊆
      sifted twinRoots w N (2 * N) := by
    intro n hn
    obtain ⟨hn, hN, hN₂⟩ := mem_filter.mp hn
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo.le, hHi⟩, ?_⟩
    intro p hp hBad
    rw [primes_eq] at hp
    simp only [twinRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with h | h
    · exact hN p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
    · have h' : ((n + 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
      exact hN₂ p hp ((ZMod.natCast_eq_zero_iff _ p).mp h')
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simpa only [show 2 * N - N + 1 = N + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    primes_eq, density] using
    (interval_upper twinRoots hw (lo := N) (hi := 2 * N) (by omega) twin_roots_admissible)

private theorem scale_log_le_twice_long_log {N : ℕ} (hL : 1 ≤ Real.log ((3 * N : ℕ) : ℝ)) :
    scaleLog N ≤ 2 * Real.log (((3 * N : ℕ) : ℝ) + 3) := by
  have hB : 0 < ((3 * N : ℕ) : ℝ) := by
    by_contra! hz
    have h := (Nat.cast_nonneg (α := ℝ) (3 * N)).antisymm hz
    rw [← h, Real.log_zero] at hL
    norm_num at hL
  have hLong := Real.log_le_log hB
    (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  have hShift := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity)
    (show ((3 * N : ℕ) : ℝ) + 1 ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  unfold scaleLog
  linarith

/-- The genuine Chen weight keeps only two rough linear forms. Its total mass
in the original block has one full logarithm in the denominator. -/
theorem genuine_block_mass {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * N) 131072 →
      ρ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ C * (N : ℝ) / scaleLog N := by
  let C : ℝ := 64 / ρ ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hLogN hPower w hw hCut hRough
  change 1 ≤ Real.log (N : ℝ) at hLogN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hD := scale_log_pos N
  have hBLog : 1 ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    hLogN.trans (Real.log_le_log hNPos (Nat.cast_le.mpr (by omega)))
  have hCutR : (w : ℝ) ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) / scaleLog N ^ 2 := by
    have hBase : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hBasePos := zero_lt_one.trans_le hBase
    have hError₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hCutR _).trans ?_
      rw [← Real.rpow_mul_natCast hBasePos.le]
      exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
    have hError₂ : ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hNPos.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa using h
    refine (hError₁.trans hError₂).trans ((le_div_iff₀ (sq_pos_of_pos hD)).mpr ?_)
    calc
      _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hPower (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hNPos]; norm_num
  have hShortLog : (ρ / 2) * scaleLog N ≤ Real.log ((w : ℝ) + 1) := by
    have hL : Real.log (w : ℝ) ≤ Real.log ((w : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) (by linarith)
    have hRough' := hRough.trans hL
    have h := mul_le_mul_of_nonneg_left (scale_log_le_twice_long_log hBLog) (half_pos hρ).le
    linarith only [hRough', h]
  have hDensity : density twinRoots w ≤ 2 / ((ρ / 2) * scaleLog N) ^ 2 := by
    refine (twin_density_le w hw).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by positivity))
      (pow_le_pow_left₀ (by positivity) hShortLog _)
  let A := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))
  have hDensityNonneg : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  have hCard : (A.card : ℝ) ≤ C * (N : ℝ) / scaleLog N ^ 2 := by
    have hSize : 4 * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) := by linarith
    calc
      _ ≤ 4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 :=
        clean_pair_card_le N w hw
      _ ≤ 8 * (N : ℝ) * (2 / ((ρ / 2) * scaleLog N) ^ 2) + (N : ℝ) / scaleLog N ^ 2 :=
        add_le_add (mul_le_mul hSize hDensity hDensityNonneg (by positivity)) hErr
      _ = _ := by
        dsimp [C]
        field_simp [hρ.ne', hD.ne']
        ring
  have hLogB : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hWeight : (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := by
    have hEq : (∑ n ∈ A, genuine (3 * N) w n) = ∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n := by
      apply sum_subset (filter_subset ..)
      intro n hn hn'
      by_contra hNonzero
      have hs := genuine_support hNonzero
      exact hn' (mem_filter.mpr ⟨hn, hs.2.2⟩)
    rw [← hEq]
    calc
      _ ≤ ∑ _n ∈ A, Real.log ((3 * N : ℕ) : ℝ) := sum_le_sum fun n _ => (genuine_bounds hLogB w n).2
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := hWeight
    _ ≤ scaleLog N * (C * (N : ℝ) / scaleLog N ^ 2) :=
      mul_le_mul (scale_log_ge_block_log N) hCard (by positivity) hD.le
    _ = _ := by field_simp [hD.ne']

#print axioms genuine_block_mass

end Chen39NextPositive
