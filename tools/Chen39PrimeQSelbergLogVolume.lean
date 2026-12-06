import Chen39PrimeQSelbergHarmonic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A sharp finite logarithmic volume bound for the three-divisor moment. -/

namespace Chen39PrimeQSelbergLogVolume

open Finset ArithmeticFunction Chen39PrimeQSelbergHarmonic Chen39PrimeQSelbergFinite MeasureTheory
open scoped BigOperators ArithmeticFunction.zeta Classical
noncomputable section

def weightedMoment (w : ArithmeticFunction ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (w n : ℝ) / n

theorem weightedMoment_mul_zeta (w : ArithmeticFunction ℕ) (N : ℕ) :
    weightedMoment (w*ζ) N =
      ∑ a ∈ Icc 1 N, weightedMoment w (N/a) / (a:ℝ) := by
  unfold weightedMoment
  simp_rw [mul_zeta_apply, Nat.cast_sum, sum_div]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1/x.2,x.2⟩) (fun y => ⟨y.1*y.2,y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    have dn := Nat.dvd_of_mem_divisors hd
    have hdivPos := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hn).1 dn) (Nat.pos_of_mem_divisors hd)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdivPos, (Nat.div_le_self _ _).trans (mem_Icc.mp hn).2⟩,
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_div_iff_mul_le hdivPos).2 ?_⟩⟩
    rw [Nat.mul_div_cancel' dn]
    exact (mem_Icc.mp hn).2
  · rintro ⟨a,d⟩ hy
    obtain ⟨ha,hd⟩ := mem_sigma.mp hy
    have hpos : 0 < a*d := Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hd).1
    have hle := (Nat.le_div_iff_mul_le (mem_Icc.mp ha).1).1 (mem_Icc.mp hd).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, by simpa only [Nat.mul_comm] using hle⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, hpos.ne'⟩⟩
  · rintro ⟨n,d⟩ hx
    change (⟨n/d*d,d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨n,d⟩
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)]
  · rintro ⟨a,d⟩ hy
    change (⟨a*d/d,d⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨a,d⟩
    rw [Nat.mul_div_cancel a (mem_Icc.mp (mem_sigma.mp hy).2).1]
  · rintro ⟨n,d⟩ hx
    change (w d : ℝ)/n = ((w d : ℝ)/d) / ((n/d : ℕ):ℝ)
    rw [div_div, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2)]

private theorem log_weighted_sum {Y : ℝ} (hY : 1 ≤ Y) (k : ℕ) :
    Real.log Y ^ (k+1) / ((k:ℝ)+1) ≤
      ∑ n ∈ Icc 1 ⌊Y⌋₊, Real.log (Y/(n:ℝ)) ^ k / (n:ℝ) := by
  let f : ℝ → ℝ := fun x => (max 0 (Real.log Y - Real.log x))^k/x
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hTop : Y ≤ ((⌊Y⌋₊+1 : ℕ):ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one Y).le
  have hMono (M : ℝ) : AntitoneOn f (Set.Icc 1 M) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
    have hy₀ : 0 < y := zero_lt_one.trans_le hy.1
    have hl : Real.log x ≤ Real.log y := Real.log_le_log hx₀ hxy
    have hp : (max 0 (Real.log Y-Real.log y))^k ≤ (max 0 (Real.log Y-Real.log x))^k :=
      pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left hl _)) k
    exact (div_le_div_of_nonneg_right hp hy₀.le).trans
      (div_le_div_of_nonneg_left (pow_nonneg (le_max_left _ _) _) hx₀ hxy)
  have hCont (M : ℝ) : ContinuousOn f (Set.Icc 1 M) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 M) :=
      Real.continuousOn_log.mono (fun x hx => Set.mem_compl_singleton_iff.mpr
        (zero_lt_one.trans_le (Set.mem_Icc.mp hx).1).ne')
    exact ((continuousOn_const.sup (continuousOn_const.sub hlog)).pow _).div
      continuousOn_id (fun x hx => (zero_lt_one.trans_le (Set.mem_Icc.mp hx).1).ne')
  have hNon (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x :=
    div_nonneg (pow_nonneg (le_max_left _ _) _) hx
  have hInt : Real.log Y ^ (k+1) / ((k:ℝ)+1) = ∫ x in (1:ℝ)..Y, f x := by
    let F : ℝ → ℝ := fun x => -(Real.log Y - Real.log x)^(k+1)/((k:ℝ)+1)
    have hDeriv (x : ℝ) (hx : x ∈ Set.uIcc 1 Y) : HasDerivAt F (f x) x := by
      rw [Set.uIcc_of_le hY] at hx
      have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
      have hlog := Real.log_le_log hx₀ hx.2
      have h := ((((hasDerivAt_const x (Real.log Y)).sub
        (Real.hasDerivAt_log hx₀.ne')).pow (k+1)).neg.div_const ((k:ℝ)+1))
      convert h using 1
      dsimp [f, F]
      rw [max_eq_right (sub_nonneg.mpr hlog), Nat.cast_add, Nat.cast_one]
      have hk : (k:ℝ)+1 ≠ 0 := by positivity
      field_simp [hx₀.ne', hk]
      ring
    have hfi := (hCont Y).intervalIntegrable_of_Icc (μ := volume) hY
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hfi]
    simp [F, neg_div]
  have hIntMono : (∫ x in (1:ℝ)..Y, f x) ≤
      ∫ x in (1:ℝ)..((⌊Y⌋₊+1 : ℕ):ℝ), f x := by
    apply intervalIntegral.integral_mono_interval le_rfl hY hTop
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hNon x (zero_le_one.trans hx.1.le)
    · exact (hCont _).intervalIntegrable_of_Icc (μ := volume) (hY.trans hTop)
  have hSum := (hMono ((⌊Y⌋₊+1 : ℕ):ℝ)).integral_le_sum_Ico
    (a := 1) (b := ⌊Y⌋₊+1) (by omega)
  rw [Ico_add_one_right_eq_Icc] at hSum
  refine hInt.le.trans (hIntMono.trans (hSum.trans_eq ?_))
  apply sum_congr rfl
  intro a ha
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
  have haY : (a:ℝ) ≤ Y :=
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le hYpos.le)
  have hl := Real.log_le_log ha₀ haY
  rw [Real.log_div hYpos.ne' ha₀.ne']
  exact congrArg (fun t : ℝ => t^k / (a:ℝ)) (max_eq_right (sub_nonneg.mpr hl))

private theorem log_le_firstMoment {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log Y ≤ weightedMoment ζ ⌊Y⌋₊ := by
  have hh := log_le_harmonic_floor Y (zero_le_one.trans hY)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  refine hh.trans_eq ?_
  apply sum_congr rfl
  intro n hn
  rw [zeta_apply_ne (Nat.pos_of_ne_zero (by have := (mem_Icc.mp hn).1; omega)).ne']
  simp

private theorem log_square_le_secondMoment {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log Y ^2/2 ≤ weightedMoment (ζ*ζ) ⌊Y⌋₊ := by
  have hsum : Real.log Y ^2/2 ≤ ∑ a ∈ Icc 1 ⌊Y⌋₊, Real.log (Y/(a:ℝ)) / (a:ℝ) := by
    simpa only [Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two, pow_one] using log_weighted_sum hY 1
  apply hsum.trans
  rw [weightedMoment_mul_zeta]
  apply sum_le_sum
  intro a ha
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
  have haY : (a:ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans
    (Nat.floor_le (zero_le_one.trans hY))
  have hYa : 1 ≤ Y/(a:ℝ) := (le_div_iff₀ ha₀).2 (by simpa only [one_mul] using haY)
  have h := log_le_firstMoment hYa
  rw [Nat.floor_div_natCast] at h
  exact div_le_div_of_nonneg_right h ha₀.le

/-- Integration over the three-dimensional logarithmic simplex gives the
sharp finite lower bound, including a noninteger radius. -/
theorem log_cube_le_harmonicMoment {Y : ℝ} (hY : 1 ≤ Y) :
    Real.log Y ^3/6 ≤ harmonicMoment ⌊Y⌋₊ := by
  have hSum : Real.log Y ^3/3 ≤ ∑ a ∈ Icc 1 ⌊Y⌋₊, Real.log (Y/(a:ℝ))^2 / (a:ℝ) := by
    have h := log_weighted_sum hY 2
    norm_num at h
    exact h
  have h := div_le_div_of_nonneg_right hSum (by norm_num : (0:ℝ) ≤ 2)
  calc
    Real.log Y ^3/6 = (Real.log Y ^3/3)/2 := by ring
    _ ≤ (∑ a ∈ Icc 1 ⌊Y⌋₊, Real.log (Y/(a:ℝ))^2 / (a:ℝ))/2 := h
    _ = ∑ a ∈ Icc 1 ⌊Y⌋₊, (Real.log (Y/(a:ℝ))^2/2) / (a:ℝ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro a _
      ring
    _ ≤ harmonicMoment ⌊Y⌋₊ := by
      change _ ≤ weightedMoment ((ζ*ζ)*ζ) ⌊Y⌋₊
      rw [weightedMoment_mul_zeta]
      apply sum_le_sum
      intro a ha
      have ha₀ : (0:ℝ) < a := by exact_mod_cast (mem_Icc.mp ha).1
      have haY : (a:ℝ) ≤ Y := (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans
        (Nat.floor_le (zero_le_one.trans hY))
      have hYa : 1 ≤ Y/(a:ℝ) := (le_div_iff₀ ha₀).2 (by simpa only [one_mul] using haY)
      have hh := log_square_le_secondMoment hYa
      rw [Nat.floor_div_natCast] at hh
      exact div_le_div_of_nonneg_right hh ha₀.le

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- The logarithmic-simplex lower bound at the real finite radius. The
largest prime used in its proof is at most `floor Y`. -/
theorem probability_ge_log_cube (s : BoundingSieve) {Z : ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hZY : Z ≤ ⌊Y⌋₊)
    (hhigh : ∀ p : ℕ, p.Prime → Z < p → p ≤ ⌊Y⌋₊ →
      p ∈ s.prodPrimes.primeFactors ∧ (3 : ℝ)/p ≤ odds (fun p => s.nu p) p) :
    euler s.prodPrimes.primeFactors (fun p => s.nu p) * (Real.log Y ^3/6) *
        (lowEuler Z)^3 / Real.exp (22/(Z:ℝ)) ≤
      probability s.prodPrimes.primeFactors (fun p => s.nu p)
        (fun A => (∏ p ∈ A, p) ≤ ⌊Y⌋₊) := by
  have hV : 0 ≤ euler s.prodPrimes.primeFactors (fun p => s.nu p) :=
    prod_nonneg fun p hp => (sub_pos.mpr (sieve_prime_lt_one s p hp)).le
  refine (div_le_div_of_nonneg_right ?_ (Real.exp_nonneg _)).trans
    (probability_ge_harmonic s hZ hZY hhigh)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_cube_le_harmonicMoment hY) hV)
    (pow_nonneg (lowEuler_pos Z).le _)

/-- An exact finite upper sieve when every prime within the Selberg radius
above the low cutoff has all three distinct available roots. Its remainder
is directly compatible with a divisor-weighted distribution bound. -/
theorem siftedSum_le_narrow_three_color (s : BoundingSieve) {Z : ℕ} {Y : ℝ}
    (hY : 1 < Y) (hZ : 7 ≤ Z) (hZY : Z ≤ ⌊Y⌋₊) (hX : 0 ≤ s.totalMass)
    (hhigh : ∀ p : ℕ, p.Prime → Z < p → p ≤ ⌊Y⌋₊ →
      p ∈ s.prodPrimes.primeFactors ∧ s.nu p = 3/((p:ℝ)-1)) :
    s.siftedSum ≤ s.totalMass * Real.exp (22/(Z:ℝ)) /
        ((Real.log Y ^3/6) * (lowEuler Z)^3) +
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ ⌊Y⌋₊^2),
        (3:ℝ)^cardDistinctFactors m * |s.rem m| := by
  have hZ₁ : 1 ≤ Z := le_trans (by decide) hZ
  have hg : ∀ p : ℕ, p.Prime → Z < p → p ≤ ⌊Y⌋₊ →
      p ∈ s.prodPrimes.primeFactors ∧ (3 : ℝ)/p ≤ odds (fun p => s.nu p) p := by
    intro p hp hZp hpr
    obtain ⟨hmem,hval⟩ := hhigh p hp hZp hpr
    refine ⟨hmem,?_⟩
    have hp7 : (7 : ℝ) < p := by exact_mod_cast (hZ.trans_lt hZp)
    have hden : 0 < (p:ℝ)-1 := by linarith
    have hden' : 0 < (p:ℝ)-4 := by linarith
    have he : odds (fun p => s.nu p) p = 3/((p:ℝ)-4) := by
      have hh : 1 - 3/((p:ℝ)-1) = ((p:ℝ)-4)/((p:ℝ)-1) := by
        field_simp [hden.ne']
        ring
      dsimp [odds]
      rw [hval, hh]
      field_simp [hden.ne', hden'.ne']
    rw [he]
    apply div_le_div_of_nonneg_left (by norm_num) hden'
    linarith
  let V := euler s.prodPrimes.primeFactors (fun p => s.nu p)
  let M := (Real.log Y ^3/6) * (lowEuler Z)^3
  let E := Real.exp (22/(Z:ℝ))
  have hV : 0 < V := prod_pos fun p hp => sub_pos.mpr (sieve_prime_lt_one s p hp)
  have hM : 0 < M := by
    have := Real.log_pos hY
    have := lowEuler_pos Z
    dsimp [M]
    positivity
  have hE : 0 < E := Real.exp_pos _
  have hc : 0 < V*M/E := div_pos (mul_pos hV hM) hE
  have hprob : V*M/E ≤ probability s.prodPrimes.primeFactors (fun p => s.nu p)
      (fun A => (∏ p ∈ A, p) ≤ ⌊Y⌋₊) := by
    simpa only [V,M,E,mul_assoc] using probability_ge_log_cube s hY.le hZ₁ hZY hg
  have hr := hZ₁.trans hZY
  refine (siftedSum_le_of_probability s hr hX hc hprob).trans ?_
  apply add_le_add _ (errSum_le_weighted s hr)
  change s.totalMass * V / (V*M/E) ≤ s.totalMass * E / M
  apply le_of_eq
  field_simp [hV.ne', hM.ne', hE.ne']

#print axioms log_cube_le_harmonicMoment
#print axioms siftedSum_le_narrow_three_color

end
end Chen39PrimeQSelbergLogVolume
