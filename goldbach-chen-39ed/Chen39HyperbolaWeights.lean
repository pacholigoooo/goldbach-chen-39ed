import GapSixNecessary

/-! An asymmetric hyperbola expansion for the two shifts in 39ed.
The smaller factor carries a prime condition and the larger one carries
the von Mangoldt weight. This keeps prime squares among the genuine cases. -/

namespace Chen39HyperbolaWeights

open ArithmeticFunction Finset Sol39Chen
open scoped Classical
noncomputable section

def primeLog (t : ℕ) : ℝ := if t.Prime then vonMangoldt t else 0

def powerError (t : ℕ) : ℝ := if t.Prime then 0 else vonMangoldt t

def smallFactors (t : ℕ) : Finset ℕ :=
  t.divisors.filter fun a => a.Prime ∧ a ≤ t / a

def hyperbola (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  f t * Real.log t + ∑ a ∈ smallFactors t, vonMangoldt a * f (t / a)

private theorem primeLog_nonneg (t : ℕ) : 0 ≤ primeLog t := by
  by_cases h : t.Prime <;> simp [primeLog, h, vonMangoldt_nonneg]

private theorem powerError_nonneg (t : ℕ) : 0 ≤ powerError t := by
  by_cases h : t.Prime <;> simp [powerError, h, vonMangoldt_nonneg]

private theorem mangoldt_split (t : ℕ) : vonMangoldt t = primeLog t + powerError t := by
  by_cases h : t.Prime <;> simp [primeLog, powerError, h]

private theorem hyperbola_nonneg {f : ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) (t : ℕ) :
    0 ≤ hyperbola f t :=
  add_nonneg (mul_nonneg (hf _) (Real.log_natCast_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (hf _))

private theorem hyperbola_split (t : ℕ) :
    hyperbola vonMangoldt t = hyperbola primeLog t + hyperbola powerError t := by
  unfold hyperbola
  rw [mangoldt_split t, add_mul]
  simp_rw [show (fun a : ℕ => vonMangoldt a * vonMangoldt (t / a)) =
      (fun a => vonMangoldt a * primeLog (t / a) + vonMangoldt a * powerError (t / a)) from
    funext fun a => by rw [← mul_add, ← mangoldt_split], sum_add_distrib]
  ring

private theorem smallFactors_bound {t B : ℕ} (ht : t ≤ B) :
    smallFactors t ⊆ Icc 1 B.sqrt := by
  intro a ha
  obtain ⟨hd, hpr, hsmall⟩ := mem_filter.mp ha
  have hdvd := (Nat.mem_divisors.mp hd).1
  refine mem_Icc.mpr ⟨hpr.pos, Nat.le_sqrt.mpr ?_⟩
  calc
    a * a ≤ a * (t / a) := Nat.mul_le_mul_left _ hsmall
    _ = t := Nat.mul_div_cancel' hdvd
    _ ≤ B := ht

private theorem factors_length_two {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a * b).primeFactorsList.length = 2 := by
  simpa only [cardFactors_apply] using ha.mul_isAlmostPrime_two hb |>.2

private theorem primeLog_pos_iff {t : ℕ} : 0 < primeLog t ↔ t.Prime := by
  by_cases ht : t.Prime
  · simp [primeLog, ht, vonMangoldt_apply_prime ht, Real.log_pos (Nat.one_lt_cast.mpr ht.one_lt)]
  · simp [primeLog, ht]

private theorem small_factor_if_two {t : ℕ} (ht : 1 < t) (hnot : ¬t.Prime)
    (hcount : t.primeFactorsList.length ≤ 2) :
    ∃ a ∈ smallFactors t, (t / a).Prime := by
  let a := t.minFac
  let b := t / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hdvd : a ∣ t := Nat.minFac_dvd _
  have hab : a * b = t := Nat.mul_div_cancel' hdvd
  have hb : b ≠ 0 := by intro h; simp [h] at hab; omega
  have hb₁ : b ≠ 1 := by intro h; apply hnot; simpa [← hab, h] using ha
  have hmul := cardFactors_mul ha.ne_zero hb
  rw [hab, cardFactors_apply_prime ha] at hmul
  have hb0 := cardFactors_pos_iff_one_lt.mpr (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hb, hb₁⟩)
  change cardFactors t ≤ 2 at hcount
  have hbp : b.Prime := cardFactors_eq_one_iff_prime.mp (by omega)
  refine ⟨a, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, ha, ?_⟩, hbp⟩
  exact Nat.minFac_le_of_dvd hbp.two_le ⟨a, hab.symm.trans (Nat.mul_comm a b)⟩

/-- The all-prime version detects exactly one or two factors, counted with multiplicity. -/
theorem exact_hyperbola_pos_iff {t : ℕ} (ht : 1 < t) :
    0 < hyperbola primeLog t ↔ t.primeFactorsList.length ≤ 2 := by
  constructor
  · contrapose!
    intro h
    have hnot : ¬t.Prime := fun hp => by simp [Nat.primeFactorsList_prime hp] at h
    have hzero (a : ℕ) (ha : a ∈ smallFactors t) : ¬(t / a).Prime := by
      obtain ⟨hd, hap, _⟩ := mem_filter.mp ha
      intro hbp
      have heq := factors_length_two hap hbp
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at heq
      omega
    unfold hyperbola
    rw [sum_eq_zero (fun a ha => by simp [primeLog, hzero a ha])]
    simp [primeLog, hnot]
  · intro h
    by_cases hp : t.Prime
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (primeLog_pos_iff.mpr hp) (Real.log_pos (Nat.one_lt_cast.mpr ht)))
        (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg (primeLog_nonneg _))
    · obtain ⟨a, ha, hb⟩ := small_factor_if_two ht hp h
      have hap := (mem_filter.mp ha).2.1
      have hpos : 0 < vonMangoldt a * primeLog (t / a) :=
        mul_pos (vonMangoldt_pos_iff.mpr hap.isPrimePow) (primeLog_pos_iff.mpr hb)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (primeLog_nonneg _) (Real.log_natCast_nonneg _))
        (hpos.trans_le (single_le_sum (fun i _ =>
          mul_nonneg (vonMangoldt_nonneg (n := i)) (primeLog_nonneg (t / i))) ha))

private theorem log_le_of_nat {t B : ℕ} (ht : t ≤ B) : Real.log t ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simpa using Real.log_natCast_nonneg B
  · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr ht)

theorem hyperbola_le {t B : ℕ} (ht : t ≤ B) :
    hyperbola vonMangoldt t ≤ 2 * (Real.log B) ^ 2 := by
  let L := Real.log B
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have htL : Real.log t ≤ L := log_le_of_nat ht
  have hsum : ∑ a ∈ smallFactors t, vonMangoldt a ≤ L := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => vonMangoldt_nonneg))
    exact (vonMangoldt_sum (n := t)).le.trans htL
  have hsum' : ∑ a ∈ smallFactors t, vonMangoldt a * vonMangoldt (t / a) ≤ L * L := calc
    _ ≤ ∑ a ∈ smallFactors t, vonMangoldt a * L := sum_le_sum (fun a _ =>
      mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
        (log_le_of_nat ((Nat.div_le_self t a).trans ht))) vonMangoldt_nonneg)
    _ = (∑ a ∈ smallFactors t, vonMangoldt a) * L := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hL
  have hfirst := mul_le_mul (vonMangoldt_le_log.trans htL) htL (Real.log_natCast_nonneg t) hL
  unfold hyperbola
  change _ ≤ 2 * L ^ 2
  linarith only [hfirst, hsum', sq L]

private theorem chebyshev_error :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, ∑ i ∈ Ioc 0 B, powerError i ≤ C * Real.sqrt B := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), fun B => ?_⟩
  calc
    _ = Chebyshev.psi B - Chebyshev.theta B := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
      exact sum_congr rfl fun i _ => by by_cases hi : i.Prime <;> simp [powerError, hi]
    _ ≤ _ := (hK B).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.sqrt_nonneg _))

private theorem inverse_sqrt_step (a : ℕ) :
    1 / Real.sqrt ((a : ℝ) + 1) ≤ 2 * (Real.sqrt ((a : ℝ) + 1) - Real.sqrt a) := by
  let U := Real.sqrt ((a : ℝ) + 1)
  let V := Real.sqrt (a : ℝ)
  have hU : 0 < U := Real.sqrt_pos.mpr (by positivity)
  have hV : V ≤ U := Real.sqrt_le_sqrt (by linarith)
  have h1 : U ^ 2 = (a : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h0 : V ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  apply (div_le_iff₀ hU).mpr
  change 1 ≤ 2 * (U - V) * U
  nlinarith only [sq_nonneg (U - V), h1, h0]

private theorem inverse_sqrt_sum (H : ℕ) :
    ∑ a ∈ Icc 1 H, 1 / Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt (H : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ H + 1), Nat.cast_succ]
    linarith only [ih, inverse_sqrt_step H]

private theorem quotient_sqrt {a B : ℕ} (ha : 0 < a) :
    Real.sqrt ((B / a : ℕ) : ℝ) ≤ Real.sqrt (B : ℝ) / Real.sqrt (a : ℝ) := by
  rw [← Real.sqrt_div (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ((le_div_iff₀ (Nat.cast_pos.mpr ha)).mpr ?_)
  exact_mod_cast Nat.div_mul_le_self B a

private theorem sum_powerError_image {B : ℕ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hInj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hRange : ∀ a ∈ S, f a ∈ Ioc 0 B) :
    ∑ q ∈ S, powerError (f q) ≤ ∑ b ∈ Ioc 0 B, powerError b := by
  calc
    _ = ∑ b ∈ S.image f, powerError b := (sum_image hInj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => by obtain ⟨a, ha, rfl⟩ := mem_image.mp h; exact hRange a ha)
      (fun b _ _ => powerError_nonneg b)

private theorem fiber_error {B : ℕ} {C : ℝ}
    (hC : ∀ T : ℕ, ∑ i ∈ Ioc 0 T, powerError i ≤ C * Real.sqrt T)
    (S : Finset ℕ) (j : ℕ) (hj : 0 < j) (hB : ∀ q ∈ S, q + j ≤ B) (a : ℕ) :
    (∑ q ∈ S.filter (fun q => a ∈ smallFactors (q + j)), powerError ((q + j) / a)) ≤
      C * Real.sqrt ((B / a : ℕ) : ℝ) := by
  apply le_trans (sum_powerError_image _ _ ?_ ?_) (hC (B / a))
  · intro x hx y hy heq
    obtain ⟨hxd, _⟩ := mem_filter.mp (mem_filter.mp hx).2
    obtain ⟨hyd, _⟩ := mem_filter.mp (mem_filter.mp hy).2
    have hxM := Nat.mul_div_cancel' (Nat.mem_divisors.mp hxd).1
    have hyM := Nat.mul_div_cancel' (Nat.mem_divisors.mp hyd).1
    change (x + j) / a = (y + j) / a at heq
    have hMul := congrArg (fun k : ℕ => a * k) heq
    change a * ((x + j) / a) = a * ((y + j) / a) at hMul
    rw [hxM, hyM] at hMul
    omega
  · intro q hq
    obtain ⟨hq, hsmall⟩ := mem_filter.mp hq
    obtain ⟨hd, hp, _⟩ := mem_filter.mp hsmall
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hp.pos,
      Nat.div_le_div_right (hB q hq)⟩

/-- Uniform over every set of marked right endpoints, including target-dependent Chen marks. -/
theorem large_factor_error {C : ℝ} (hCpos : 0 ≤ C)
    (hC : ∀ T : ℕ, ∑ i ∈ Ioc 0 T, powerError i ≤ C * Real.sqrt T)
    (B : ℕ) (S : Finset ℕ) (j : ℕ) (hj : 0 < j) (hB : ∀ q ∈ S, q + j ≤ B) :
    (∑ q ∈ S, ∑ a ∈ smallFactors (q + j), powerError ((q + j) / a)) ≤
      2 * C * (B : ℝ) ^ (3 / 4 : ℝ) := by
  let H := Icc 1 B.sqrt
  have hswap :
      (∑ q ∈ S, ∑ a ∈ smallFactors (q + j), powerError ((q + j) / a)) =
        ∑ a ∈ H, ∑ q ∈ S.filter (fun q => a ∈ smallFactors (q + j)), powerError ((q + j) / a) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [← sum_filter]
    congr 1
    exact (filter_mem_eq_inter ..).trans (by
      ext a
      simp only [mem_inter]
      exact ⟨And.right, fun ha => ⟨smallFactors_bound (hB q hq) ha, ha⟩⟩) |>.symm
  rw [hswap]
  calc
    _ ≤ ∑ a ∈ H, C * Real.sqrt (B : ℝ) * (1 / Real.sqrt (a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      have h := mul_le_mul_of_nonneg_left (quotient_sqrt (B := B) (mem_Icc.mp ha).1) hCpos
      exact (fiber_error hC S j hj hB a).trans (by convert h using 1; ring)
    _ = (C * Real.sqrt (B : ℝ)) * ∑ a ∈ H, 1 / Real.sqrt (a : ℝ) := (mul_sum ..).symm
    _ ≤ (C * Real.sqrt (B : ℝ)) * (2 * Real.sqrt (B.sqrt : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverse_sqrt_sum _) (mul_nonneg hCpos (Real.sqrt_nonneg _))
    _ ≤ (C * Real.sqrt (B : ℝ)) * (2 * Real.sqrt (Real.sqrt (B : ℝ))) :=
      mul_le_mul_of_nonneg_left (by gcongr; exact Real.nat_sqrt_le_real_sqrt)
        (mul_nonneg hCpos (Real.sqrt_nonneg _))
    _ = _ := by
      by_cases h : B = 0
      · simp [h, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
      have hpos : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      have he : 1 / 2 + 1 / 2 * (1 / 2) = (3 / 4 : ℝ) := by norm_num
      rw [← he, Real.rpow_add hpos]
      ring

def mass (f : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S, f (q + 6) * hyperbola f (q + 8)

private theorem shift_error_bound {C : ℝ}
    (hC : ∀ T : ℕ, ∑ i ∈ Ioc 0 T, powerError i ≤ C * Real.sqrt T)
    (B : ℕ) (S : Finset ℕ) (j : ℕ) (hB : ∀ q ∈ S, 0 < q + j ∧ q + j ≤ B) :
    ∑ q ∈ S, powerError (q + j) ≤ C * Real.sqrt B := by
  refine (sum_powerError_image S (fun q => q + j) (fun _ _ _ _ h => by omega) ?_).trans (hC B)
  intro q hq
  exact mem_Ioc.mpr (hB q hq)

private theorem point_error_bound {q B : ℕ} (hB : q + 2 ≤ B) :
    vonMangoldt q * hyperbola vonMangoldt (q + 2) -
      primeLog q * hyperbola primeLog (q + 2) ≤
    2 * (Real.log B) ^ 2 * powerError q + (Real.log B) ^ 2 * powerError (q + 2) +
      (Real.log B) ^ 2 * (∑ a ∈ smallFactors (q + 2), powerError ((q + 2) / a)) := by
  let L := Real.log B
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hpi : primeLog q ≤ L := by
    have := vonMangoldt_le_log.trans (log_le_of_nat (show q ≤ B by omega))
    linarith only [this, mangoldt_split q, powerError_nonneg q]
  have heq : vonMangoldt q * hyperbola vonMangoldt (q + 2) -
      primeLog q * hyperbola primeLog (q + 2) =
      powerError q * hyperbola vonMangoldt (q + 2) +
        primeLog q * hyperbola powerError (q + 2) := by
    rw [mangoldt_split q, hyperbola_split (q + 2)]
    ring
  rw [heq]
  have hdual : hyperbola powerError (q + 2) ≤
      L * powerError (q + 2) + L * ∑ a ∈ smallFactors (q + 2), powerError ((q + 2) / a) := by
    unfold hyperbola
    rw [mul_comm (powerError (q + 2)), mul_sum]
    apply add_le_add (mul_le_mul_of_nonneg_right (log_le_of_nat hB) (powerError_nonneg _))
    apply sum_le_sum
    intro a ha
    have hd := (Nat.mem_divisors.mp (mem_filter.mp ha).1).1
    have haB : a ≤ B := (Nat.le_of_dvd (by omega : 0 < q + 2) hd).trans hB
    exact mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans (log_le_of_nat haB)) (powerError_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (hyperbola_le hB) (powerError_nonneg q)
  have h2 := mul_le_mul hpi hdual (hyperbola_nonneg powerError_nonneg (q + 2)) hL
  change _ ≤ 2 * L ^ 2 * _ + L ^ 2 * _ + L ^ 2 * _
  change _ ≤ powerError q * (2 * L ^ 2) at h1
  linarith only [h1, h2]

/-- The two endpoint weights can be expanded with a power-saving total error for
every subset of endpoints. The constant is independent of the subset. -/
theorem uniform_local_error :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℕ, 1 ≤ B → ∀ S : Finset ℕ, (∀ q ∈ S, 0 < q ∧ q + 2 ≤ B) →
      (∑ q ∈ S, (vonMangoldt q * hyperbola vonMangoldt (q + 2) -
        primeLog q * hyperbola primeLog (q + 2))) ≤
        K * (B : ℝ) ^ (3 / 4 : ℝ) * (Real.log B) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := chebyshev_error
  refine ⟨5 * C, by positivity, fun B hBpos S hB => ?_⟩
  let L := Real.log B
  have hs : Real.sqrt (B : ℝ) ≤ (B : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hBpos) (by norm_num)
  have h1 := (shift_error_bound hC B S 0 (fun q hq => by have := hB q hq; omega)).trans
    (mul_le_mul_of_nonneg_left hs hCpos.le)
  have h2 := (shift_error_bound hC B S 2 (fun q hq => ⟨by omega, (hB q hq).2⟩)).trans
    (mul_le_mul_of_nonneg_left hs hCpos.le)
  have h3 := large_factor_error hCpos.le hC B S 2 (by decide) (fun q hq => (hB q hq).2)
  simp only [Nat.add_zero] at h1
  apply le_trans (sum_le_sum fun q hq => point_error_bound (hB q hq).2)
  simp only [sum_add_distrib, ← mul_sum]
  have h1' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L ^ 2 by positivity)
  have h2' := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
  have h3' := mul_le_mul_of_nonneg_left h3 (sq_nonneg L)
  change 2 * L ^ 2 * _ + L ^ 2 * _ + L ^ 2 * _ ≤ 5 * C * _ * L ^ 2
  linarith only [h1', h2', h3']

def anchors (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q => ChenPrime (n - q) ∧ ChenPrime q

/-- Exact support on the true input marks for both summands. -/
theorem exact_mass_pos_iff (n : ℕ) : 0 < mass primeLog (anchors n) ↔ HasRepresentation n := by
  have hnonneg (q : ℕ) : 0 ≤ primeLog (q + 6) * hyperbola primeLog (q + 8) :=
    mul_nonneg (primeLog_nonneg _) (hyperbola_nonneg primeLog_nonneg _)
  constructor
  · intro h
    obtain ⟨q, hq, hmass⟩ := (sum_pos_iff_of_nonneg (fun q _ => hnonneg q)).mp h
    obtain ⟨hr, hp, hqChen⟩ := mem_filter.mp hq
    have hqr := mem_range.mp hr
    have hprime : (q + 6).Prime := primeLog_pos_iff.mp
      (pos_of_mul_pos_left hmass (hyperbola_nonneg primeLog_nonneg _))
    have htwo := (exact_hyperbola_pos_iff (t := q + 8) (by omega)).mp
      (pos_of_mul_pos_right hmass (primeLog_nonneg _))
    refine ⟨n - q, mem_range.mpr (by omega), hp, ?_⟩
    rw [show n - (n - q) = q by omega]
    exact ⟨hqChen, hprime, htwo⟩
  · rintro ⟨p, hp, hpc, hqc, h6, h8⟩
    have hpr := mem_range.mp hp
    let q := n - p
    have hq : q ∈ anchors n := mem_filter.mpr ⟨mem_range.mpr (by dsimp [q]; omega),
      by simpa only [q, show n - (n - p) = p by omega] using hpc, hqc⟩
    exact (mul_pos (primeLog_pos_iff.mpr h6)
      ((exact_hyperbola_pos_iff (t := q + 8) (by omega)).mpr h8)).trans_le
      (single_le_sum (fun i _ => hnonneg i) hq)

def chenLog (f : ℕ → ℝ) (t : ℕ) : ℝ := f t * hyperbola f (t + 2)

def tripleMass (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Ioo 0 n, chenLog f (n - q) * chenLog f q * chenLog f (q + 6)

private theorem chenLog_nonneg {f : ℕ → ℝ} (hf : ∀ a, 0 ≤ f a) (t : ℕ) :
    0 ≤ chenLog f t := mul_nonneg (hf t) (hyperbola_nonneg hf _)

private theorem chenLog_mono (t : ℕ) : chenLog primeLog t ≤ chenLog vonMangoldt t := by
  have hp : primeLog t ≤ vonMangoldt t := by linarith only [mangoldt_split t, powerError_nonneg t]
  have hh : hyperbola primeLog (t + 2) ≤ hyperbola vonMangoldt (t + 2) := by
    linarith only [hyperbola_split (t + 2), hyperbola_nonneg powerError_nonneg (t + 2)]
  exact mul_le_mul hp hh (hyperbola_nonneg primeLog_nonneg _) vonMangoldt_nonneg

private theorem chenLog_upper {t B : ℕ} (ht : t + 2 ≤ B) :
    chenLog vonMangoldt t ≤ 2 * (Real.log B) ^ 3 := by
  have hlog := vonMangoldt_le_log.trans (log_le_of_nat (show t ≤ B by omega))
  have h := mul_le_mul hlog (hyperbola_le ht) (hyperbola_nonneg (fun _ => vonMangoldt_nonneg) _)
    (Real.log_natCast_nonneg B)
  exact h.trans_eq (by ring)

private theorem chenLog_prime_pos (t : ℕ) : 0 < chenLog primeLog t ↔ ChenPrime t := by
  constructor
  · intro h
    exact ⟨primeLog_pos_iff.mp (pos_of_mul_pos_left h (hyperbola_nonneg primeLog_nonneg _)),
      (exact_hyperbola_pos_iff (by omega : 1 < t + 2)).mp
        (pos_of_mul_pos_right h (primeLog_nonneg _))⟩
  · rintro ⟨hp, h2⟩
    exact mul_pos (primeLog_pos_iff.mpr hp) ((exact_hyperbola_pos_iff (by omega)).mpr h2)

theorem exact_triple_pos_iff (n : ℕ) : 0 < tripleMass primeLog n ↔ HasRepresentation n := by
  have hn (q : ℕ) : 0 ≤ chenLog primeLog (n - q) * chenLog primeLog q :=
    mul_nonneg (chenLog_nonneg primeLog_nonneg _) (chenLog_nonneg primeLog_nonneg _)
  have hnn (q : ℕ) := mul_nonneg (hn q) (chenLog_nonneg primeLog_nonneg (q + 6))
  unfold tripleMass
  rw [sum_pos_iff_of_nonneg (fun q _ => hnn q)]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨_, hqn⟩ := mem_Ioo.mp hq
    have hpq := pos_of_mul_pos_left h (chenLog_nonneg primeLog_nonneg (q + 6))
    have hp := (chenLog_prime_pos (n - q)).mp (pos_of_mul_pos_left hpq (chenLog_nonneg primeLog_nonneg q))
    have hqc := (chenLog_prime_pos q).mp (pos_of_mul_pos_right hpq (chenLog_nonneg primeLog_nonneg (n - q)))
    have h6 := (chenLog_prime_pos (q + 6)).mp (pos_of_mul_pos_right h (hn q))
    exact ⟨n - q, mem_range.mpr (by omega), hp, by simpa only [show n - (n - q) = q by omega] using And.intro hqc h6⟩
  · rintro ⟨p, hp, hpc, hqc, h6⟩
    have hpr := mem_range.mp hp
    have hpp := hpc.1.pos
    have hqp := hqc.1.pos
    exact ⟨n - p, mem_Ioo.mpr ⟨hqp, by omega⟩,
      mul_pos (mul_pos ((chenLog_prime_pos _).mpr
        (by simpa only [show n - (n - p) = p by omega] using hpc)) ((chenLog_prime_pos _).mpr hqc))
        ((chenLog_prime_pos _).mpr h6)⟩

private theorem three_errors {a b c x y z U : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxa : x ≤ a) (hyb : y ≤ b) (hzc : z ≤ c) (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ U) :
    a * b * c - x * y * z ≤ U ^ 2 * ((a - x) + (b - y) + (c - z)) := by
  have hu := hx.trans (hxa.trans ha)
  have hbc := mul_le_mul hb hc (hz.trans hzc) hu
  have hxc := mul_le_mul (hxa.trans ha) hc (hz.trans hzc) hu
  have hxy := mul_le_mul (hxa.trans ha) (hyb.trans hb) hy hu
  calc
    _ = (a - x) * (b * c) + (b - y) * (x * c) + (c - z) * (x * y) := by ring
    _ ≤ (a - x) * (U * U) + (b - y) * (U * U) + (c - z) * (U * U) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr hxa))
        (mul_le_mul_of_nonneg_left hxc (sub_nonneg.mpr hyb)))
        (mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hzc))
    _ = _ := by ring

/-- The frozen triple of Chen weights admits an expansion using one small
prime divisor and von Mangoldt weights. All three replacements use the same q. -/
theorem triple_mass_error :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, tripleMass vonMangoldt n - tripleMass primeLog n ≤
      K * ((n + 8 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (Real.log ((n + 8 : ℕ) : ℝ)) ^ 8 := by
  obtain ⟨K, hK, hLocal⟩ := uniform_local_error
  refine ⟨12 * K, by positivity, fun n => ?_⟩
  let B := n + 8
  let L := Real.log B
  let U := 2 * L ^ 3
  let e := fun t => chenLog vonMangoldt t - chenLog primeLog t
  let A := Ioo 0 n
  have hsum (f : ℕ → ℕ) (hi : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
      (hRange : ∀ q ∈ A, 0 < f q ∧ f q + 2 ≤ B) :
      ∑ q ∈ A, e (f q) ≤ K * (B : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
    calc
      _ = ∑ t ∈ A.image f, e t := (sum_image hi).symm
      _ ≤ _ := hLocal B (by dsimp [B]; omega) _ (fun t ht => by
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
        exact hRange q hq)
  have hleft := hsum (fun q => n - q)
    (fun a ha b hb heq => by have := mem_Ioo.mp ha; have := mem_Ioo.mp hb; omega)
    (fun q hq => by have := mem_Ioo.mp hq; dsimp [B]; omega)
  have hcenter := hsum id (fun _ _ _ _ h => h)
    (fun q hq => by have := mem_Ioo.mp hq; dsimp [B]; omega)
  have hright := hsum (fun q => q + 6) (fun _ _ _ _ h => by omega)
    (fun q hq => by have := mem_Ioo.mp hq; dsimp [B]; omega)
  have hpoint (q : ℕ) (hq : q ∈ A) :
      chenLog vonMangoldt (n - q) * chenLog vonMangoldt q * chenLog vonMangoldt (q + 6) -
        chenLog primeLog (n - q) * chenLog primeLog q * chenLog primeLog (q + 6) ≤
      U ^ 2 * (e (n - q) + e q + e (q + 6)) := by
    have := mem_Ioo.mp hq
    exact three_errors (chenLog_nonneg primeLog_nonneg _) (chenLog_nonneg primeLog_nonneg _)
      (chenLog_nonneg primeLog_nonneg _) (chenLog_mono _) (chenLog_mono _) (chenLog_mono _)
      (chenLog_upper (by dsimp [B]; omega)) (chenLog_upper (by dsimp [B]; omega))
      (chenLog_upper (by dsimp [B]; omega))
  unfold tripleMass
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ A, U ^ 2 * (e (n - q) + e q + e (q + 6)) := sum_le_sum hpoint
    _ = U ^ 2 * ((∑ q ∈ A, e (n - q)) + (∑ q ∈ A, e q) + ∑ q ∈ A, e (q + 6)) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ U ^ 2 * (K * (B : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 +
        K * (B : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 + K * (B : ℝ) ^ (3 / 4 : ℝ) * L ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hleft hcenter) hright) (sq_nonneg U)
    _ = _ := by change (2 * L ^ 3) ^ 2 * _ = _ * _ * L ^ 8; ring

theorem eventually_small_on_failure :
    ∀ᶠ n : ℕ in Filter.atTop, ¬HasRepresentation n →
      tripleMass vonMangoldt n ≤ ((n + 8 : ℕ) : ℝ) ^ (7 / 8 : ℝ) := by
  obtain ⟨K, hK, hErr⟩ := triple_mass_error
  have hlog := (isLittleO_log_rpow_rpow_atTop (8 : ℝ) (by norm_num : 0 < (1 / 8 : ℝ))).bound
    (show 0 < 1 / K by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hCast.eventually hlog)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn hfail
  let B := n + 8
  have hpos : 0 < (B : ℝ) := by dsimp [B]; positivity
  have h := hN B (by dsimp [B]; omega)
  change ‖Real.log (B : ℝ) ^ (8 : ℝ)‖ ≤ 1 / K * ‖(B : ℝ) ^ (1 / 8 : ℝ)‖ at h
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg B) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at h
  have hfalse : tripleMass primeLog n ≤ 0 := le_of_not_gt fun h => hfail ((exact_triple_pos_iff n).mp h)
  have hmain : tripleMass vonMangoldt n ≤ K * (B : ℝ) ^ (3 / 4 : ℝ) * Real.log B ^ 8 := by
    linarith only [hErr n, hfalse]
  calc
    _ ≤ _ := hmain
    _ ≤ K * (B : ℝ) ^ (3 / 4 : ℝ) * (1 / K * (B : ℝ) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (B : ℝ) ^ (3 / 4 : ℝ) * (B : ℝ) ^ (1 / 8 : ℝ) := by field_simp
    _ = (B : ℝ) ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num

def lowTripleMass (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
    tripleMass vonMangoldt n ≤ ((n + 8 : ℕ) : ℝ) ^ (7 / 8 : ℝ)

/-- A sufficient analytic lower-tail estimate involving no Chen indicators or
almost-prime counts in its summands. -/
def TripleLowerTail : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((lowTripleMass X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_triple_lower_tail (h : TripleLowerTail) : FrozenRightBound := by
  obtain ⟨δ, C, hδ, hδ', hC, X₀, hLow⟩ := h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_small_on_failure
  refine ⟨δ, C, hδ, hδ', hC, max N X₀, fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := lowTripleMass X) ?_))
    (hLow X ((le_max_right ..).trans hX))
  intro n hn
  obtain ⟨hw, hmod, hfail⟩ := mem_filter.mp hn
  obtain ⟨hl, _⟩ := mem_Icc.mp hw
  exact mem_filter.mpr ⟨hw, hmod, hN n (by omega) hfail⟩

#print axioms exact_hyperbola_pos_iff
#print axioms large_factor_error
#print axioms uniform_local_error
#print axioms exact_mass_pos_iff
#print axioms exact_triple_pos_iff
#print axioms triple_mass_error
#print axioms frozen_of_triple_lower_tail

end
end Chen39HyperbolaWeights
