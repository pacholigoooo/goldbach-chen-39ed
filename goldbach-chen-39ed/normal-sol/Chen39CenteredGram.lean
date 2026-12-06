import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Chen39CenteredGram

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def totientR : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ), by simp⟩

private theorem totientR_multiplicative : totientR.IsMultiplicative := by
  refine ⟨by simp [totientR], ?_⟩
  intro m n h
  change ((m * n).totient : ℝ) = (m.totient : ℝ) * (n.totient : ℝ)
  rw [Nat.totient_mul h, Nat.cast_mul]

/-- The Möbius inverse of `φ`, which counts the primitive characters of each conductor. -/
noncomputable def primitiveCount : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * totientR

theorem primitiveCount_multiplicative : primitiveCount.IsMultiplicative := by
  exact isMultiplicative_moebius.intCast.mul totientR_multiplicative

theorem sum_primitiveCount (g : ℕ) :
    (∑ k ∈ g.divisors, primitiveCount k) = (g.totient : ℝ) := by
  rw [← coe_zeta_mul_apply, primitiveCount, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]
  rfl

theorem sum_nonprincipal (g : ℕ) (hg : g ≠ 0) :
    (∑ k ∈ g.divisors.erase 1, primitiveCount k) = (g.totient : ℝ) - 1 := by
  have h := sum_erase_add (s := g.divisors) (f := fun k => primitiveCount k)
    (Nat.one_mem_divisors.mpr hg)
  rw [primitiveCount_multiplicative.map_one, sum_primitiveCount] at h
  exact eq_sub_of_add_eq h

theorem primitiveCount_prime_pow_succ {p : ℕ} (hp : p.Prime) (j : ℕ) :
    primitiveCount (p ^ (j + 1)) = ((p ^ (j + 1)).totient : ℝ) - ((p ^ j).totient : ℝ) := by
  have hPrev := sum_primitiveCount (p ^ j)
  have hNext := sum_primitiveCount (p ^ (j + 1))
  rw [Nat.sum_divisors_prime_pow hp] at hPrev
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, hPrev] at hNext
  linarith

theorem primitiveCount_nonneg (k : ℕ) : 0 ≤ primitiveCount k := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => rw [primitiveCount_multiplicative.map_one]; exact zero_le_one
  | prime_pow p j hp hj =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [primitiveCount_prime_pow_succ hp, sub_nonneg]
    exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (pow_pos hp.pos _))
      (Nat.totient_dvd_of_dvd ⟨p, pow_succ p i⟩)
  | coprime a b _ _ hab ha hb =>
    rw [primitiveCount_multiplicative.map_mul_of_coprime hab]
    exact mul_nonneg ha hb

theorem primitiveCount_le (k : ℕ) : primitiveCount k ≤ (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  have h := single_le_sum (f := fun t => primitiveCount t)
    (fun t _ => primitiveCount_nonneg t) (Nat.mem_divisors.mpr ⟨dvd_rfl, hk⟩)
  rw [sum_primitiveCount] at h
  exact h.trans (by exact_mod_cast k.totient_le)

private noncomputable def squarefreeOverTotient : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).ppow 2).pdiv totientR

private noncomputable def overTotient : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩

private theorem squarefreeOverTotient_apply (k : ℕ) :
    squarefreeOverTotient k = ((μ k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) := by
  rw [squarefreeOverTotient, pdiv_apply, ppow_apply (by decide : 0 < (2 : ℕ)), intCoe_apply]
  rfl

private theorem squarefreeOverTotient_multiplicative : squarefreeOverTotient.IsMultiplicative :=
  (isMultiplicative_moebius.intCast.ppow (k := 2)).pdiv totientR_multiplicative

private theorem overTotient_multiplicative : overTotient.IsMultiplicative := by
  refine ⟨by simp [overTotient], ?_⟩
  intro m n h
  change ((m * n : ℕ) : ℝ) / ((m * n).totient : ℝ) =
    (m : ℝ) / (m.totient : ℝ) * ((n : ℝ) / (n.totient : ℝ))
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

private theorem sum_squarefreeOverTotient (n : ℕ) :
    (∑ k ∈ n.divisors, squarefreeOverTotient k) = (n : ℝ) / (n.totient : ℝ) := by
  have hF : ((ζ : ArithmeticFunction ℝ) * squarefreeOverTotient).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul squarefreeOverTotient_multiplicative
  have hEq : (ζ : ArithmeticFunction ℝ) * squarefreeOverTotient = overTotient := by
    apply (hF.eq_iff_eq_on_prime_powers _ _ overTotient_multiplicative).mpr
    intro p j hp
    cases j with
    | zero => rw [pow_zero, hF.map_one, overTotient_multiplicative.map_one]
    | succ j =>
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', pow_zero,
        squarefreeOverTotient_multiplicative.map_one]
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos j))]
      · change squarefreeOverTotient (p ^ (0 + 1)) + 1 =
          (↑(p ^ (j + 1) : ℕ) : ℝ) / ((p ^ (j + 1)).totient : ℝ)
        rw [Nat.zero_add, pow_one, squarefreeOverTotient_apply,
          moebius_apply_prime hp, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp,
          Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
        push_cast
        rw [pow_succ]
        field_simp [hp0, hp1]
        ring
      · intro i _ hi
        rw [squarefreeOverTotient_apply, moebius_apply_prime_pow hp (by omega),
          ite_eq_right (show i + 1 ≠ 1 by omega)]
        simp
  rw [← coe_zeta_mul_apply, hEq]
  rfl

/-- The nonnegative divisor coefficient for the complete-period centered integer Gram. -/
noncomputable def gramWeight (k : ℕ) : ℝ := (k.totient : ℝ) - squarefreeOverTotient k

theorem gramWeight_apply (k : ℕ) :
    gramWeight k = (k.totient : ℝ) - ((μ k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) := by
  rw [gramWeight, squarefreeOverTotient_apply]

theorem gramWeight_nonneg (k : ℕ) : 0 ≤ gramWeight k := by
  by_cases hk : Squarefree k
  · have hφ : (1 : ℝ) ≤ (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk.ne_zero)
    have hμ : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hk
    rw [gramWeight_apply, hμ, sub_nonneg]
    exact ((div_le_one (zero_lt_one.trans_le hφ)).mpr hφ).trans hφ
  · simp [gramWeight_apply, moebius_eq_zero_of_not_squarefree hk]

theorem gramWeight_le (k : ℕ) : gramWeight k ≤ (k : ℝ) := by
  rw [gramWeight_apply]
  exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast k.totient_le)

theorem gramWeight_lower_of_totient_ge_two {k : ℕ} (hk : 2 ≤ k.totient) :
    (3 / 4 : ℝ) * (k.totient : ℝ) ≤ gramWeight k := by
  have hφ : (2 : ℝ) ≤ (k.totient : ℝ) := by exact_mod_cast hk
  by_cases hs : Squarefree k
  · have hμ : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hs
    rw [gramWeight_apply, hμ]
    have hInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hφ
    linarith
  · simp [gramWeight_apply, moebius_eq_zero_of_not_squarefree hs]
    linarith

theorem sum_gramWeight (g : ℕ) :
    (∑ k ∈ g.divisors, gramWeight k) = (g : ℝ) - (g : ℝ) / (g.totient : ℝ) := by
  unfold gramWeight
  rw [sum_sub_distrib, sum_squarefreeOverTotient, ← Nat.cast_sum, Nat.sum_totient]

private theorem sum_gramWeight_nontrivial (g : ℕ) (hg : g ≠ 0) :
    (∑ k ∈ g.divisors.erase 1, gramWeight k) = (g : ℝ) - (g : ℝ) / (g.totient : ℝ) := by
  have h := sum_erase_add (s := g.divisors) (f := gramWeight) (Nat.one_mem_divisors.mpr hg)
  have h1 : gramWeight 1 = 0 := by simp [gramWeight_apply]
  rw [h1, add_zero, sum_gramWeight] at h
  exact h

/-- Signed coefficient of a conductor in a finite family of normalized moduli. -/
noncomputable def coefficient (T : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ T, if k ∣ d then f d else 0

private theorem convolution_of_incidence (T Q : Finset ℕ) (f w : ℕ → ℝ) :
    (∑ d ∈ T, ∑ e ∈ T, f d * f e *
      (∑ k ∈ Q, if k ∣ d ∧ k ∣ e then w k else 0)) =
      ∑ k ∈ Q, w k * (coefficient T f k) ^ 2 := by
  simp_rw [mul_sum]
  calc
    _ = ∑ k ∈ Q, ∑ d ∈ T, ∑ e ∈ T, f d * f e *
        (if k ∣ d ∧ k ∣ e then w k else 0) := by
      simp_rw [sum_comm (s := T) (t := Q)]
    _ = ∑ k ∈ Q, w k * (coefficient T f k) ^ 2 := by
      apply sum_congr rfl
      intro k _
      simp_rw [coefficient, pow_two, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      by_cases hd : k ∣ d <;> by_cases he : k ∣ e <;> simp [hd, he]
      ring

private theorem gcd_kernel (N d e : ℕ) (hd : 0 < d) (hdN : d ≤ N) :
    (∑ k ∈ Icc 2 N, if k ∣ d ∧ k ∣ e then gramWeight k else 0) =
      (d.gcd e : ℝ) - (d.gcd e : ℝ) / ((d.gcd e).totient : ℝ) := by
  have hg : d.gcd e ≠ 0 := Nat.gcd_ne_zero_left hd.ne'
  rw [← sum_filter, ← sum_gramWeight_nontrivial _ hg]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hk, _⟩, h⟩
    exact ⟨by omega, h, hg⟩
  · rintro ⟨hk, ⟨hkd, hke⟩, _⟩
    refine ⟨⟨?_, (Nat.le_of_dvd hd hkd).trans hdN⟩, hkd, hke⟩
    have hpos : 0 < k := Nat.pos_of_dvd_of_pos hkd hd
    omega

/-- The centered CRT mean factors through the gcd with row normalization by the modulus. -/
theorem centeredMean_as_gcd_kernel (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (1 - 1 / ((d.gcd e).totient : ℝ)) / (d.lcm e : ℝ) =
      ((d.gcd e : ℝ) - (d.gcd e : ℝ) / ((d.gcd e).totient : ℝ)) / ((d : ℝ) * (e : ℝ)) := by
  have hGcd : d.gcd e ≠ 0 := Nat.gcd_ne_zero_left hd.ne'
  have hLcm : d.lcm e ≠ 0 := Nat.lcm_ne_zero hd.ne' he.ne'
  have hG : (d.gcd e : ℝ) ≠ 0 := by exact_mod_cast hGcd
  have hL : (d.lcm e : ℝ) ≠ 0 := by exact_mod_cast hLcm
  have hφ : ((d.gcd e).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_eq_zero.not.mpr hGcd)
  have hProd : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  rw [← hProd]
  field_simp [hG, hL, hφ]

/-- The complete-period Gram with signed weights normalized by the moduli. -/
noncomputable def mainGram (T : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ T, ∑ e ∈ T, f d * f e *
    ((d.gcd e : ℝ) - (d.gcd e : ℝ) / ((d.gcd e).totient : ℝ))

/-- Shared-GCD contributions combine into exact nonnegative squares, one per conductor. -/
theorem mainGram_eq (N : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ Icc 1 N) :
    mainGram T f = ∑ k ∈ Icc 2 N, gramWeight k * (coefficient T f k) ^ 2 := by
  unfold mainGram
  rw [← convolution_of_incidence]
  apply sum_congr rfl
  intro d hd
  have h := mem_Icc.mp (hT hd)
  apply sum_congr rfl
  intro e _
  rw [gcd_kernel N d e (by omega) h.2]

private theorem shell_dvd_eq {R d e : ℕ} (hd : d ∈ Ioc R (2 * R))
    (he : e ∈ Ioc R (2 * R)) (h : d ∣ e) : e = d := by
  obtain ⟨t, ht⟩ := h
  have hd' := mem_Ioc.mp hd
  have he' := mem_Ioc.mp he
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at ht
    omega
  by_cases ht1 : t = 1
  · simpa [ht1] using ht
  · have hlarge := Nat.mul_le_mul_left d (show 2 ≤ t by omega)
    rw [← ht, Nat.mul_comm d 2] at hlarge
    omega

private theorem shell_cofactor_lower {R d e k u : ℕ}
    (hd : d ∈ Ioc R (2 * R)) (he : e ∈ Ioc R (2 * R)) (hne : d ≠ e)
    (hc : Nat.Coprime 6 d) (hu : d = k * u) (hke : k ∣ e) : 5 ≤ u ∧ u ≠ 6 := by
  have hu0 : u ≠ 0 := by
    intro h
    have hd' := mem_Ioc.mp hd
    rw [h, mul_zero] at hu
    omega
  have hu1 : u ≠ 1 := by
    intro h
    have hdk : d = k := by simpa [h] using hu
    have hde : d ∣ e := hdk ▸ hke
    exact hne (shell_dvd_eq hd he hde).symm
  have hcu : Nat.Coprime 6 u := by
    rw [hu, Nat.mul_comm k u] at hc
    exact hc.coprime_mul_right_right
  have hNot (p : ℕ) (hp : p ∣ 6) (hne' : ¬p ∣ (1 : ℕ)) : u % p ≠ 0 := by
    intro h
    have hDiv := Nat.dvd_gcd hp (Nat.dvd_iff_mod_eq_zero.mpr h)
    rw [hcu.gcd_eq_one] at hDiv
    exact hne' hDiv
  have h2 := hNot 2 (by decide) (by decide)
  have h3 := hNot 3 (by decide) (by decide)
  omega

/-- Distinct rows coprime to six can only share divisors at most two sevenths of the scale. -/
theorem sharedFactor_le {R d e k : ℕ} (hd : d ∈ Ioc R (2 * R))
    (he : e ∈ Ioc R (2 * R)) (hne : d ≠ e) (hcd : Nat.Coprime 6 d)
    (hce : Nat.Coprime 6 e) (hkd : k ∣ d) (hke : k ∣ e) : 7 * k ≤ 2 * R := by
  obtain ⟨u, hu⟩ := hkd
  obtain ⟨v, hv⟩ := hke
  have hu' := shell_cofactor_lower hd he hne hcd hu ⟨v, hv⟩
  have hv' := shell_cofactor_lower he hd hne.symm hce hv ⟨u, hu⟩
  have hneUV : u ≠ v := by
    intro h
    apply hne
    rw [hu, hv, h]
  have hBig : 7 ≤ u ∨ 7 ≤ v := by omega
  rcases hBig with h | h
  · have hMul := Nat.mul_le_mul_left k h
    rw [← hu, Nat.mul_comm k 7] at hMul
    exact hMul.trans (mem_Ioc.mp hd).2
  · have hMul := Nat.mul_le_mul_left k h
    rw [← hv, Nat.mul_comm k 7] at hMul
    exact hMul.trans (mem_Ioc.mp he).2

theorem coefficient_shell (R : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ Ioc R (2 * R)) {d : ℕ} (hd : d ∈ T) : coefficient T f d = f d := by
  unfold coefficient
  rw [sum_eq_single_of_mem d hd, ite_eq_left dvd_rfl]
  intro e he hed
  apply ite_eq_right
  exact fun h => hed (shell_dvd_eq (hT hd) (hT he) h)

/-- The high-conductor part is exactly diagonal. The low-conductor part keeps its signed sum. -/
theorem mainGram_shell_split (R : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ Ioc R (2 * R)) :
    mainGram T f = (∑ d ∈ T, gramWeight d * f d ^ 2) +
      ∑ k ∈ Icc 2 R, gramWeight k * (coefficient T f k) ^ 2 := by
  have hHigh : (Icc 2 (2 * R)).filter (fun k => R < k) = Ioc R (2 * R) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have hLow : (Icc 2 (2 * R)).filter (fun k => ¬R < k) = Icc 2 R := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  rw [mainGram_eq (2 * R) T f (fun d hd => by
    have h := mem_Ioc.mp (hT hd)
    exact mem_Icc.mpr ⟨by omega, h.2⟩),
    ← sum_filter_add_sum_filter_not (Icc 2 (2 * R)) (fun k => R < k), hHigh, hLow]
  congr 1
  calc
    _ = ∑ k ∈ T, gramWeight k * (coefficient T f k) ^ 2 := by
      symm
      apply sum_subset hT
      intro k hk hkT
      have hZero : coefficient T f k = 0 := by
        unfold coefficient
        apply sum_eq_zero
        intro d hd
        apply ite_eq_right
        intro hkd
        exact hkT (shell_dvd_eq hk (hT hd) hkd ▸ hd)
      simp [hZero]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [coefficient_shell R T f hT hk]

/-- The conductor of each modulus in a single dyadic shell has an uncancellable self term. -/
theorem mainGram_shell_lower (R : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ Ioc R (2 * R)) :
    (∑ d ∈ T, gramWeight d * (f d) ^ 2) ≤ mainGram T f := by
  rw [mainGram_shell_split R T f hT]
  exact le_add_of_nonneg_right (sum_nonneg fun k _ =>
    mul_nonneg (gramWeight_nonneg k) (sq_nonneg _))

private theorem division_occurrence_upper (R : ℕ) (T : Finset ℕ)
    (hT : T ⊆ Ioc R (2 * R)) (k : ℕ) :
    gramWeight k * ((T.filter (fun d => k ∣ d)).card : ℝ) ≤ 2 * (R : ℝ) := by
  have hCard : (T.filter (fun d => k ∣ d)).card ≤ (2 * R) / k := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro d hd
    obtain ⟨hdT, hkd⟩ := mem_filter.mp hd
    have hd' := mem_Ioc.mp (hT hdT)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hd'.2⟩, hkd⟩
  have hMul := mul_le_mul (gramWeight_le k) (show
    ((T.filter (fun d => k ∣ d)).card : ℝ) ≤ (((2 * R) / k : ℕ) : ℝ) by exact_mod_cast hCard)
    (Nat.cast_nonneg _) (Nat.cast_nonneg k)
  refine hMul.trans ?_
  exact_mod_cast (show k * ((2 * R) / k) ≤ 2 * R by
    rw [mul_comm k]
    exact Nat.div_mul_le_self _ _)

/-- Uniform upper bound for the aggregate complete-period Gram, allowing shared factors. -/
theorem mainGram_shell_upper (R : ℕ) (T : Finset ℕ) (f : ℕ → ℝ)
    (hT : T ⊆ Ioc R (2 * R)) :
    mainGram T f ≤ 2 * (R : ℝ) * ∑ d ∈ T, (d.divisors.card : ℝ) * (f d) ^ 2 := by
  rw [mainGram_eq (2 * R) T f (fun d hd => by
    have h := mem_Ioc.mp (hT hd)
    exact mem_Icc.mpr ⟨by omega, h.2⟩)]
  calc
    _ ≤ ∑ k ∈ Icc 2 (2 * R), 2 * (R : ℝ) *
        ∑ d ∈ T.filter (fun d => k ∣ d), f d ^ 2 := by
      apply sum_le_sum
      intro k _
      rw [coefficient, ← sum_filter]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (gramWeight_nonneg k)
        _ = (gramWeight k * ((T.filter (fun d => k ∣ d)).card : ℝ)) *
            ∑ d ∈ T.filter (fun d => k ∣ d), f d ^ 2 := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (division_occurrence_upper R T hT k)
          (sum_nonneg fun d _ => sq_nonneg (f d))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro d hd
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast card_le_card (s := (Icc 2 (2 * R)).filter (fun k => k ∣ d))
        fun k hk => Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2, by
          have h := mem_Ioc.mp (hT hd)
          omega⟩

end Chen39CenteredGram
