import Chen39MobiusLogMoments
import Chen39SignedTypeIIRows

/-! Fold the two orders of logarithmic Möbius weights to the square root.
The remaining Möbius signs are evaluated on the same squarefree endpoints. -/

namespace Chen39PrimeJointMobius

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def folded (k n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (moebius d : ℝ) * (max (Real.log (n : ℝ) / 2 - Real.log (d : ℝ)) 0) ^ k

private theorem moebius_mass_zero {n : ℕ} (hn : 1 < n) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = 0 := by
  have h : ∑ d ∈ n.divisors, moebius d = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [Nat.ne_of_gt hn]
  exact_mod_cast h

private theorem log_divisor_complement {n d : ℕ} (hd : d ∈ n.divisors) :
    Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
  obtain ⟨hDiv, hn⟩ := Nat.mem_divisors.mp hd
  have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hDiv hd₀, Real.log_div (Nat.cast_ne_zero.mpr hn) hd₀]

private theorem complement_sign {n d : ℕ} (hSq : Squarefree n) (hd : d ∣ n) :
    (moebius n : ℝ) * (moebius (n / d) : ℝ) = (moebius d : ℝ) := by
  have hprod : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hfac := Chen39SignedTypeIIRows.signed_factor_product hprod.symm hSq
  have hSq' : Squarefree (d * (n / d)) := hprod.symm ▸ hSq
  have hOne := moebius_sq_eq_one_of_squarefree hSq'.of_mul_right
  have h : moebius n * moebius (n / d) = moebius d := by
    rw [hfac, mul_assoc, ← pow_two, hOne, mul_one]
  exact_mod_cast h

theorem reflected_fold (k : ℕ) {n : ℕ} (hSq : Squarefree n) :
    (moebius n : ℝ) * folded k n =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * (max (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) 0) ^ k := by
  unfold folded
  rw [mul_sum, ← Nat.sum_div_divisors n (fun j : ℕ => (moebius n : ℝ) *
    ((moebius j : ℝ) * (max (Real.log (n : ℝ) / 2 - Real.log (j : ℝ)) 0) ^ k))]
  apply sum_congr rfl
  intro d hd
  rw [← mul_assoc, complement_sign hSq (Nat.mem_divisors.mp hd).1, log_divisor_complement hd]
  rw [show Real.log (n : ℝ) / 2 - (Real.log (n : ℝ) - Real.log (d : ℝ)) =
    Real.log (d : ℝ) - Real.log (n : ℝ) / 2 by ring]

theorem folded_support {n d k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : n ≤ d ^ 2) :
    (moebius d : ℝ) * (max (Real.log (n : ℝ) / 2 - Real.log (d : ℝ)) 0) ^ k = 0 := by
  have hLog : Real.log (n : ℝ) ≤ 2 * Real.log (d : ℝ) := by
    calc
      _ ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast h)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hCut : Real.log (n : ℝ) / 2 - Real.log (d : ℝ) ≤ 0 := by linarith only [hLog]
  rw [max_eq_right hCut, zero_pow hk.ne', mul_zero]

theorem folded_eq_short_sum {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    folded k n = ∑ d ∈ n.divisors.filter (fun d => d ^ 2 < n),
      (moebius d : ℝ) * (max (Real.log (n : ℝ) / 2 - Real.log (d : ℝ)) 0) ^ k := by
  unfold folded
  symm
  apply sum_subset (filter_subset ..)
  intro d hd hnmem
  exact folded_support hn hk (le_of_not_gt fun h => hnmem (mem_filter.mpr ⟨hd, h⟩))

/-- The long-divisor band can be indexed by its complementary divisors
without changing the signed coefficient. -/
theorem complement_mark_sum (n : ℕ) (P : ℕ → Prop) (c : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter (fun d => P (n / d)), c d) =
      ∑ a ∈ n.divisors.filter P, c (n / a) := by
  rw [sum_filter, sum_filter]
  calc
    _ = ∑ a ∈ n.divisors, (if P (n / (n / a)) then c (n / a) else 0) :=
      (Nat.sum_div_divisors n (fun d : ℕ => if P (n / d) then c d else 0)).symm
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨haD, hn⟩ := Nat.mem_divisors.mp ha
      rw [Nat.div_div_self haD hn]

/-- The first Mangoldt weight is entirely in the odd-parity component. -/
theorem linear_half_fold {n : ℕ} (hn : 1 < n) (hSq : Squarefree n) :
    vonMangoldt n = (1 - (moebius n : ℝ)) * folded 1 n := by
  rw [sub_mul, one_mul, reflected_fold 1 hSq, folded, ← sum_sub_distrib]
  have hEq : (∑ d ∈ n.divisors, ((moebius d : ℝ) *
        (max (Real.log (n : ℝ) / 2 - Real.log (d : ℝ)) 0) ^ (1 : ℕ) -
      (moebius d : ℝ) * (max (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) 0) ^ (1 : ℕ))) =
      ∑ d ∈ n.divisors, ((moebius d : ℝ) * (Real.log (n : ℝ) / 2) -
        (moebius d : ℝ) * Real.log (d : ℝ)) := by
    apply sum_congr rfl
    intro d _
    by_cases h : Real.log (d : ℝ) ≤ Real.log (n : ℝ) / 2
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · have h' := le_of_not_ge h
      rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
      ring
  rw [hEq, sum_sub_distrib, ← sum_mul, moebius_mass_zero hn, zero_mul]
  change vonMangoldt n = 0 - ∑ d ∈ n.divisors, (moebius d : ℝ) * ArithmeticFunction.log d
  rw [sum_moebius_mul_log_eq]
  ring

/-- The centered quadratic term is the even-parity part of the
second logarithmic divisor weight. -/
theorem quadratic_half_fold {n : ℕ} (hn : 1 < n) (hSq : Squarefree n) :
    Chen39MobiusLogMoments.raw 2 n =
      Real.log (n : ℝ) * vonMangoldt n + (1 + (moebius n : ℝ)) * folded 2 n := by
  have hCore : (1 + (moebius n : ℝ)) * folded 2 n =
      Chen39MobiusLogMoments.raw 2 n - Real.log (n : ℝ) * vonMangoldt n := by
    rw [add_mul, one_mul, reflected_fold 2 hSq, folded, ← sum_add_distrib]
    have hEq : (∑ d ∈ n.divisors, ((moebius d : ℝ) *
          (max (Real.log (n : ℝ) / 2 - Real.log (d : ℝ)) 0) ^ (2 : ℕ) +
        (moebius d : ℝ) * (max (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) 0) ^ (2 : ℕ))) =
        ∑ d ∈ n.divisors, ((moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)^2 +
          Real.log (n : ℝ) * ((moebius d : ℝ) * Real.log (d : ℝ)) -
          (3 / 4 * Real.log (n : ℝ)^2) * (moebius d : ℝ)) := by
      apply sum_congr rfl
      intro d hd
      rw [log_divisor_complement hd]
      by_cases h : Real.log (d : ℝ) ≤ Real.log (n : ℝ) / 2
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
      · have h' := le_of_not_ge h
        rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
        ring
    rw [hEq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, moebius_mass_zero hn,
      mul_zero, sub_zero]
    change Chen39MobiusLogMoments.raw 2 n +
      Real.log (n : ℝ) * (∑ d ∈ n.divisors, (moebius d : ℝ) * ArithmeticFunction.log d) = _
    rw [sum_moebius_mul_log_eq]
    ring
  linarith only [hCore]

theorem hard_joint_fold {t g : ℕ} (ht : 1 < t) (hg : 1 < g)
    (htSq : Squarefree t) (hgSq : Squarefree g) :
    vonMangoldt t * vonMangoldt g =
      ((1 - (moebius t : ℝ)) * folded 1 t) * ((1 - (moebius g : ℝ)) * folded 1 g) := by
  rw [← linear_half_fold ht htSq, ← linear_half_fold hg hgSq]

theorem easy_joint_fold {t g : ℕ} (ht : 1 < t) (hg : 1 < g)
    (htSq : Squarefree t) (hgSq : Squarefree g) :
    vonMangoldt t * Chen39SymmetricSquareSieve.lambdaTwo g =
      ((1 - (moebius t : ℝ)) * folded 1 t) *
        (Real.log (g : ℝ) * ((1 - (moebius g : ℝ)) * folded 1 g) +
          (1 + (moebius g : ℝ)) * folded 2 g) := by
  rw [← linear_half_fold ht htSq, ← linear_half_fold hg hgSq,
    ← quadratic_half_fold hg hgSq, Chen39MobiusLogMoments.raw_two]

/-- If a large prime divides one affine shift, it cannot also divide
another shift whose difference is smaller than that prime. -/
theorem prime_not_dvd_two_shifts {p q u v : ℕ} (hvu : v < u) (hle : u - v < p)
    (hDiv : p ∣ q + v) : ¬ p ∣ q + u := by
  intro h
  have hh := Nat.dvd_sub h hDiv
  rw [show q + u - (q + v) = u - v by omega] at hh
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < u - v) hle) hh

/-- The two complementary prime labels and the true factor of q+2
give pairwise independent CRT conditions in the true s-coordinate. -/
theorem two_shift_labels_coprime {q g a b k r s : ℕ} (hk : q + 8 = k * g)
    (hqs : q + 2 = r * s) (ha : a.Prime) (hb : b.Prime) (ha7 : 7 < a) (hb7 : 7 < b)
    (hat : a ∣ q + 6) (hbg : b ∣ g) :
    a.Coprime b ∧ a.Coprime r ∧ b.Coprime r := by
  have hb₈ : b ∣ q + 8 := hk ▸ dvd_mul_of_dvd_right hbg k
  have hr₂ : r ∣ q + 2 := ⟨s, hqs⟩
  refine ⟨ha.coprime_iff_not_dvd.mpr ?_, ha.coprime_iff_not_dvd.mpr ?_, hb.coprime_iff_not_dvd.mpr ?_⟩
  · exact fun hab => prime_not_dvd_two_shifts (by decide : 6 < 8) (by omega) hat (hab.trans hb₈)
  · exact fun har => prime_not_dvd_two_shifts (by decide : 2 < 6) (by omega) (har.trans hr₂) hat
  · exact fun hbr => prime_not_dvd_two_shifts (by decide : 2 < 8) (by omega) (hbr.trans hr₂) hb₈

theorem marked_budget_certificate :
    (2001 / 10000 : ℚ) + 248 / 10000 + 1 / 40 + 1 / 10^13 < (1 / 2) * (9999 / 20000) ∧
    (2001 / 10000 : ℚ) + 2748 / 10000 + 1 / 40 + 1 / 10^13 < 9999 / 20000 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / ((1 / 2) * (248 / 10000)) < 55 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / (2748 / 10000) < 245 / 100 ∧
    (55 * (1872 / 1000) + 245 / 100 : ℚ) * (5 / 10000)^2 < 27 / 10^6 := by
  norm_num

#print axioms folded_support
#print axioms folded_eq_short_sum
#print axioms complement_mark_sum
#print axioms linear_half_fold
#print axioms quadratic_half_fold
#print axioms hard_joint_fold
#print axioms easy_joint_fold
#print axioms two_shift_labels_coprime
#print axioms marked_budget_certificate

end
end Chen39PrimeJointMobius
