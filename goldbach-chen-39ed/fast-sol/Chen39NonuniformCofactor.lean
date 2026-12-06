import Chen39CofactorPrimeSieve

namespace Chen39NonuniformCofactor

open Finset Filter Chen39CofactorPrimeSieve
open ChenSquareSample.BrunCut (Clean)
open scoped Classical

/-- The Richert cost at primes below the larger cutoff includes each
prime factor once. The application removes squareful inputs. -/
noncomputable def richertCost (X : ℕ) (b : ℝ) (t : ℕ) : ℝ :=
  ∑ r ∈ t.primeFactors, max 0 (1 - Real.log (r : ℝ) / (b * Real.log (X : ℝ)))

noncomputable def richertWeight (X : ℕ) (b c : ℝ) (t : ℕ) : ℝ :=
  1 - richertCost X b t / c

theorem cofactor_shift_geometry {X u : ℕ} (hX : 480 ≤ X) (hu : u ∈ cofactorWindow X) :
    u ≤ X ∧ rightOf u + 8 = 5 * u ∧ rightOf u + 6 = 5 * u - 2 ∧ rightOf u + 6 ≤ X := by
  obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hu
  dsimp only [rightOf]
  omega

private theorem sum_log_factors {t : ℕ} (hs : Squarefree t) :
    (∑ r ∈ t.primeFactors, Real.log (r : ℝ)) = Real.log (t : ℝ) := by
  rw [← Real.log_prod (s := t.primeFactors) (f := fun r : ℕ => (r : ℝ))
    (fun _ h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

private theorem card_factors_eq_length {t : ℕ} (hs : Squarefree t) :
    t.primeFactors.card = t.primeFactorsList.length := by
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hs.nodup_primeFactorsList]

theorem richert_cost_ge {X t : ℕ} {b : ℝ} (hX : 1 < X) (hb : 0 < b)
    (ht : t ≤ X) (hs : Squarefree t) :
    (t.primeFactorsList.length : ℝ) - 1 / b ≤ richertCost X b t := by
  let ℓ := Real.log (X : ℝ)
  have hℓ : 0 < ℓ := Real.log_pos (by exact_mod_cast hX)
  have hT : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero)
  have hLog : Real.log (t : ℝ) ≤ ℓ := Real.log_le_log hT (Nat.cast_le.mpr ht)
  have hDiv := div_le_div_of_nonneg_right hLog (mul_pos hb hℓ).le
  have hRat : Real.log (t : ℝ) / (b * ℓ) ≤ 1 / b :=
    hDiv.trans_eq (by field_simp [hb.ne', hℓ.ne'])
  calc
    _ ≤ (t.primeFactorsList.length : ℝ) - Real.log (t : ℝ) / (b * ℓ) :=
      sub_le_sub_left hRat _
    _ = ∑ r ∈ t.primeFactors, (1 - Real.log (r : ℝ) / (b * ℓ)) := by
      rw [sum_sub_distrib, ← sum_div, sum_log_factors hs, sum_const, nsmul_eq_mul,
        card_factors_eq_length hs, mul_one]
    _ ≤ _ := sum_le_sum (fun _ _ => le_max_right ..)

theorem richert_weight_nonpos_of_four {X t : ℕ} {b c : ℝ} (hX : 1 < X)
    (hb : 0 < b) (hc : 0 < c) (hMargin : c ≤ 4 - 1 / b)
    (ht : t ≤ X) (hs : Squarefree t) (hFour : 4 ≤ t.primeFactorsList.length) :
    richertWeight X b c t ≤ 0 := by
  have hCard : (4 : ℝ) ≤ (t.primeFactorsList.length : ℝ) := by exact_mod_cast hFour
  have hCost := hMargin.trans ((sub_le_sub_right hCard (1 / b)).trans (richert_cost_ge hX hb ht hs))
  exact sub_nonpos.mpr ((le_div_iff₀ hc).mpr (by simpa only [one_mul] using hCost))

theorem omega_le_three_of_richert_pos {X t : ℕ} {b c : ℝ} (hX : 1 < X)
    (hb : 0 < b) (hc : 0 < c) (hMargin : c ≤ 4 - 1 / b)
    (ht : t ≤ X) (hs : Squarefree t) (hPos : 0 < richertWeight X b c t) :
    t.primeFactorsList.length ≤ 3 := by
  by_contra! hFour
  exact hPos.not_ge (richert_weight_nonpos_of_four hX hb hc hMargin ht hs (by omega))

theorem prime_factor_gt_rpow_of_clean {X t : ℕ} {a : ℝ}
    (h : Clean ⌊(X : ℝ) ^ a⌋₊ t) {r : ℕ} (hr : r ∈ t.primeFactors) :
    (X : ℝ) ^ a < (r : ℝ) := by
  obtain ⟨hrP, hrD, _⟩ := Nat.mem_primeFactors.mp hr
  by_contra! hLo
  exact h r (Nat.mem_primesLE.mpr ⟨Nat.le_floor hLo, hrP⟩) hrD

/-- The pointwise positive weight certifies the two right shifts of the
same physical candidate, at the original reflected left coordinate. -/
theorem cofactor_richert_certificate {X n u : ℕ} {b c : ℝ}
    (hX : 480 ≤ X) (hn : n ∈ ChenPowerRows.window X)
    (hu : u ∈ cofactorWindow X) (huP : u.Prime)
    (hb : 0 < b) (hc : 0 < c) (hMargin : c ≤ 4 - 1 / b)
    (hSF : Squarefree (rightOf u + 6))
    (hPos : 0 < richertWeight X b c (rightOf u + 6)) :
    let q := rightOf u
    let p := n - q
    q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    p ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧ p + q = n ∧
    q + 8 = 5 * u ∧ (q + 8).primeFactorsList.length = 2 ∧
      (q + 6).primeFactorsList.length ≤ 3 := by
  intro q p
  obtain ⟨hqn, hBoxR, hBoxL, _, _⟩ := cofactor_physical hX hn hu
  obtain ⟨_, hEq, _, htX⟩ := cofactor_shift_geometry hX hu
  have hLen : (q + 8).primeFactorsList.length = 2 := by
    rw [show q + 8 = 5 * u from hEq]
    exact ((by decide : Nat.Prime 5).mul_isAlmostPrime_two huP).2
  exact ⟨hBoxR, hBoxL, Nat.sub_add_cancel hqn, hEq, hLen,
    omega_le_three_of_richert_pos (by omega) hb hc hMargin htX hSF hPos⟩

/-- On the sifted family the actual cost uses only the marked prime band. -/
theorem richert_cost_eq_marked_band {X t : ℕ} {a b : ℝ} (hX : 1 < X)
    (hb : 0 < b) (hRough : ∀ r ∈ t.primeFactors, (X : ℝ) ^ a < (r : ℝ)) :
    richertCost X b t =
      ∑ r ∈ t.primeFactors.filter (fun r : ℕ => (X : ℝ) ^ a < (r : ℝ) ∧ (r : ℝ) < (X : ℝ) ^ b),
        (1 - Real.log (r : ℝ) / (b * Real.log (X : ℝ))) := by
  let x : ℝ := X
  have hx : 1 < x := by change (1 : ℝ) < (X : ℝ); exact_mod_cast hX
  have hB : 0 < b * Real.log x := mul_pos hb (Real.log_pos hx)
  unfold richertCost
  rw [sum_filter]
  apply sum_congr rfl
  intro r hr
  have hrPos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hr).pos
  have hRpow := Real.rpow_pos_of_pos (zero_lt_one.trans hx) b
  by_cases hMark : (r : ℝ) < x ^ b
  · have hLog : Real.log (r : ℝ) < b * Real.log x := by
      have h := (Real.log_lt_log_iff hrPos hRpow).mpr hMark
      rwa [Real.log_rpow (zero_lt_one.trans hx)] at h
    have hNonneg : 0 ≤ 1 - Real.log (r : ℝ) / (b * Real.log x) :=
      sub_nonneg.mpr ((div_le_one hB).mpr hLog.le)
    rw [max_eq_right hNonneg, ite_eq_left ⟨hRough r hr, hMark⟩]
  · have hLog : b * Real.log x ≤ Real.log (r : ℝ) := by
      have h := Real.log_le_log hRpow (le_of_not_gt hMark)
      rwa [Real.log_rpow (zero_lt_one.trans hx)] at h
    have hNonpos : 1 - Real.log (r : ℝ) / (b * Real.log x) ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ hB).mpr (by simpa only [one_mul] using hLog))
    rw [max_eq_left hNonpos, ite_eq_right (fun h => hMark h.2)]

/-- A signed lower bound buys a count of the same indices carrying a genuine
cofactor and a third-almost-prime sixth form. -/
theorem richert_mass_le_omega_three_count {X : ℕ} {b c : ℝ} (hX : 1 < X)
    (hb : 0 < b) (hc : 0 < c) (hMargin : c ≤ 4 - 1 / b) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u.Prime ∧ u ≤ X ∧ rightOf u + 6 ≤ X ∧ Squarefree (rightOf u + 6)) :
    (∑ u ∈ S, Real.log (u : ℝ) * richertWeight X b c (rightOf u + 6)) ≤
      Real.log (X : ℝ) * ((S.filter fun u => (rightOf u + 6).primeFactorsList.length ≤ 3).card : ℝ) := by
  let Good (u : ℕ) := (rightOf u + 6).primeFactorsList.length ≤ 3
  have hWt (t : ℕ) : richertWeight X b c t ≤ 1 := by
    unfold richertWeight
    exact sub_le_self _ (div_nonneg (sum_nonneg fun _ _ => le_max_left ..) hc.le)
  calc
    _ ≤ ∑ u ∈ S, if Good u then Real.log (X : ℝ) else 0 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huP, huX, ht, hSF⟩ := hS u hu
      have hU : 0 ≤ Real.log (u : ℝ) := Real.log_natCast_nonneg u
      by_cases h : Good u
      · rw [ite_eq_left h]
        exact (mul_le_mul_of_nonneg_left (hWt _) hU).trans_eq (mul_one _)
          |>.trans (Real.log_le_log (Nat.cast_pos.mpr huP.pos) (Nat.cast_le.mpr huX))
      · rw [ite_eq_right h]
        exact mul_nonpos_of_nonneg_of_nonpos hU
          (richert_weight_nonpos_of_four hX hb hc hMargin ht hSF (by dsimp only [Good] at h; omega))
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Cauchy--Schwarz for CRT root multiplicities in the divisor remainder. -/
theorem weighted_error_cauchy (S : Finset ℕ) (R W : ℕ → ℝ) (hR : ∀ d ∈ S, 0 ≤ R d) :
    (∑ d ∈ S, W d * R d) ^ 2 ≤ (∑ d ∈ S, R d) * (∑ d ∈ S, W d ^ 2 * R d) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul S hR (fun d hd => mul_nonneg (sq_nonneg _) (hR d hd))
  intro d _
  apply le_of_eq
  ring

theorem split_modulus_unique {d₀ d₁ e₀ e₁ : ℕ} (h₀ : d₀.Coprime e₁) (h₁ : e₀.Coprime d₁)
    (h₀pos : 0 < d₀) (hProd : d₀ * d₁ = e₀ * e₁) : d₀ = e₀ ∧ d₁ = e₁ := by
  have he : d₀ ∣ e₀ := h₀.dvd_of_dvd_mul_right (hProd ▸ dvd_mul_right d₀ d₁)
  have hd : e₀ ∣ d₀ := h₁.dvd_of_dvd_mul_right (hProd.symm ▸ dvd_mul_right e₀ e₁)
  have heq := Nat.dvd_antisymm he hd
  rw [← heq] at hProd
  exact ⟨heq, Nat.eq_of_mul_eq_mul_left h₀pos hProd⟩

/-- The marked prime is outside both low prime blocks. Its modulus is
therefore charged only once in the weighted BV remainder. -/
theorem marked_split_modulus_unique {d₀ d₁ e₀ e₁ r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hMark : ¬ r ∣ e₀ * e₁) (h₀ : d₀.Coprime e₁) (h₁ : e₀.Coprime d₁)
    (h₀pos : 0 < d₀) (hProd : d₀ * d₁ * r = e₀ * e₁ * s) :
    r = s ∧ d₀ = e₀ ∧ d₁ = e₁ := by
  have hDiv : r ∣ e₀ * e₁ * s := hProd ▸ dvd_mul_left r (d₀ * d₁)
  have hEq : r = s := (Nat.prime_dvd_prime_iff_eq hr hs).mp ((hr.dvd_mul.mp hDiv).resolve_left hMark)
  rw [← hEq] at hProd
  exact ⟨hEq, split_modulus_unique h₀ h₁ h₀pos (Nat.eq_of_mul_eq_mul_right hr.pos hProd)⟩

#print axioms cofactor_shift_geometry
#print axioms omega_le_three_of_richert_pos
#print axioms cofactor_richert_certificate
#print axioms richert_cost_eq_marked_band
#print axioms richert_mass_le_omega_three_count
#print axioms weighted_error_cauchy
#print axioms marked_split_modulus_unique

end Chen39NonuniformCofactor
