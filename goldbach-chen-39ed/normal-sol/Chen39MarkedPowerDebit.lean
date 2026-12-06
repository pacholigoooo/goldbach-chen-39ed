import Chen39MarkedDivisorAudit

/-! Proper-prime-power error for the signed divisor sum in the original residue class. -/

namespace Chen39MarkedPowerDebit

open ArithmeticFunction Filter Finset Sol39Chen Chen39MarkedDivisorAudit
open scoped Classical Topology

private theorem square_ne_five_mod_six (p : ℕ) : p ^ 2 % 6 ≠ 5 := by
  rw [Nat.pow_mod]
  have hp : p % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : p % 6 <;> decide

private theorem prime_large_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_contra! hbad
  have h₃ : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime hp).mp h₃ with h' | h' <;> omega

private theorem prime_not_two_in_even_sum {n p q : ℕ}
    (hn : n % 6 = 4) (hlarge : 4 < n) (hsum : p + q = n)
    (hq : q.Prime) : p ≠ 2 := by
  intro hp₂
  have hq₂ : q ≠ 2 := by omega
  have := Nat.odd_iff.mp (hq.odd_of_ne_two hq₂)
  omega

private theorem marked_residue_or_three {n q : ℕ} (hn : n % 6 = 4) (hlarge : 4 < n)
    (hq : q ∈ marked n) : q = 3 ∨ q = n - 3 ∨ (q + 6) % 6 = 5 := by
  obtain ⟨hRange, hLeft, hRight, _⟩ := mem_filter.mp hq
  have hle : q ≤ n := Nat.le_of_lt_succ (mem_range.mp hRange)
  have hsum : (n - q) + q = n := Nat.sub_add_cancel hle
  have hp₂ := prime_not_two_in_even_sum hn hlarge hsum hRight.1
  have hq₂ := prime_not_two_in_even_sum hn hlarge (by omega : q + (n - q) = n) hLeft.1
  by_cases hq₃ : q = 3
  · exact Or.inl hq₃
  by_cases hp₃ : n - q = 3
  · exact Or.inr (Or.inl (by omega))
  have hp₅ := prime_large_mod_six hLeft.1 (by have := hLeft.1.two_le; omega)
  have hq₅ := prime_large_mod_six hRight.1 (by have := hRight.1.two_le; omega)
  exact Or.inr (Or.inr (by omega))

private theorem log_le_rpow_div {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log x ≤ x ^ t / t := by
  apply (le_div_iff₀ ht).2
  rw [mul_comm, ← Real.log_rpow hx]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans
    (sub_le_self _ zero_le_one)

private noncomputable def fifthProperMass (Y : ℕ) : ℝ :=
  ∑ r ∈ (Ioc 0 Y).filter (fun r => r % 6 = 5 ∧ ¬r.Prime), vonMangoldt r

private theorem fifth_proper_mass_le_tail (Y : ℕ) :
    fifthProperMass Y ≤
      ∑ k ∈ Icc 3 ⌊Real.log (Y : ℝ) / Real.log 2⌋₊,
        Chebyshev.theta ((Y : ℝ) ^ ((1 : ℝ) / k)) := by
  let f : ℕ → ℝ := fun r => if r % 6 = 5 ∧ ¬r.Prime then vonMangoldt r else 0
  have hFilter : fifthProperMass Y = ∑ r ∈ (Ioc 0 Y).filter IsPrimePow, f r := by
    rw [fifthProperMass, sum_filter, sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases hr : IsPrimePow r
    · simp [f, hr]
    · simp [f, hr, vonMangoldt_eq_zero_iff.mpr hr]
  have hPow := Chebyshev.sum_PrimePow_eq_sum_sum f (by positivity : (0 : ℝ) ≤ Y)
  simp only [Nat.floor_natCast] at hPow
  rw [hFilter, hPow]
  let K := ⌊Real.log (Y : ℝ) / Real.log 2⌋₊
  calc
    _ ≤ ∑ k ∈ Icc 1 K,
        if 3 ≤ k then Chebyshev.theta ((Y : ℝ) ^ ((1 : ℝ) / k)) else 0 := by
      apply sum_le_sum
      intro k hk
      by_cases h3 : 3 ≤ k
      · rw [ite_eq_left h3, Chebyshev.theta]
        apply sum_le_sum
        intro p hp
        have hp' := (mem_filter.mp hp).2
        have hv : vonMangoldt (p ^ k) = Real.log p := by
          rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp']
        by_cases ht : p ^ k % 6 = 5 ∧ ¬(p ^ k).Prime
        · simp [f, ht, hv]
        · simp [f, ht, Real.log_natCast_nonneg]
      · rw [ite_eq_right h3]
        apply le_of_eq
        apply sum_eq_zero
        intro p hp
        have hp' := (mem_filter.mp hp).2
        have hk' := (mem_Icc.mp hk).1
        interval_cases k
        · simp [f, hp']
        · simp [f, square_ne_five_mod_six]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext k
      simp [K]
      omega

private theorem fifth_proper_mass_le (Y : ℕ) (hY : 1 ≤ Y) :
    fifthProperMass Y ≤ 25 * Real.log 4 * (Y : ℝ) ^ (1 / 3 : ℝ) := by
  let y : ℝ := Y
  let K := ⌊Real.log y / Real.log 2⌋₊
  have hy : 1 ≤ y := Nat.one_le_cast.mpr hY
  have hy₀ : 0 < y := by positivity
  have hK : (K : ℝ) ≤ Real.log y / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hy) (Real.log_nonneg (by norm_num)))
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₄ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h₁₂ : Real.log y ≤ 12 * y ^ (1 / 12 : ℝ) := by
    have h := log_le_rpow_div hy₀ (by norm_num : (0 : ℝ) < 1 / 12)
    linarith
  calc
    fifthProperMass Y ≤
        ∑ k ∈ Icc 3 K, Chebyshev.theta (y ^ ((1 : ℝ) / k)) := fifth_proper_mass_le_tail Y
    _ ≤ ∑ k ∈ insert 3 (Icc 4 K), Chebyshev.theta (y ^ ((1 : ℝ) / k)) :=
      sum_le_sum_of_subset_of_nonneg (by intro k hk; simp at hk ⊢; omega)
        (fun _ _ _ => Chebyshev.theta_nonneg _)
    _ = Chebyshev.theta (y ^ (1 / 3 : ℝ)) +
        ∑ k ∈ Icc 4 K, Chebyshev.theta (y ^ ((1 : ℝ) / k)) := by
      rw [sum_insert (by simp : 3 ∉ Icc 4 K)]
      norm_num
    _ ≤ Real.log 4 * y ^ (1 / 3 : ℝ) +
        (K : ℝ) * (Real.log 4 * y ^ (1 / 4 : ℝ)) := by
      apply add_le_add (Chebyshev.theta_le_log4_mul_x (by positivity))
      apply (sum_le_sum (g := fun _ => Real.log 4 * y ^ (1 / 4 : ℝ)) ?_).trans
      · rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show (Icc 4 K).card ≤ K by rw [Nat.card_Icc]; omega)
      · intro k hk
        have h4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        apply (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hy (one_div_le_one_div_of_le (by norm_num) h4)
    _ ≤ Real.log 4 * y ^ (1 / 3 : ℝ) +
        (Real.log y / Real.log 2) * (Real.log 4 * y ^ (1 / 4 : ℝ)) := by gcongr
    _ ≤ 25 * Real.log 4 * y ^ (1 / 3 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h₁₂ (Real.rpow_nonneg hy₀.le (1 / 4 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hy₀, show (1 / 12 : ℝ) + 1 / 4 = 1 / 3 by norm_num] at hmul
      have htail : (Real.log y / Real.log 2) * (Real.log 4 * y ^ (1 / 4 : ℝ)) =
          2 * (Real.log y * y ^ (1 / 4 : ℝ)) := by
        rw [hlog₄]
        field_simp
      rw [htail]
      have hlog₄_ge : (1 : ℝ) ≤ Real.log 4 := by
        have h := Real.log_two_gt_d9
        rw [hlog₄]
        linarith
      have hc := mul_le_mul_of_nonneg_right hlog₄_ge (Real.rpow_nonneg hy₀.le (1 / 3 : ℝ))
      nlinarith only [hmul, hc]

noncomputable def primeMass (n : ℕ) : ℝ :=
  ∑ q ∈ (marked n).filter (fun q => (q + 6).Prime), Real.log (q + 6 : ℕ)

noncomputable def properMass (n : ℕ) : ℝ :=
  ∑ q ∈ (marked n).filter (fun q => ¬(q + 6).Prime), vonMangoldt (q + 6)

theorem split_prime_add_proper (n D : ℕ) :
    markedShort n D + markedLong n D = primeMass n + properMass n := by
  rw [marked_split, primeMass, properMass, ← sum_filter_add_sum_filter_not
    (s := marked n) (p := fun q => (q + 6).Prime) (f := fun q => vonMangoldt (q + 6))]
  congr 1
  apply sum_congr rfl
  intro q hq
  exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hq).2

theorem properMass_le_cube (n : ℕ) (hn : n % 6 = 4) (hlarge : 4 < n) :
    properMass n ≤ (25 * Real.log 4 + 6) * ((n + 6 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
  let Y := n + 6
  let Q := (marked n).filter (fun q => ¬(q + 6).Prime)
  let R := (Ioc 0 Y).filter (fun r => r % 6 = 5 ∧ ¬r.Prime)
  let E : Finset ℕ := {3 + 6, (n - 3) + 6}
  have hSub : Q.image (fun q => q + 6) ⊆ R ∪ E := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    obtain ⟨hMarked, hNP⟩ := mem_filter.mp hq
    rcases marked_residue_or_three hn hlarge hMarked with h | h | h
    · simp [E, h]
    · simp [E, h]
    · have hwin := mem_range.mp (mem_filter.mp hMarked).1
      apply mem_union_left
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), h, hNP⟩
  have hY : 1 ≤ Y := by omega
  have hy : 0 < (Y : ℝ) := by positivity
  calc
    properMass n = ∑ r ∈ Q.image (fun q => q + 6), vonMangoldt r := by
      symm
      exact sum_image (fun a _ b _ he => by omega)
    _ ≤ ∑ r ∈ R ∪ E, vonMangoldt r :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ (∑ r ∈ R, vonMangoldt r) + ∑ r ∈ E, vonMangoldt r := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => vonMangoldt_nonneg))
    _ ≤ fifthProperMass Y + 2 * Real.log Y := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _ ∈ E, Real.log (Y : ℝ) := by
          apply sum_le_sum
          intro r hr
          have hle : r ≤ Y := by simp [E] at hr; omega
          have hp : 0 < r := by simp [E] at hr; omega
          exact vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hle))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
          exact_mod_cast (show E.card ≤ 2 from (card_insert_le _ _).trans (by simp))
    _ ≤ _ := by
      have hR := fifth_proper_mass_le Y hY
      have hLog := log_le_rpow_div hy (by norm_num : (0 : ℝ) < 1 / 3)
      change _ ≤ (25 * Real.log 4 + 6) * (Y : ℝ) ^ (1 / 3 : ℝ)
      linarith

theorem signed_sum_on_failure_le_cube {n D : ℕ} (hn : n % 6 = 4) (hlarge : 4 < n)
    (hFail : ¬HasRepresentation n) :
    markedShort n D + markedLong n D ≤
      (25 * Real.log 4 + 6) * ((n + 6 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by
  have hZero : primeMass n = 0 := by
    apply sum_eq_zero
    intro q hq
    rcases mem_filter.mp hq with ⟨hMarked, hPrime⟩
    exact (hFail ((representation_iff_prime_in_marked n).mpr ⟨q, hMarked, hPrime⟩)).elim
  rw [split_prime_add_proper, hZero, zero_add]
  exact properMass_le_cube n hn hlarge

noncomputable def lowTargets (β : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
    markedLong n (cubicCutoff X) ≤ -markedShort n (cubicCutoff X) + (X : ℝ) ^ β

def LongEstimateAt (β : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((lowTargets β X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_long_estimate_above_cube {β : ℝ} (hβ : 1 / 3 < β)
    (h : LongEstimateAt β) : FrozenRightBound := by
  obtain ⟨δ, C, hδ, hδ', hC, X₀, hLow⟩ := h
  let K : ℝ := 25 * Real.log 4 + 6
  have hK : 0 ≤ K := by positivity
  have hGrow := (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨δ, C, hδ, hδ', hC, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (5 : ℕ),
    hGrow.eventually_ge_atTop (2 * K)] with X hX hFive hEnough
  refine (Nat.cast_le.mpr (card_le_card (t := lowTargets β X) ?_)).trans (hLow X hX)
  intro n hn
  obtain ⟨hWin, hMod, hFail⟩ := mem_filter.mp hn
  have hBounds := mem_Icc.mp hWin
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY : ((n + 6 : ℕ) : ℝ) ≤ 8 * (X : ℝ) := by
    exact_mod_cast (show n + 6 ≤ 8 * X by omega)
  have hCut : K * ((n + 6 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ β := by
    calc
      _ ≤ K * (8 * (X : ℝ)) ^ (1 / 3 : ℝ) := by gcongr
      _ = (2 * K) * (X : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hXpos.le,
          show (8 : ℝ) ^ (1 / 3 : ℝ) = 2 by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num]
        ring
      _ ≤ (X : ℝ) ^ (β - 1 / 3) * (X : ℝ) ^ (1 / 3 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hEnough (by positivity)
      _ = _ := by rw [← Real.rpow_add hXpos, sub_add_cancel]
  have hPower := signed_sum_on_failure_le_cube (D := cubicCutoff X) hMod (by omega) hFail
  exact mem_filter.mpr ⟨hWin, hMod, by linarith only [hCut, hPower]⟩

#print axioms split_prime_add_proper
#print axioms signed_sum_on_failure_le_cube
#print axioms frozen_of_long_estimate_above_cube

end Chen39MarkedPowerDebit
