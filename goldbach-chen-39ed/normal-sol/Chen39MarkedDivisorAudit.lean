import GapSixNecessary

/-! The divisor cut with the actual marks for the left summand and both Chen shifts. -/

namespace Chen39MarkedDivisorAudit

open ArithmeticFunction Filter Finset Sol39Chen
open scoped Classical Topology

noncomputable def marked (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q => ChenPrime (n - q) ∧ ChenPrime q ∧
    (q + 8).primeFactorsList.length ≤ 2

theorem representation_iff_prime_in_marked (n : ℕ) :
    HasRepresentation n ↔ ∃ q ∈ marked n, (q + 6).Prime := by
  constructor
  · rintro ⟨p, hp, hLeft, hRight, hSix⟩
    have hp' := mem_range.mp hp
    refine ⟨n - p, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hRight, hSix.2⟩, hSix.1⟩
    simpa only [show n - (n - p) = p by omega] using hLeft
  · rintro ⟨q, hq, hSix⟩
    obtain ⟨hRange, hLeft, hRight, hPlusEight⟩ := mem_filter.mp hq
    have hq' := mem_range.mp hRange
    refine ⟨n - q, mem_range.mpr (by omega), hLeft, ?_⟩
    rw [show n - (n - q) = q by omega]
    exact ⟨hRight, hSix, hPlusEight⟩

noncomputable def logMobius (d : ℕ) : ℝ := -(ArithmeticFunction.moebius d : ℝ) * Real.log d

noncomputable def markedShort (n D : ℕ) : ℝ :=
  ∑ q ∈ marked n, ∑ d ∈ (q + 6).divisors.filter (fun d => d ≤ D), logMobius d

noncomputable def markedLong (n D : ℕ) : ℝ :=
  ∑ q ∈ marked n, ∑ d ∈ (q + 6).divisors.filter (fun d => D < d), logMobius d

theorem marked_split (n D : ℕ) :
    markedShort n D + markedLong n D = ∑ q ∈ marked n, vonMangoldt (q + 6) := by
  rw [markedShort, markedLong, ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [show (q + 6).divisors.filter (fun d => D < d) =
    (q + 6).divisors.filter (fun d => ¬d ≤ D) by simp only [Nat.not_le]]
  rw [sum_filter_add_sum_filter_not]
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := q + 6)
  simpa only [logMobius, neg_mul, sum_neg_distrib, ArithmeticFunction.log_apply, neg_neg] using
    congrArg Neg.neg h

/-- Every true failure leaves at most the proper-prime-power contamination after the cut. -/
theorem marked_split_on_failure : ∃ K : ℝ, 0 < K ∧ ∀ n D : ℕ, ¬HasRepresentation n →
    markedShort n D + markedLong n D ≤ K * Real.sqrt ((n + 6 : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro n D hFail
  let S := (Ioc 0 (n + 6)).filter fun t => ¬t.Prime
  have hSub : (marked n).image (fun q => q + 6) ⊆ S := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    have hqBound := mem_range.mp (mem_filter.mp hq).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), fun hp =>
      hFail ((representation_iff_prime_in_marked n).mpr ⟨q, hq, hp⟩)⟩
  calc
    markedShort n D + markedLong n D = ∑ q ∈ marked n, vonMangoldt (q + 6) := marked_split n D
    _ = ∑ t ∈ (marked n).image (fun q => q + 6), vonMangoldt t := by
      symm
      exact sum_image (fun a _ b _ hab => by omega)
    _ ≤ ∑ t ∈ S, vonMangoldt t :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => vonMangoldt_nonneg)
    _ = Chebyshev.psi ((n + 6 : ℕ) : ℝ) - Chebyshev.theta ((n + 6 : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    _ ≤ C * Real.sqrt ((n + 6 : ℕ) : ℝ) := hC _
    _ ≤ max 1 C * Real.sqrt ((n + 6 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

noncomputable def cubicCutoff (X : ℕ) : ℕ := ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊

noncomputable def lowMarkedSums (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
    markedLong n (cubicCutoff X) ≤ -markedShort n (cubicCutoff X) + (X : ℝ) ^ (3 / 4 : ℝ)

def MarkedLongEstimate : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((lowMarkedSums X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

/-- A lower-tail estimate on the specified signed sum, uniformly over targets, is a
    sufficient analytic input for 39ed. -/
theorem frozen_of_marked_long_estimate (h : MarkedLongEstimate) : FrozenRightBound := by
  obtain ⟨K, hK, hPow⟩ := marked_split_on_failure
  obtain ⟨δ, C, hδ, hδ', hC, X₀, hLow⟩ := h
  have hGrow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨δ, C, hδ, hδ', hC, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (1 : ℕ),
    hGrow.eventually_ge_atTop (3 * K)] with X hX hOne hEnough
  refine (Nat.cast_le.mpr (card_le_card (t := lowMarkedSums X) ?_)).trans (hLow X hX)
  intro n hn
  obtain ⟨hWin, hMod, hFail⟩ := mem_filter.mp hn
  have hUpper := (mem_Icc.mp hWin).2
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRoot : Real.sqrt ((n + 6 : ℕ) : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by
    have hN : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hUpper
    have hX₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hOne
    calc
      Real.sqrt ((n + 6 : ℕ) : ℝ) ≤ Real.sqrt (9 * (X : ℝ)) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      _ = 3 * Real.sqrt (X : ℝ) := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num
  have hBound : K * Real.sqrt ((n + 6 : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      _ ≤ (3 * K) * Real.sqrt (X : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hRoot hK.le
        linarith only [hmul]
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_right hEnough (Real.sqrt_nonneg _)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
        norm_num
  exact mem_filter.mpr ⟨hWin, hMod, by linarith only [hBound, hPow n (cubicCutoff X) hFail]⟩

#print axioms marked_split
#print axioms marked_split_on_failure
#print axioms frozen_of_marked_long_estimate

end Chen39MarkedDivisorAudit
