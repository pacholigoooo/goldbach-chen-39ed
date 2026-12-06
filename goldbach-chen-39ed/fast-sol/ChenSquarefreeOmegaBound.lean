import ChenSquareTailLarge
import ChenForcedFiveConvolution

/-! Factor counts on the same squarefree right candidates. A divisor moment
bounds the candidates with many factors, while the forced factor-five row
shows exactly where prime pairs enter the two-factor target. -/

namespace ChenSquarefreeOmegaBound

open Finset ChenAllResidueRows ChenSquareTailLarge
open scoped Classical

abbrev omegaCount (m : ℕ) : ℕ := m.primeFactorsList.length

/-- In the forced row the two-factor test is a prime test on the cofactor. -/
theorem row47_p2_iff_prime_cofactor (j : ℕ) :
    omegaCount (150 * j + 47 + 8) ≤ 2 ↔ (30 * j + 11).Prime := by
  rw [show 150 * j + 47 + 8 = 5 * (30 * j + 11) by omega]
  exact ChenForcedFiveConvolution.five_mul_p2_iff (by omega)

/-- When the actual right summand is already prime, the forced two-factor
condition gives the prescribed affine pair of primes. -/
theorem forced_five_affine_pair_of_p2 {q : ℕ} (hq : q.Prime) (hFive : 5 ∣ q + 8)
    (hP₂ : omegaCount (q + 8) ≤ 2) :
    let u := (q + 8) / 5
    1 < u ∧ u.Prime ∧ (5 * u - 8).Prime ∧ 5 * u - 2 = q + 6 := by
  let u := (q + 8) / 5
  have hMul : 5 * u = q + 8 := Nat.mul_div_cancel' hFive
  have hu : 1 < u := by have := hq.two_le; omega
  have hpU := (ChenForcedFiveConvolution.five_mul_p2_iff hu).mp
    (show ChenForcedFiveConvolution.P2 (5 * u) by rwa [hMul])
  have hQ : 5 * u - 8 = q := by omega
  exact ⟨hu, hpU, hQ.symm ▸ hq, by omega⟩

/-- A divisor introduced by switching a shifted right form sees the two
left anchors through the corresponding shifted targets. -/
theorem shift_factor_left_dvd_iff {n q s r : ℕ} (hq : q ≤ n) (hr : r ∣ q + s) :
    (r ∣ n - q ↔ r ∣ n + s) ∧ (r ∣ n - q + 2 ↔ r ∣ n + s + 2) := by
  have add_shift (a : ℕ) : r ∣ a ↔ r ∣ a + (q + s) :=
    ⟨fun h => dvd_add h hr, fun h => by simpa using Nat.dvd_sub h hr⟩
  have h₁ : n - q + (q + s) = n + s := by omega
  have h₂ : n - q + 2 + (q + s) = n + s + 2 := by omega
  exact ⟨h₁ ▸ add_shift (n - q), h₂ ▸ add_shift (n - q + 2)⟩

private theorem card_divisors_eq_pow_omega {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ omegaCount n := by
  rw [Nat.card_divisors hn.ne_zero]
  calc
    _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by
      rw [prod_const, ← Nat.toFinset_factors, List.toFinset_card_of_nodup hn.nodup_primeFactorsList]

private theorem divisor_mean (M : ℕ) :
    (∑ j ∈ range M, ((j + 1).divisors.card : ℝ)) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hRow (j : ℕ) (hj : j ∈ range M) :
      ((j + 1).divisors.card : ℝ) = ∑ d ∈ range (M + 1), if d ∣ j + 1 then 1 else 0 := by
    have hSet : (range (M + 1)).filter (fun d => d ∣ j + 1) = (j + 1).divisors := by
      ext d
      constructor
      · intro h
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, by omega⟩
      · intro h
        have hd := Nat.dvd_of_mem_divisors h
        have hUpper := (Nat.le_of_dvd (by omega : 0 < j + 1) hd).trans (mem_range.mp hj)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd⟩
    rw [← sum_filter, hSet, sum_const, nsmul_eq_mul, mul_one]
  have hCol (d : ℕ) : (∑ j ∈ range M, if d ∣ j + 1 then (1 : ℝ) else 0) = ((M / d : ℕ) : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.card_multiples]
  have hHarmonic : (∑ d ∈ range M, 1 / ((d + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log M
  calc
    _ = ∑ j ∈ range M, ∑ d ∈ range (M + 1), if d ∣ j + 1 then (1 : ℝ) else 0 := sum_congr rfl hRow
    _ = ∑ d ∈ range (M + 1), ((M / d : ℕ) : ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl (fun d _ => hCol d)
    _ ≤ ∑ d ∈ range (M + 1), (M : ℝ) / (d : ℝ) := by
      apply sum_le_sum
      intro d _
      by_cases hd : d = 0
      · simp [hd]
      · apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).mpr
        exact_mod_cast Nat.div_mul_le_self M d
    _ = (M : ℝ) * ∑ d ∈ range M, 1 / ((d + 1 : ℕ) : ℝ) := by
      rw [sum_range_succ', mul_sum]
      simp only [Nat.cast_zero, div_zero, add_zero, mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHarmonic (Nat.cast_nonneg M)

noncomputable def squarefreeOmegaTail (M K : ℕ) : Finset ℕ :=
  (Icc 1 M).filter fun t => Squarefree t ∧ K ≤ omegaCount t

/-- The divisor moment bounds the squarefree integers with at least `K` factors. -/
theorem squarefree_omega_tail_card_le (M K : ℕ) :
    ((squarefreeOmegaTail M K).card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) / (2 : ℝ) ^ K := by
  let S := squarefreeOmegaTail M K
  let f (t : ℕ) := t - 1
  have hf : Set.InjOn f S := by
    intro a ha b hb he
    have haPos := (mem_Icc.mp (mem_filter.mp (show a ∈ S from ha)).1).1
    have hbPos := (mem_Icc.mp (mem_filter.mp (show b ∈ S from hb)).1).1
    dsimp only [f] at he
    omega
  have hImage : S.image f ⊆ range M := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    obtain ⟨hPos, hTop⟩ := mem_Icc.mp (mem_filter.mp ht).1
    exact mem_range.mpr (by dsimp only [f]; omega)
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mpr
  calc
    _ = ∑ _t ∈ S, (2 : ℝ) ^ K := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ S, (t.divisors.card : ℝ) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hSq, hOmega⟩ := (mem_filter.mp ht).2
      rw [card_divisors_eq_pow_omega hSq, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hOmega
    _ = ∑ j ∈ S.image f, ((j + 1).divisors.card : ℝ) := by
      rw [sum_image hf]
      apply sum_congr rfl
      intro t ht
      have hPos := (mem_Icc.mp (mem_filter.mp ht).1).1
      rw [show f t + 1 = t by dsimp only [f]; omega]
    _ ≤ ∑ j ∈ range M, ((j + 1).divisors.card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := divisor_mean M

theorem omega_count_le_stripFive_add_one {t : ℕ} (ht : 0 < t) :
    omegaCount t ≤ omegaCount (stripFive t) + 1 := by
  by_cases hFive : 5 ∣ t
  · have hPos := Nat.pos_of_dvd_of_pos (stripFive_dvd t) ht
    rw [stripFive, ite_eq_left hFive] at hPos ⊢
    have h := (Nat.perm_primeFactorsList_mul (a := 5) (b := t / 5) (by decide) hPos.ne').length_eq
    rw [Nat.mul_div_cancel' hFive, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at h
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h
    change t.primeFactorsList.length ≤ (t / 5).primeFactorsList.length + 1
    omega
  · simp only [stripFive, ite_eq_right hFive, Nat.le_add_right]

private theorem omega_tail_card_of_injOn {S : Finset ℕ} {M K : ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f S)
    (hRange : ∀ q ∈ S, 1 ≤ f q ∧ f q ≤ M ∧ Squarefree (f q) ∧ K ≤ omegaCount (f q)) :
    (S.card : ℝ) ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) / (2 : ℝ) ^ K := by
  refine (Nat.cast_le.mpr ?_).trans (squarefree_omega_tail_card_le M K)
  apply card_le_card_of_injOn f
  · intro q hq
    obtain ⟨hPos, hUpper, hSquare, hOmega⟩ := hRange q hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hPos, hUpper⟩, hSquare, hOmega⟩
  · exact hf

def RightOmegaHeavy (K q : ℕ) : Prop :=
  K ≤ omegaCount (q + 6) ∨ K ≤ omegaCount (stripFive (q + 8))

theorem right_omega_bounds_of_not_heavy {K q : ℕ} (hq : ¬ RightOmegaHeavy K q) :
    omegaCount (q + 6) < K ∧ omegaCount (q + 8) ≤ K := by
  have h₆ := not_le.mp (fun h => hq (Or.inl h))
  have h₈ : omegaCount (stripFive (q + 8)) < K := not_le.mp (fun h => hq (Or.inr h))
  exact ⟨h₆, (omega_count_le_stripFive_add_one (by omega)).trans (by omega)⟩

set_option maxHeartbeats 600000 in
/-- Uniformly for a candidate set with squarefree shifted values, at most
three divisor-moment tails need to be removed to bound both factor counts. -/
theorem right_omega_tail_card_le {X K : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q ≤ 2 * X ∧ Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8))) :
    (((Q.filter (RightOmegaHeavy K)).card) : ℝ) ≤
      3 * ((2 * X + 8 : ℕ) : ℝ) * (1 + Real.log ((2 * X + 8 : ℕ) : ℝ)) / (2 : ℝ) ^ K := by
  let M := 2 * X + 8
  let S₆ := Q.filter (fun q => K ≤ omegaCount (q + 6))
  let T := Q.filter (fun q => K ≤ omegaCount (stripFive (q + 8)))
  let S₅ := T.filter (fun q => 5 ∣ q + 8)
  let S₀ := T.filter (fun q => ¬ 5 ∣ q + 8)
  let D := (M : ℝ) * (1 + Real.log (M : ℝ)) / (2 : ℝ) ^ K
  have h₆ : (S₆.card : ℝ) ≤ D := by
    apply omega_tail_card_of_injOn (fun q => q + 6)
    · intro a _ b _ he
      exact Nat.add_right_cancel he
    · intro q hq
      obtain ⟨hqQ, hOmega⟩ := mem_filter.mp hq
      obtain ⟨hTop, hSq, _⟩ := hQ q hqQ
      exact ⟨by omega, by dsimp only [M]; omega, hSq, hOmega⟩
  have hStrip (q : ℕ) (hq : q ∈ T) :
      1 ≤ stripFive (q + 8) ∧ stripFive (q + 8) ≤ M ∧
        Squarefree (stripFive (q + 8)) ∧ K ≤ omegaCount (stripFive (q + 8)) := by
    obtain ⟨hqQ, hOmega⟩ := mem_filter.mp hq
    obtain ⟨hTop, _, hSq⟩ := hQ q hqQ
    have hDiv := stripFive_dvd (q + 8)
    have hPos : 0 < q + 8 := by omega
    exact ⟨Nat.pos_of_dvd_of_pos hDiv hPos,
      (Nat.le_of_dvd hPos hDiv).trans (by dsimp only [M]; omega), hSq, hOmega⟩
  have h₅ : (S₅.card : ℝ) ≤ D := by
    apply omega_tail_card_of_injOn (fun q => stripFive (q + 8))
    · intro a ha b hb he
      have haFive := (mem_filter.mp (show a ∈ S₅ from ha)).2
      have hbFive := (mem_filter.mp (show b ∈ S₅ from hb)).2
      change stripFive (a + 8) = stripFive (b + 8) at he
      simp only [stripFive, ite_eq_left haFive, ite_eq_left hbFive] at he
      have hTimes := congrArg (fun u : ℕ => 5 * u) he
      change 5 * ((a + 8) / 5) = 5 * ((b + 8) / 5) at hTimes
      rw [Nat.mul_div_cancel' haFive, Nat.mul_div_cancel' hbFive] at hTimes
      omega
    · exact fun q hq => hStrip q (mem_filter.mp hq).1
  have h₀ : (S₀.card : ℝ) ≤ D := by
    apply omega_tail_card_of_injOn (fun q => stripFive (q + 8))
    · intro a ha b hb he
      have haFive := (mem_filter.mp (show a ∈ S₀ from ha)).2
      have hbFive := (mem_filter.mp (show b ∈ S₀ from hb)).2
      change stripFive (a + 8) = stripFive (b + 8) at he
      simp only [stripFive, ite_eq_right haFive, ite_eq_right hbFive] at he
      omega
    · exact fun q hq => hStrip q (mem_filter.mp hq).1
  have hSub : Q.filter (RightOmegaHeavy K) ⊆ S₆ ∪ S₅ ∪ S₀ := by
    intro q hq
    obtain ⟨hqQ, hqBad⟩ := mem_filter.mp hq
    rcases hqBad with hSix | hEight
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hqQ, hSix⟩))
    · have hT : q ∈ T := mem_filter.mpr ⟨hqQ, hEight⟩
      by_cases hFive : 5 ∣ q + 8
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hT, hFive⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hT, hFive⟩)
  calc
    _ ≤ (S₆.card : ℝ) + (S₅.card : ℝ) + (S₀.card : ℝ) := by
      exact_mod_cast (card_le_card hSub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    _ ≤ 3 * D := by linarith only [h₆, h₅, h₀]
    _ = _ := by dsimp only [D, M]; ring

/-- A logarithm-of-logarithm cutoff defined with a discrete binary logarithm. -/
noncomputable def omegaLimit (M : ℕ) : ℕ :=
  (Nat.log 2 ⌈1 + Real.log (M : ℝ)⌉₊ + 1) * 6

theorem omegaLimit_upper {M : ℕ} (hM : 0 < M) :
    (omegaLimit M : ℝ) ≤ 6 * (1 + Real.log (2 + Real.log (M : ℝ)) / Real.log 2) := by
  let A := ⌈1 + Real.log (M : ℝ)⌉₊
  have hLog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hA : 0 < A := Nat.ceil_pos.mpr (by linarith)
  have hR : (A : ℝ) ≤ 2 + Real.log (M : ℝ) := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log (M : ℝ) by linarith)).le
    change (A : ℝ) ≤ 1 + Real.log (M : ℝ) + 1 at h
    linarith only [h]
  have hPow : (2 : ℝ) ^ Nat.log 2 A ≤ (A : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hA.ne'
  have hNat := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hPow
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBound : (Nat.log 2 A : ℝ) ≤ Real.log (2 + Real.log (M : ℝ)) / Real.log 2 :=
    (le_div_iff₀ h₂).mpr (hNat.trans (Real.log_le_log (Nat.cast_pos.mpr hA) hR))
  calc
    _ = 6 * (1 + (Nat.log 2 A : ℝ)) := by dsimp only [omegaLimit, A]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hBound) (by norm_num)

private theorem log_pow_le_two_pow_omegaLimit {M : ℕ} (hM : 0 < M) :
    (1 + Real.log (M : ℝ)) ^ 6 ≤ (2 : ℝ) ^ omegaLimit M := by
  let A := ⌈1 + Real.log (M : ℝ)⌉₊
  have h₀ : 0 ≤ 1 + Real.log (M : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hM))
  have h₁ : 1 + Real.log (M : ℝ) ≤ (A : ℝ) := Nat.le_ceil _
  have h₂ : (A : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 A + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) A).le
  rw [omegaLimit, pow_mul]
  exact pow_le_pow_left₀ h₀ (h₁.trans h₂) 6

theorem right_omega_logarithmic_tail {X : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q ≤ 2 * X ∧ Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8))) :
    (((Q.filter (RightOmegaHeavy (omegaLimit (2 * X + 8)))).card) : ℝ) ≤
      3 * ((2 * X + 8 : ℕ) : ℝ) / (1 + Real.log ((2 * X + 8 : ℕ) : ℝ)) ^ 5 := by
  let M := 2 * X + 8
  let L := 1 + Real.log (M : ℝ)
  have hM : 0 < M := by dsimp only [M]; omega
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (Nat.one_le_cast.mpr hM))
  calc
    _ ≤ 3 * (M : ℝ) * L / (2 : ℝ) ^ omegaLimit M := right_omega_tail_card_le hQ
    _ ≤ 3 * (M : ℝ) * L / L ^ 6 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL 6) (log_pow_le_two_pow_omegaLimit hM)
    _ = _ := by
      change 3 * (M : ℝ) * L / L ^ 6 = 3 * (M : ℝ) / L ^ 5
      field_simp [hL.ne']

/-- The candidate lower bound loses only the logarithmic divisor-moment
error when imposing both shifted factor-count cutoffs on the same `q`. -/
theorem simultaneous_omega_card_lower {X : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q ≤ 2 * X ∧ Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8))) :
    let M := 2 * X + 8
    let K := omegaLimit M
    (Q.card : ℝ) - 3 * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ 5 ≤
      (((Q.filter (fun q => omegaCount (q + 6) < K ∧ omegaCount (q + 8) ≤ K)).card) : ℝ) := by
  let M := 2 * X + 8
  let K := omegaLimit M
  let B := Q.filter (RightOmegaHeavy K)
  let G := Q.filter (fun q => ¬ RightOmegaHeavy K q)
  have hSplit : (B.card : ℝ) + (G.card : ℝ) = (Q.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := Q) (RightOmegaHeavy K)
  have hBad : (B.card : ℝ) ≤ 3 * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ 5 :=
    right_omega_logarithmic_tail hQ
  have hGood : G ⊆ Q.filter (fun q => omegaCount (q + 6) < K ∧ omegaCount (q + 8) ≤ K) := by
    intro q hq
    obtain ⟨hIn, hNot⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hIn, right_omega_bounds_of_not_heavy hNot⟩
  exact (show (Q.card : ℝ) - 3 * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ 5 ≤ (G.card : ℝ) by
    linarith only [hSplit, hBad]).trans (Nat.cast_le.mpr (card_le_card hGood))

#print axioms row47_p2_iff_prime_cofactor
#print axioms forced_five_affine_pair_of_p2
#print axioms shift_factor_left_dvd_iff
#print axioms squarefree_omega_tail_card_le
#print axioms right_omega_bounds_of_not_heavy
#print axioms right_omega_tail_card_le
#print axioms right_omega_logarithmic_tail
#print axioms omegaLimit_upper
#print axioms simultaneous_omega_card_lower

end ChenSquarefreeOmegaBound
