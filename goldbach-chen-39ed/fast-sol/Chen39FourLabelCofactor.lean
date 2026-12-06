import Chen39AsymptoticSieveSign

/-! A nine-factor deletion on the four-label right stock, and a clipped
signed detector whose summands stay bounded by four. -/

namespace Chen39FourLabelCofactor

open Finset ArithmeticFunction
open Chen39AsymptoticSieveSign (divisorBand incidenceCount)
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

def omitOneLabels (P : Finset ℕ) : Finset ℕ :=
  P.image fun z => ∏ p ∈ P.erase z, p

theorem card_omitOneLabels (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (omitOneLabels P).card = P.card := by
  apply Finset.card_image_of_injOn
  intro z hz w hw h
  have hPz := Finset.mul_prod_erase P id hz
  have hPw := Finset.mul_prod_erase P id hw
  have hPos : 0 < ∏ p ∈ P.erase w, p :=
    Finset.prod_pos fun p hp => (hP p (Finset.erase_subset _ _ hp)).pos
  apply Nat.eq_of_mul_eq_mul_right hPos
  simpa only [id_eq, h] using hPz.trans hPw.symm

/-- The nine smallest distinct factors lie in one power band and their
combined exponent is at least 0.17. -/
def ninePrefixDebit (X q : ℕ) : Prop :=
  let t := q + 6
  t.primeFactorsList.length = 11 ∧ ∃ P : Finset ℕ,
    P.card = 9 ∧ P ⊆ t.primeFactors ∧
    (∀ p ∈ P, ∀ v ∈ t.primeFactors, v ∉ P → p < v) ∧
    (∀ p ∈ P, (X : ℝ) ^ (1 / 200 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ)) ∧
    (X : ℝ) ^ (17 / 100 : ℝ) ≤ ∏ p ∈ P, (p : ℝ)

theorem nine_prefix_short_labels {X q : ℕ} (hX : 1 < X) (hq : ninePrefixDebit X q) :
    ∃ P : Finset ℕ, P.card = 9 ∧ P ⊆ (q + 6).primeFactors ∧
      (∀ p ∈ P, (X : ℝ) ^ (1 / 200 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ)) ∧
      (omitOneLabels P).card = 9 ∧ ∀ D ∈ omitOneLabels P,
        D ∣ q + 6 ∧ (X : ℝ) ^ (29 / 200 : ℝ) ≤ (D : ℝ) ∧ (D : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
  obtain ⟨_, P, hCard, hP, _, hBounds, hProd⟩ := hq
  have hPr (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors (hP hp)
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := zero_lt_one.trans hXr
  refine ⟨P, hCard, hP, hBounds, (card_omitOneLabels P hPr).trans hCard, ?_⟩
  intro D hD
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
  have hSub : P.erase z ⊆ P := Finset.erase_subset z P
  have hSize : (P.erase z).card = 8 := by rw [Finset.card_erase_of_mem hz, hCard]
  refine ⟨(Finset.prod_dvd_prod_of_subset _ _ id (hSub.trans hP)).trans
    (Nat.prod_primeFactors_dvd (q + 6)), ?_, ?_⟩
  · have hMul := Finset.mul_prod_erase P (fun p : ℕ => (p : ℝ)) hz
    have hFactor : (X : ℝ) ^ (1 / 40 : ℝ) * (X : ℝ) ^ (29 / 200 : ℝ) =
        (X : ℝ) ^ (17 / 100 : ℝ) := by
      rw [← Real.rpow_add hXp]
      congr 1
      norm_num
    rw [Nat.cast_prod]
    apply le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hXp (1 / 40))
    calc
      _ = (X : ℝ) ^ (17 / 100 : ℝ) := hFactor
      _ ≤ (z : ℝ) * ∏ p ∈ P.erase z, (p : ℝ) := hProd.trans_eq hMul.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hBounds z hz).2
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ P.erase z, (X : ℝ) ^ (1 / 40 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp => (hBounds p (hSub hp)).2
      _ = (X : ℝ) ^ (1 / 5 : ℝ) := by
        rw [Finset.prod_const, hSize, ← Real.rpow_natCast, ← Real.rpow_mul hXp.le]
        congr 1
        norm_num

theorem nine_prefix_incidence {X q : ℕ} (hX : 1 < X) (hq : ninePrefixDebit X q) :
    9 ≤ incidenceCount X (q + 6) := by
  obtain ⟨P, _, _, _, hCard, hLabels⟩ := nine_prefix_short_labels hX hq
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  rw [← hCard]
  apply card_le_card
  intro D hD
  obtain ⟨hDiv, hLo, hHi⟩ := hLabels D hD
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hDiv, by omega⟩,
    (Real.rpow_lt_rpow_of_exponent_lt hXr (by norm_num : (1 / 7 : ℝ) < 29 / 200)).trans_le hLo,
    hHi.trans (Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 3))⟩

def clippedIncidence (X t : ℕ) : ℕ := min 4 (incidenceCount X t)

def clippedSigned (X : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ t ∈ A, (moebius t : ℝ) * (clippedIncidence X t : ℝ)

theorem clipped_detector (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 4 ≤ incidenceCount X t) :
    (A.card : ℝ) + clippedSigned X A / 4 ≤
      2 * ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by
  unfold clippedSigned
  rw [show (A.card : ℝ) = ∑ _t ∈ A, (1 : ℝ) by simp, sum_div, ← sum_add_distrib]
  have hCard : (∑ _t ∈ A.filter (fun t => t.primeFactorsList.length ≤ 10), (1 : ℝ)) =
      ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by simp
  rw [← hCard, mul_sum, sum_filter]
  apply sum_le_sum
  intro t ht
  obtain ⟨hSq, hMax⟩ := hA t ht
  by_cases hGood : t.primeFactorsList.length ≤ 10
  · rw [ite_eq_left hGood]
    have hCap : (clippedIncidence X t : ℝ) ≤ 4 := by
      exact_mod_cast (min_le_left 4 (incidenceCount X t))
    have hMu : (moebius t : ℝ) ≤ 1 := by
      have hh : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := t)
      exact (le_abs_self _).trans hh
    have hUp := mul_le_mul_of_nonneg_right hMu (Nat.cast_nonneg (α := ℝ) (clippedIncidence X t))
    linarith only [hUp, hCap]
  · rw [ite_eq_right hGood]
    have h11 : t.primeFactorsList.length = 11 := by omega
    have hMu : moebius t = -1 := by
      rw [moebius_apply_of_squarefree hSq, cardFactors_apply, h11]
      norm_num
    have hClip : clippedIncidence X t = 4 := min_eq_left (hHit t ht h11)
    rw [hClip, show (moebius t : ℝ) = -1 by exact_mod_cast hMu]
    norm_num

theorem p10_of_clipped_ge_neg_three (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 4 ≤ incidenceCount X t)
    (hSign : -(3 : ℝ) * A.card ≤ clippedSigned X A) :
    (A.card : ℝ) / 8 ≤ ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by
  linarith only [clipped_detector X A hA hHit, hSign]

theorem clipped_eleven_sum (X : ℕ) (B : Finset ℕ)
    (hB : ∀ t ∈ B, Squarefree t ∧ t.primeFactorsList.length = 11 ∧ 4 ≤ incidenceCount X t) :
    clippedSigned X B = -(4 : ℝ) * B.card := by
  unfold clippedSigned
  calc
    _ = ∑ _t ∈ B, (-4 : ℝ) := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hSq, hΩ, hCount⟩ := hB t ht
      have hMu : moebius t = -1 := by
        rw [moebius_apply_of_squarefree hSq, cardFactors_apply, hΩ]
        norm_num
      rw [show clippedIncidence X t = 4 from min_eq_left hCount,
        show (moebius t : ℝ) = -1 by exact_mod_cast hMu]
      norm_num
    _ = _ := by simp [mul_comm]

/-- Keep the old tail score unchanged above the eleven-factor cutoff. -/
def clippedCompensation (X t : ℕ) : ℝ :=
  if t.primeFactorsList.length ≤ 11 then
    1 + (moebius t : ℝ) * (clippedIncidence X t : ℝ) / 4
  else 1

theorem clipped_compensation_range (X t : ℕ) :
    0 ≤ clippedCompensation X t ∧ clippedCompensation X t ≤ 2 := by
  by_cases hk : t.primeFactorsList.length ≤ 11
  · have hMoebius : |(moebius t : ℝ)| ≤ 1 := by
      exact_mod_cast abs_moebius_le_one (n := t)
    have hCap : (clippedIncidence X t : ℝ) ≤ 4 := by
      exact_mod_cast (min_le_left 4 (incidenceCount X t))
    have hNonneg : 0 ≤ (clippedIncidence X t : ℝ) := Nat.cast_nonneg _
    obtain ⟨hLo, hHi⟩ := abs_le.mp hMoebius
    have hLeft := mul_le_mul_of_nonneg_right hLo hNonneg
    have hRight := mul_le_mul_of_nonneg_right hHi hNonneg
    simp only [clippedCompensation, ite_eq_left hk]
    constructor <;> linarith only [hLeft, hRight, hCap]
  · norm_num [clippedCompensation, hk]

theorem clipped_compensation_eleven {X t : ℕ} (hSq : Squarefree t)
    (h11 : t.primeFactorsList.length = 11) (hCount : 4 ≤ incidenceCount X t) :
    clippedCompensation X t = 0 := by
  have hMu : moebius t = -1 := by
    rw [moebius_apply_of_squarefree hSq, cardFactors_apply, h11]
    norm_num
  rw [clippedCompensation, ite_eq_left (le_of_eq h11),
    show clippedIncidence X t = 4 from min_eq_left hCount,
    show (moebius t : ℝ) = -1 by exact_mod_cast hMu]
  norm_num

/-- The clipped test can multiply the signed Cai score before its Chen
certificate is extracted. `Good` is the companion's two-factor test. -/
theorem compensated_score_bound (X : ℕ) (Q : Finset ℕ) (Good : ℕ → Prop)
    (score logWeight : ℕ → ℝ) (H : ℝ)
    (hSq : ∀ q ∈ Q, Squarefree (q + 6))
    (hHit : ∀ q ∈ Q, Good q → (q + 6).primeFactorsList.length = 11 → 4 ≤ incidenceCount X (q + 6))
    (hWeight : ∀ q ∈ Q, 0 ≤ logWeight q ∧ logWeight q ≤ H)
    (hScore : ∀ q ∈ Q, score q ≤ if Good q ∧ (q + 6).primeFactorsList.length ≤ 11 then 4 else 0) :
    (∑ q ∈ Q, logWeight q * score q * clippedCompensation X (q + 6)) ≤
      8 * H * ((Q.filter fun q => Good q ∧ (q + 6).primeFactorsList.length ≤ 10).card : ℝ) := by
  calc
    _ ≤ ∑ q ∈ Q, (if Good q ∧ (q + 6).primeFactorsList.length ≤ 10 then 8 * H else 0) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hW0, hW1⟩ := hWeight q hq
      obtain ⟨hP0, hP1⟩ := clipped_compensation_range X (q + 6)
      by_cases h10 : Good q ∧ (q + 6).primeFactorsList.length ≤ 10
      · have h11 : Good q ∧ (q + 6).primeFactorsList.length ≤ 11 := ⟨h10.1, by omega⟩
        have h4 : score q ≤ 4 := (hScore q hq).trans_eq (ite_eq_left h11)
        rw [ite_eq_left h10, mul_assoc]
        have h8 : score q * clippedCompensation X (q + 6) ≤ 8 := by
          have hup := mul_le_mul_of_nonneg_right h4 hP0
          linarith only [hup, hP1]
        calc
          _ ≤ logWeight q * 8 := mul_le_mul_of_nonneg_left h8 hW0
          _ ≤ _ := by linarith only [hW1]
      · rw [ite_eq_right h10]
        by_cases h11 : Good q ∧ (q + 6).primeFactorsList.length ≤ 11
        · have hK : (q + 6).primeFactorsList.length = 11 := by
            have hNot : ¬ (q + 6).primeFactorsList.length ≤ 10 := fun hh => h10 ⟨h11.1, hh⟩
            omega
          simp [clipped_compensation_eleven (hSq q hq) hK (hHit q hq h11.1 hK)]
        · have h0 : score q ≤ 0 := (hScore q hq).trans_eq (ite_eq_right h11)
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hW0 h0) hP0
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring

/-- Both marginal prime AP errors can be kept separate from the term that
still couples the two prime tests and the signed stock weight. -/
theorem two_prime_row_decomposition {ι : Type*} (E : Finset ι) (F P Q : ι → ℝ)
    (a b m : ℝ) :
    (∑ x ∈ E, F x * P x * Q x) =
      a * b * (∑ x ∈ E, F x) +
      m * b * ((∑ x ∈ E, P x) - a * E.card) +
      m * a * ((∑ x ∈ E, Q x) - b * E.card) +
      b * (∑ x ∈ E, (F x - m) * (P x - a)) +
      a * (∑ x ∈ E, (F x - m) * (Q x - b)) +
      ∑ x ∈ E, F x * (P x - a) * (Q x - b) := by
  calc
    _ = ∑ x ∈ E, (a * b * F x + m * b * (P x - a) + m * a * (Q x - b) +
        b * ((F x - m) * (P x - a)) + a * ((F x - m) * (Q x - b)) +
        F x * (P x - a) * (Q x - b)) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
      ring

theorem nine_prefix_rational_budget :
    (2499 / 10000 : ℚ) + 1 / 10^13 < (1 / 2) * (9999 / 20000) ∧
    (4999 / 10000 : ℚ) + 1 / 10^13 < 9999 / 20000 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / ((1 / 2) * (249 / 10000)) < 54 ∧
    (475 / 1000 : ℚ) * (1412 / 1000) / (2749 / 10000) < 245 / 100 ∧
    ((54 : ℚ) * (1872 / 1000) + 245 / 100) * (6106 / 10^9) / 9 < 71 / 10^6 := by
  norm_num

theorem prime_cofactor_marginal_levels :
    (1 / 3 : ℚ) + 1 / 10^13 < (1 - 333 / 1000) * (9999 / 20000) ∧
    (333 / 1000 : ℚ) + 1 / 10^13 < (1 - 3338 / 10000) * (9999 / 20000) := by
  norm_num

#print axioms card_omitOneLabels
#print axioms nine_prefix_short_labels
#print axioms nine_prefix_incidence
#print axioms clipped_detector
#print axioms p10_of_clipped_ge_neg_three
#print axioms clipped_eleven_sum
#print axioms compensated_score_bound
#print axioms two_prime_row_decomposition
#print axioms nine_prefix_rational_budget
#print axioms prime_cofactor_marginal_levels

end
end Chen39FourLabelCofactor
