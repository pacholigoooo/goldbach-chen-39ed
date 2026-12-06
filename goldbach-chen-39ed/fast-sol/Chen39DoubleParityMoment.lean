import Chen39DoubleParity

/-! A one-sided second-moment criterion on the same physical right rows. -/

namespace Chen39DoubleParityMoment

open Finset Chen39CofactorParity Chen39DoubleParity
open scoped Classical
noncomputable section

structure RowMoments where
  mass : ℝ
  firstSign : ℝ
  secondSign : ℝ
  mixedSign : ℝ
  oddDebit : ℝ
  primeMass : ℝ

def moments (A : Finset ℕ) (w : ℕ → ℝ) (s t : ℕ → ℕ) : RowMoments where
  mass := ∑ q ∈ A, w q
  firstSign := ∑ q ∈ A, w q * paritySign (s q)
  secondSign := ∑ q ∈ A, w q * paritySign (t q)
  mixedSign := ∑ q ∈ A, w q * (paritySign (s q) * paritySign (t q))
  oddDebit := ∑ q ∈ A, w q * jointOddDebit (s q) (t q)
  primeMass := ∑ q ∈ A, w q * (primeSelection (s q) * primeSelection (t q))

theorem moment_identity (A : Finset ℕ) (w : ℕ → ℝ) (s t : ℕ → ℕ)
    (hs : ∀ q ∈ A, 1 < s q) (ht : ∀ q ∈ A, 1 < t q) :
    let P := moments A w s t
    4 * P.primeMass = P.mass - P.firstSign - P.secondSign + P.mixedSign - 4 * P.oddDebit := by
  dsimp [moments]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [two_prime_indicator_eq (hs q hq) (ht q hq)]
  ring

theorem prime_mass_eq_filter_card (A : Finset ℕ) (s t : ℕ → ℕ) :
    (moments A (fun _ => 1) s t).primeMass =
      ((A.filter (fun q => (s q).Prime ∧ (t q).Prime)).card : ℝ) := by
  dsimp [moments]
  simp only [one_mul, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hs : (s q).Prime <;> by_cases ht : (t q).Prime <;> simp [primeSelection, hs, ht]

/-- On the actual P11 inventory the first endpoint is already prime.
Only the companion sign and its odd composites enter this identity. -/
theorem first_endpoint_prime_mass (A : Finset ℕ) (w : ℕ → ℝ) (s t : ℕ → ℕ)
    (hs : ∀ q ∈ A, (s q).Prime) (ht : ∀ q ∈ A, 1 < t q) :
    let P := moments A w s t
    2 * P.primeMass = P.mass - P.secondSign - 2 * ∑ q ∈ A, w q * oddComposite (t q) := by
  dsimp [moments]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have hOne : primeSelection (s q) = 1 := ite_eq_left (hs q hq)
  rw [hOne, one_mul, prime_eq_parity_sub_odd (ht q hq)]
  ring

/-- Only the upper deviations of the two individual signs and the odd
composite debit, and the lower deviation of the mixed sign, are charged. -/
def excessEnergy (P : RowMoments) (a b c d : ℝ) : ℝ :=
  (max 0 (P.firstSign - a * P.mass)) ^ 2 +
    (max 0 (P.secondSign - b * P.mass)) ^ 2 +
    (max 0 (-P.mixedSign - c * P.mass)) ^ 2 +
    (4 * max 0 (P.oddDebit - d * P.mass)) ^ 2

theorem excess_energy_nonneg (P : RowMoments) (a b c d : ℝ) : 0 ≤ excessEnergy P a b c d := by
  unfold excessEnergy
  positivity

theorem energy_of_small_prime_mass {P : RowMoments} {a b c d Δ : ℝ}
    (hId : 4 * P.primeMass = P.mass - P.firstSign - P.secondSign + P.mixedSign - 4 * P.oddDebit)
    (hSlack : Δ = 1 - a - b - c - 4 * d) (hΔ : 0 < Δ) (hMass : 0 < P.mass)
    (hBad : P.primeMass < Δ * P.mass / 8) :
    (Δ * P.mass) ^ 2 / 16 ≤ excessEnergy P a b c d := by
  let e₁ := max 0 (P.firstSign - a * P.mass)
  let e₂ := max 0 (P.secondSign - b * P.mass)
  let e₃ := max 0 (-P.mixedSign - c * P.mass)
  let e₄ := 4 * max 0 (P.oddDebit - d * P.mass)
  have h₁ : P.firstSign - a * P.mass ≤ e₁ := le_max_right _ _
  have h₂ : P.secondSign - b * P.mass ≤ e₂ := le_max_right _ _
  have h₃ : -P.mixedSign - c * P.mass ≤ e₃ := le_max_right _ _
  have h₄ : 4 * (P.oddDebit - d * P.mass) ≤ e₄ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hSlackM : Δ * P.mass = (1 - a - b - c - 4 * d) * P.mass :=
    congrArg (· * P.mass) hSlack
  have hD : Δ * P.mass / 2 ≤ e₁ + e₂ + e₃ + e₄ := by
    linarith only [hId, hSlackM, h₁, h₂, h₃, h₄, hBad]
  have hD₂ : (Δ * P.mass / 2) ^ 2 ≤ (e₁ + e₂ + e₃ + e₄) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hD _
  have hCS : (e₁ + e₂ + e₃ + e₄) ^ 2 ≤
      4 * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2) := by
    nlinarith only [sq_nonneg (e₁ - e₂), sq_nonneg (e₁ - e₃), sq_nonneg (e₁ - e₄),
      sq_nonneg (e₂ - e₃), sq_nonneg (e₂ - e₄), sq_nonneg (e₃ - e₄)]
  have hM := hD₂.trans hCS
  calc
    _ = (Δ * P.mass / 2) ^ 2 / 4 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num)).mpr (hM.trans_eq (mul_comm _ _))

/-- The exceptional count is controlled by the four separate one-sided
second moments. Every surviving row retains a fixed fraction of its own mass. -/
theorem exceptional_rows_le {ι : Type*} (I : Finset ι) (P : ι → RowMoments)
    {a b c d Δ m B : ℝ} (hSlack : Δ = 1 - a - b - c - 4 * d) (hΔ : 0 < Δ)
    (hm : 0 < m) (hMass : ∀ i ∈ I, m ≤ (P i).mass)
    (hId : ∀ i ∈ I, 4 * (P i).primeMass =
      (P i).mass - (P i).firstSign - (P i).secondSign + (P i).mixedSign - 4 * (P i).oddDebit)
    (hMoment : (∑ i ∈ I, excessEnergy (P i) a b c d) ≤ B) :
    ((I.filter (fun i => (P i).primeMass < Δ * (P i).mass / 8)).card : ℝ) ≤
      16 * B / (Δ * m) ^ 2 := by
  let E := I.filter (fun i => (P i).primeMass < Δ * (P i).mass / 8)
  have hPos (i : ι) (hi : i ∈ E) : (Δ * m) ^ 2 / 16 ≤ excessEnergy (P i) a b c d := by
    obtain ⟨hI, hBad⟩ := mem_filter.mp hi
    have hPower : (Δ * m) ^ 2 ≤ (Δ * (P i).mass) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hMass i hI) hΔ.le) _
    exact (div_le_div_of_nonneg_right hPower (by norm_num)).trans
      (energy_of_small_prime_mass (hId i hI) hSlack hΔ (hm.trans_le (hMass i hI)) hBad)
  have hTotal : (E.card : ℝ) * ((Δ * m) ^ 2 / 16) ≤ B := calc
    _ = ∑ _i ∈ E, (Δ * m) ^ 2 / 16 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ E, excessEnergy (P i) a b c d := sum_le_sum hPos
    _ ≤ ∑ i ∈ I, excessEnergy (P i) a b c d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => excess_energy_nonneg (P i) a b c d)
    _ ≤ B := hMoment
  apply (le_div_iff₀ (by positivity : 0 < (Δ * m) ^ 2)).mpr
  linarith only [hTotal]

#print axioms moment_identity
#print axioms prime_mass_eq_filter_card
#print axioms first_endpoint_prime_mass
#print axioms exceptional_rows_le

end
end Chen39DoubleParityMoment
