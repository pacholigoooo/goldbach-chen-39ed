import Chen39PrimeQReverseBudget
import Chen39PrimeQSelbergFinite

/-! The genuine Selberg squared coefficients in the paid reverse remainder. -/

namespace Chen39PrimeQReverseSelberg

open Finset Filter ArithmeticFunction
open Chen39TripleBVCompression Chen39PrimeQReverseRows
open Chen39PrimeQSelbergFinite
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal
open scoped Topology Classical
noncomputable section

open private Chen39PrimeQSelbergFinite.distinctFactors_eq_card from Chen39PrimeQSelbergFinite

theorem high_block_card_le {κ : ℝ} (hκ : 0 < κ) {X : ℕ} (hX : 1 < X)
    (Q : Finset ℕ) (hp : ∀ p ∈ Q, ⌊(X:ℝ)^κ⌋₊ < p)
    (hP : (blockModulus Q:ℝ) ≤ (X:ℝ)^(249/500:ℝ)) :
    Q.card ≤ ⌈1/κ⌉₊ := by
  have hX' : (1:ℝ) < X := by exact_mod_cast hX
  have hX₀ : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have hProd : ((X:ℝ)^κ)^Q.card ≤ (blockModulus Q:ℝ) := by
    rw [← prod_const (s:=Q),blockModulus,Nat.cast_prod]
    apply prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hX₀ _)
    intro p h
    exact le_trans (Nat.lt_floor_add_one _).le
      (by exact_mod_cast Nat.succ_le_iff.mpr (hp p h))
  have hExp₀ : (X:ℝ)^(κ*(Q.card:ℝ)) ≤ (X:ℝ)^(249/500:ℝ) := by
    rw [Real.rpow_mul_natCast hX₀]
    exact hProd.trans hP
  have hExp := (Real.rpow_le_rpow_left_iff hX').mp hExp₀
  have hCard : (Q.card:ℝ) ≤ 1/κ := by
    apply (le_div_iff₀ hκ).2
    rw [mul_comm]
    exact hExp.trans (by norm_num)
  exact_mod_cast hCard.trans (Nat.le_ceil _)

theorem lambdaSquared_high_block_le (s : BoundingSieve) {R X : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hX : 1 < X) (hR : 1 ≤ R) (Q : Finset ℕ)
    (hPrime : ∀ p ∈ Q, p.Prime)
    (hp : ∀ p ∈ Q, ⌊(X:ℝ)^κ⌋₊ < p)
    (hP : (blockModulus Q:ℝ) ≤ (X:ℝ)^(249/500:ℝ))
    (hDiv : blockModulus Q ∣ s.prodPrimes) :
    |BoundingSieve.lambdaSquared (optimalWeight s R) (blockModulus Q)| ≤
      (3:ℝ)^⌈1/κ⌉₊ := by
  refine (lambdaSquared_abs_le s hR hDiv).trans ?_
  rw [Chen39PrimeQSelbergFinite.distinctFactors_eq_card, blockModulus,
    Nat.primeFactors_prod hPrime]
  exact pow_le_pow_right₀ (by norm_num) (high_block_card_le hκ hX Q hp hP)

/-- The actual reverse CRT error also pays the real squared Selberg
coefficients on the upper block. The support, radius and low coefficients
may change with X. Only the two positive threshold exponents are fixed. -/
theorem actual_selberg_remainder_small (a κ ε : ℝ)
    (ha : 0 < a) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊;
      let w := ⌊(X:ℝ)^κ⌋₊
      ∀ Z n b D₁ D₂ : ℕ, (X:ℝ)^a ≤ Z → b<1050 → b.Coprime 1050 → w<Y →
        (D₁:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) → (D₂:ℝ) ≤ (X:ℝ)^(249/500:ℝ) →
        ∀ (root : ℕ → ℕ) (Rows : Finset SieveRow),
        (∀ R ∈ Rows, rowSupported w R) →
        (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
        (∀ R ∈ Rows, ∀ p ∈ R.2, p<Y ∧ root p<p ∧ root p≠0) →
        ∀ (s : BoundingSieve) (radius : ℕ), 1 ≤ radius →
        (∀ R ∈ Rows, blockModulus R.2 ∣ s.prodPrimes) →
        ∀ low : Finset ℕ → ℝ, (∀ R ∈ Rows, |low R.1|≤1) →
        |∑ R ∈ Rows, low R.1 * BoundingSieve.lambdaSquared
          (optimalWeight s radius) (blockModulus R.2) * remFull X Z Y n b root R| ≤
          ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  let C : ℝ := (3:ℝ)^⌈1/κ⌉₊
  have hC : 0 < C := by dsimp [C]; positivity
  have hPay := Chen39PrimeQReverseBudget.actual_remainder_small a (ε/C) ha (div_pos hε hC)
  filter_upwards [hPay,eventually_ge_atTop (2:ℕ)] with X hX hX₂
  dsimp only
  intro Z n b D₁ D₂ hZ hb hbU hw hD₁ hD₂ root Rows hRows hSize hRoots s radius hradius hDiv low hLow
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  let w := ⌊(X:ℝ)^κ⌋₊
  let coeff (R : SieveRow) := low R.1 * BoundingSieve.lambdaSquared
    (optimalWeight s radius) (blockModulus R.2)
  have hCoeff : ∀ R ∈ Rows, |coeff R| ≤ C := by
    intro R hR
    have hQ := (hRows R hR).2
    have hQR : (blockModulus R.2:ℝ)≤(X:ℝ)^(249/500:ℝ) :=
      (Nat.cast_le.mpr (hSize R hR).2).trans hD₂
    have hWeight := lambdaSquared_high_block_le s hκ (by omega : 1<X) hradius R.2
      (fun p hp => (hQ p hp).1) (fun p hp => (hQ p hp).2.2) hQR (hDiv R hR)
    change |low R.1 * _| ≤ C
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hLow R hR) hWeight (abs_nonneg _) zero_le_one
  have hScaled : ∀ R ∈ Rows, |coeff R/C| ≤ 1 := by
    intro R hR
    rw [abs_div,abs_of_pos hC]
    exact (div_le_one hC).mpr (hCoeff R hR)
  have hPayX := hX Z n b w D₁ D₂ hZ hb hbU hw hD₁ hD₂ root Rows hRows hSize hRoots
    (fun R => coeff R/C) hScaled
  have hSum : (∑ R ∈ Rows,(coeff R/C)*remFull X Z Y n b root R) =
      (∑ R ∈ Rows,coeff R*remFull X Z Y n b root R)/C := by
    rw [sum_div]
    apply sum_congr rfl
    intro R _
    ring
  rw [hSum,abs_div,abs_of_pos hC] at hPayX
  refine ((div_le_iff₀ hC).mp hPayX).trans_eq ?_
  field_simp [hC.ne']

#print axioms lambdaSquared_high_block_le
#print axioms actual_selberg_remainder_small

end
end Chen39PrimeQReverseSelberg
