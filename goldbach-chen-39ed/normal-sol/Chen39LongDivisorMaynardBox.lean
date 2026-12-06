import Mathlib

/-! Finite exponent and CRT checks for the true-prime long-divisor block. -/

set_option autoImplicit false

namespace Chen39LongDivisorMaynardBox

/-- Exponents use units of `1 / 100000`. -/
def delta : ℕ := 50
def q₁ : ℕ := 39250
def q₂ : ℕ := 3000
def q₃ : ℕ := 7800
def pLo : ℕ := 2990
def pHi : ℕ := 2995
def lLo : ℕ := 7790
def lHi : ℕ := 7795
def eLo : ℕ := 39225
def eHi : ℕ := 39235

theorem maynard_bounds :
    0 < delta ∧ delta < 100 ∧ q₁ + q₂ + q₃ = 50000 + delta ∧
    40 * delta < q₂ ∧ q₂ + 7 * delta < 5000 ∧
    10000 + 12 * delta < q₂ + q₃ ∧ 5 * q₃ + 3 * q₂ + 20 * delta < 50000 ∧
    eHi < q₁ ∧ pHi < q₂ ∧ lHi < q₃ ∧
    50005 = pLo + lLo + eLo ∧ 50025 = pHi + lHi + eHi := by
  decide +kernel

private theorem finite_factor_gap : ∀ i : Fin 14, ∀ j : Fin 6,
    (i : ℕ) * pLo + (j : ℕ) * lLo ≤ eHi →
      (i : ℕ) * pHi + (j : ℕ) * lHi ≤ 38975 := by
  decide +kernel

/-- The complementary factor in each nonempty inclusion-exclusion interval grows by a fixed power. -/
theorem factor_gap (i j : ℕ) (h : i * pLo + j * lLo ≤ eHi) :
    i * pHi + j * lHi + 250 ≤ eLo := by
  have hNum : i * 2990 + j * 7790 ≤ 39235 := h
  have hi : i < 14 := by omega
  have hj : j < 6 := by omega
  have hCap := finite_factor_gap ⟨i, hi⟩ ⟨j, hj⟩ h
  change i * 2995 + j * 7795 ≤ 38975 at hCap
  change i * 2995 + j * 7795 + 250 ≤ 39225
  exact Nat.add_le_add_right hCap 250

/-- Varying the third modulus factor leaves the root on the first two factors unchanged. -/
theorem fixed_crt_prefix {W e p l₁ l₂ a u₁ u₂ : ℕ}
    (hBase : W.Coprime (e * p)) (h₅ : (e * p).Coprime 5) (hPos : 0 < e * p)
    (hu₁ : u₁ ≡ a [MOD W]) (hu₂ : u₂ ≡ a [MOD W])
    (hv₁ : 5 * u₁ ≡ 2 [MOD e * p * l₁]) (hv₂ : 5 * u₂ ≡ 2 [MOD e * p * l₂]) :
    u₁ ≡ u₂ [MOD W * e * p] := by
  have hMult : 5 * u₁ ≡ 5 * u₂ [MOD e * p] :=
    (hv₁.of_mul_right l₁).trans (hv₂.of_mul_right l₂).symm
  have hGcd : Nat.gcd (e * p) 5 = 1 := h₅
  have hAff : u₁ ≡ u₂ [MOD e * p] := by
    simpa only [hGcd, Nat.div_one] using hMult.cancel_left_div_gcd hPos
  simpa only [Nat.mul_assoc] using
    (Nat.modEq_and_modEq_iff_modEq_mul hBase).mp ⟨hu₁.trans hu₂.symm, hAff⟩

#print axioms maynard_bounds
#print axioms factor_gap
#print axioms fixed_crt_prefix

end Chen39LongDivisorMaynardBox
