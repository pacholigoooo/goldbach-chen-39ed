import Chen39CofactorP4Hybrid

/-! Sharp upper bounds for the two prime-band comparisons in the P₃
Richert debit. Both retain the literal closed/open integer endpoints. -/

namespace Chen39CofactorP3Mertens

open Finset Filter GoldbachRoughFifth Chen39LinearSieveAudit Chen39CofactorP4Hybrid
open scoped Topology

noncomputable section

def intervalPrimes (a b : ℕ) : Finset ℕ := (Ico a b).filter Nat.Prime

theorem mem_intervalPrimes {a b p : ℕ} :
    p ∈ intervalPrimes a b ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  simp only [intervalPrimes, mem_filter, mem_Ico]
  tauto

private theorem linear_factor_pos {p : ℕ} (hp : 2 < p) : 0 < 1 - 1 / ((p : ℝ) - 1) := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith only [hp'])).mpr (by linarith only [hp']))

theorem bandDensity_pos (y z : ℕ) : 0 < bandDensity y z := by
  unfold bandDensity
  apply prod_pos
  intro p hp
  obtain ⟨hPrime, hLow, _⟩ := mem_bandPrimes.mp hp
  rw [progressionDensity_prime hPrime]
  exact linear_factor_pos ((le_max_left 2 y).trans_lt hLow)

/-- The same low-prime product cancels exactly, leaving the closed/open
prime interval between the two high cutoffs. -/
theorem bandDensity_ratio_eq_inverse_interval {y a b : ℕ}
    (ha : 2 < a) (hy : y < a) (hab : a ≤ b) :
    bandDensity y a / bandDensity y b =
      ∏ p ∈ intervalPrimes a b, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
  have hSub : bandPrimes y a ⊆ bandPrimes y b := by
    intro p hp
    obtain ⟨hP, hLo, hHi⟩ := mem_bandPrimes.mp hp
    exact mem_bandPrimes.mpr ⟨hP, hLo, hHi.trans_le hab⟩
  have hCut : max 2 y < a := max_lt_iff.mpr ⟨ha, hy⟩
  have hDiff : bandPrimes y b \ bandPrimes y a = intervalPrimes a b := by
    ext p
    constructor
    · intro hp
      obtain ⟨hb, hNot⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hP, hLo, hHi⟩ := mem_bandPrimes.mp hb
      have hAP : a ≤ p := le_of_not_gt (fun h => hNot (mem_bandPrimes.mpr ⟨hP, hLo, h⟩))
      exact mem_intervalPrimes.mpr ⟨hP, hAP, hHi⟩
    · intro hp
      obtain ⟨hP, hLo, hHi⟩ := mem_intervalPrimes.mp hp
      exact Finset.mem_sdiff.mpr ⟨mem_bandPrimes.mpr ⟨hP, hCut.trans_le hLo, hHi⟩,
        fun h => (mem_bandPrimes.mp h).2.2.not_ge hLo⟩
  let V := ∏ p ∈ intervalPrimes a b, (1 - progressionDensity p)
  have hV : 0 < V := by
    apply prod_pos
    intro p hp
    obtain ⟨hP, hLo, _⟩ := mem_intervalPrimes.mp hp
    rw [progressionDensity_prime hP]
    exact linear_factor_pos (ha.trans_le hLo)
  have hProd := Finset.prod_sdiff (f := fun p => 1 - progressionDensity p) hSub
  rw [hDiff] at hProd
  change V * bandDensity y a = bandDensity y b at hProd
  calc
    _ = V⁻¹ := by
      rw [← hProd]
      field_simp [(bandDensity_pos y a).ne', hV.ne']
    _ = _ := by
      unfold V
      rw [← Finset.prod_inv_distrib]
      apply prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (mem_intervalPrimes.mp hp).1]

private theorem reciprocal_sum_le_log_inverse_product {S : Finset ℕ} (hS : ∀ p ∈ S, 2 < p) :
    (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤
      Real.log (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹) := by
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (linear_factor_pos (hS p hp))).ne')]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (linear_factor_pos (hS p hp))
  linarith only [h]

/-- The finite bounds are uniform over all fixed power endpoints, with
one absolute coefficient and no assumption on how the low cutoff grows. -/
theorem finite_power_band_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ B lo hi : ℕ, 3 ≤ B → 0 < lo → lo ≤ hi →
      (∀ y < B ^ lo, bandDensity y (B ^ lo) / bandDensity y (B ^ hi) ≤
        ((hi : ℝ) / (lo : ℝ)) * (1 + C / ((lo : ℝ) * Real.log (B : ℝ)))) ∧
      (∑ p ∈ intervalPrimes (B ^ lo) (B ^ hi), 1 / ((p : ℝ) - 1)) ≤
        Real.log ((hi : ℝ) / (lo : ℝ)) + C / ((lo : ℝ) * Real.log (B : ℝ)) := by
  obtain ⟨C, hC, hUp⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  have hC₀ : 0 < C := zero_lt_one.trans hC
  refine ⟨C, hC₀, ?_⟩
  intro B lo hi hB hlo hhi
  let A := B ^ lo
  let Z := B ^ hi
  let S := intervalPrimes A Z
  let r := (hi : ℝ) / (lo : ℝ)
  let e := C / ((lo : ℝ) * Real.log (B : ℝ))
  have hBase : 0 < B := by omega
  have hBA : B ≤ A := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hBase (Nat.succ_le_of_lt hlo))
  have hA : 2 < A := (by omega : 2 < B).trans_le hBA
  have hAZ : A ≤ Z := Nat.pow_le_pow_right hBase hhi
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2 < p := by
    obtain ⟨hpP, hpLo, _⟩ := mem_intervalPrimes.mp hp
    exact ⟨hpP, hA.trans_le hpLo⟩
  have hBLog : 0 < Real.log (B : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hloR : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  have hLogA : Real.log (A : ℝ) = (lo : ℝ) * Real.log (B : ℝ) := by
    simp only [A, Nat.cast_pow, Real.log_pow]
  have hLogRatio : Real.log (Z : ℝ) / Real.log (A : ℝ) = r := by
    rw [hLogA]
    simp only [Z, r, Nat.cast_pow, Real.log_pow]
    field_simp [hloR.ne', hBLog.ne']
  have hR : 0 < r := div_pos (Nat.cast_pos.mpr (hlo.trans_le hhi)) hloR
  have hE : 0 ≤ e := div_nonneg hC₀.le (mul_pos hloR hBLog).le
  have hOne : 0 < 1 + e := by linarith only [hE]
  have hProduct := hUp S hS (A : ℝ) (Z : ℝ) (by exact_mod_cast hA.le)
    (Nat.cast_le.mpr hAZ) (fun p hp => by
      obtain ⟨_, hpLo, hpHi⟩ := mem_intervalPrimes.mp hp
      exact ⟨Nat.cast_le.mpr hpLo, Nat.cast_lt.mpr hpHi⟩)
  rw [hLogRatio, hLogA] at hProduct
  have hProductPos : 0 < ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    prod_pos (fun p hp => inv_pos.mpr (linear_factor_pos (hS p hp).2))
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [bandDensity_ratio_eq_inverse_interval hA hy hAZ]
    exact hProduct
  · calc
      _ ≤ Real.log (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))⁻¹) :=
        reciprocal_sum_le_log_inverse_product (fun p hp => (hS p hp).2)
      _ ≤ Real.log (r * (1 + e)) := Real.log_le_log hProductPos hProduct
      _ = Real.log r + Real.log (1 + e) := Real.log_mul hR.ne' hOne.ne'
      _ ≤ Real.log r + e := by linarith only [Real.log_le_sub_one_of_pos hOne]

/-- Specializes to the integer ceiling base used in 39ed, or to any other
integer base tending to infinity. -/
theorem eventually_power_band_upper {B y : ℕ → ℕ} {lo hi : ℕ} {ε : ℝ}
    (hB : Tendsto B atTop atTop) (hlo : 0 < lo) (hhi : lo ≤ hi) (hε : 0 < ε)
    (hy : ∀ᶠ X : ℕ in atTop, y X < B X ^ lo) :
    ∀ᶠ X : ℕ in atTop,
      bandDensity (y X) (B X ^ lo) / bandDensity (y X) (B X ^ hi) ≤
        ((hi : ℝ) / (lo : ℝ)) * (1 + ε) ∧
      (∑ p ∈ intervalPrimes (B X ^ lo) (B X ^ hi), 1 / ((p : ℝ) - 1)) ≤
        Real.log ((hi : ℝ) / (lo : ℝ)) + ε := by
  obtain ⟨C, hC, hBounds⟩ := finite_power_band_bounds
  have hloR : (0 : ℝ) < lo := Nat.cast_pos.mpr hlo
  have hLog := Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hB)
  filter_upwards [hB.eventually_ge_atTop (3 : ℕ), hy, hLog.eventually_ge_atTop (C / (ε * (lo : ℝ)))]
    with X hB₃ hy hLarge
  have hLogPos : 0 < Real.log (B X : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hSmall : C / ((lo : ℝ) * Real.log (B X : ℝ)) ≤ ε := by
    apply (div_le_iff₀ (mul_pos hloR hLogPos)).mpr
    have h : C / (ε * (lo : ℝ)) ≤ Real.log (B X : ℝ) := hLarge
    have h := (div_le_iff₀ (mul_pos hε hloR)).mp h
    nlinarith only [h]
  obtain ⟨hRatio, hRec⟩ := hBounds (B X) lo hi hB₃ hlo hhi
  exact ⟨(hRatio (y X) hy).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hSmall _) (by positivity)),
    hRec.trans (add_le_add_right hSmall _)⟩

#print axioms bandDensity_ratio_eq_inverse_interval
#print axioms finite_power_band_bounds
#print axioms eventually_power_band_upper

end

end Chen39CofactorP3Mertens
