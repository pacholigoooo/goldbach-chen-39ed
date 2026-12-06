import Chen39CenterGrowthBands

namespace Chen39PrimeDivisorExchange

open Finset ArithmeticFunction Chen39CenterGrowthBands
open Chen39HardPairGeometry (nearRight)
open scoped Classical

def fromFactors (m d : ℕ) : ℕ := (m * d + 2) / 5

private theorem fromFactors_mul {m d : ℕ} (h5 : (m * d + 2) % 5 = 0) :
    5 * fromFactors m d = m * d + 2 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h5)

theorem exact_center_fromFactors {m d : ℕ} (h5 : (m * d + 2) % 5 = 0) :
    nearRight (fromFactors m d) = m * d := by
  have h := fromFactors_mul h5
  unfold nearRight
  omega

/-- For prime d the Möbius factor is minus one. The exchange is valid
with arbitrary extra weight on the original u, including true companions. -/
theorem prime_divisor_swap (I M E : Finset ℕ) (g : ℕ → ℝ)
    (hI : ∀ u ∈ I, 0 < u) (hM : ∀ m ∈ M, 0 < m) :
    reverseSum I g nearRight M (E.filter Nat.Prime) =
      -∑ m ∈ M, Real.log (m : ℝ) *
        ∑ d ∈ E.filter (fun d => d.Prime ∧ (m * d + 2) % 5 = 0 ∧ fromFactors m d ∈ I),
          g (fromFactors m d) := by
  unfold reverseSum
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro m hm
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  apply sum_bij (fun u _ => nearRight u / m)
  · intro u hu
    obtain ⟨hIn, hmD, hd⟩ := mem_filter.mp hu
    obtain ⟨hdE, hdP⟩ := mem_filter.mp hd
    have hMul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmD)
    have he : fromFactors m (nearRight u / m) = u :=
      reversal_keeps_center (hI u hIn) hMul
    have hNear : nearRight u + 2 = 5 * u := by
      have := hI u hIn
      unfold nearRight
      omega
    exact mem_filter.mpr ⟨hdE, hdP, by simp [hMul, hNear], he.symm ▸ hIn⟩
  · intro u hu u' hu' hEq
    obtain ⟨hIn, hmD, _⟩ := mem_filter.mp hu
    obtain ⟨hIn', hmD', _⟩ := mem_filter.mp hu'
    have he : fromFactors m (nearRight u / m) = u :=
      reversal_keeps_center (hI u hIn) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmD))
    have he' : fromFactors m (nearRight u' / m) = u' :=
      reversal_keeps_center (hI u' hIn') (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmD'))
    rw [← he, ← he', hEq]
  · intro d hd
    obtain ⟨hdE, hdP, hd5, hIn⟩ := mem_filter.mp hd
    have hNear := exact_center_fromFactors hd5
    have hDiv : m ∈ (nearRight (fromFactors m d)).divisors := by
      rw [hNear]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right m d, Nat.mul_ne_zero (hM m hm).ne' hdP.ne_zero⟩
    have he : nearRight (fromFactors m d) / m = d := by
      rw [hNear, Nat.mul_div_cancel_left _ (hM m hm)]
    exact ⟨fromFactors m d, mem_filter.mpr ⟨hIn, hDiv, by rw [he]; exact mem_filter.mpr ⟨hdE, hdP⟩⟩, he⟩
  · intro u hu
    obtain ⟨hIn, hmD, hd⟩ := mem_filter.mp hu
    have he : fromFactors m (nearRight u / m) = u :=
      reversal_keeps_center (hI u hIn) (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hmD))
    rw [he, moebius_apply_prime (mem_filter.mp hd).2]
    simp

/-- The physical row is precisely one congruence on the factored value.
The remainder test prevents division by five from admitting rounded values. -/
theorem physical_factor_row {W a m d : ℕ} (ha : 0 < a) :
    m * d ≡ nearRight a [MOD 5 * W] ↔
      (m * d + 2) % 5 = 0 ∧ fromFactors m d ≡ a [MOD W] := by
  have hA : nearRight a + 2 = 5 * a := by unfold nearRight; omega
  constructor
  · intro h
    have h' : m * d + 2 ≡ 5 * a [MOD 5 * W] := by
      simpa only [hA] using h.add_right 2
    have h5 : (m * d + 2) % 5 = 0 := by
      have hMod : m * d + 2 ≡ 5 * a [MOD 5] := h'.of_mul_right W
      simpa [Nat.ModEq] using hMod
    rw [← fromFactors_mul h5] at h'
    exact ⟨h5, Nat.ModEq.mul_left_cancel' (by decide : (5 : ℕ) ≠ 0) h'⟩
  · rintro ⟨h5, hW⟩
    have h' : m * d + 2 ≡ nearRight a + 2 [MOD 5 * W] := by
      simpa only [fromFactors_mul h5, hA] using hW.mul_left' 5
    exact Nat.ModEq.add_right_cancel' 2 h'

theorem physical_prime_divisor_residue {W a m d d₀ : ℕ}
    (hc : (5 * W).Coprime m) (h₀ : m * d₀ ≡ nearRight a [MOD 5 * W]) :
    m * d ≡ nearRight a [MOD 5 * W] ↔ d ≡ d₀ [MOD 5 * W] :=
  ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc (h.trans h₀.symm),
    fun h => (h.mul_left m).trans h₀⟩

theorem physical_residue_exists {Q a m : ℕ} (hQ : 0 < Q) (hm : m.Coprime Q)
    (ha : a.Coprime Q) :
    ∃ d₀ < Q, d₀.Coprime Q ∧ m * d₀ ≡ a [MOD Q] := by
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let u := ZMod.unitOfCoprime m hm
  let w := ZMod.unitOfCoprime a ha
  let b : (ZMod Q)ˣ := u⁻¹ * w
  refine ⟨(b : ZMod Q).val, ZMod.val_lt _, ?_, ?_⟩
  · apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact b.isUnit
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime m hm,
      ← ZMod.coe_unitOfCoprime a ha]
    change (u : ZMod Q) * ((u⁻¹ * w : (ZMod Q)ˣ) : ZMod Q) = w
    simp only [← Units.val_mul, mul_inv_cancel_left]

theorem physical_residue_requires_coprime {Q a m d : ℕ} (ha : a.Coprime Q)
    (h : m * d ≡ a [MOD Q]) : m.Coprime Q ∧ d.Coprime Q := by
  have h' : (m * d).Coprime Q := by
    change Nat.gcd (m * d) Q = 1
    rw [h.gcd_eq]
    exact ha
  exact Nat.coprime_mul_iff_left.mp h'

theorem exact_divisor_window {m d L U : ℕ} (hm : 0 < m) (hL : 0 < L) (hU : 0 < U)
    (h5 : (m * d + 2) % 5 = 0) :
    fromFactors m d ∈ Ioc L U ↔ d ∈ Ioc (nearRight L / m) (nearRight U / m) := by
  simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hm, Nat.le_div_iff_mul_le hm, Nat.mul_comm d m]
  have hf := fromFactors_mul h5
  unfold nearRight
  omega

theorem affine_fromFactors {W m d₀ j : ℕ} :
    fromFactors m (d₀ + 5 * W * j) = fromFactors m d₀ + W * m * j := by
  unfold fromFactors
  rw [show m * (d₀ + 5 * W * j) + 2 = m * d₀ + 2 + 5 * (W * m * j) by ring]
  exact Nat.add_mul_div_left _ _ (by decide)

theorem affine_determinant {W m d₀ : ℕ} (h5 : (m * d₀ + 2) % 5 = 0) :
    (5 * W) * fromFactors m d₀ = (W * m) * d₀ + 2 * W := by
  calc
    _ = W * (5 * fromFactors m d₀) := by ring
    _ = _ := by rw [fromFactors_mul h5]; ring

theorem large_prime_factor_max {t V m d p : ℕ} (ht : 0 < t) (hTV : t ≤ V)
    (hT : t = m * d) (hd : d.Prime) (hdLarge : V < d * d) (hp : p.Prime)
    (hpD : p ∣ t) : p ≤ d := by
  have hm : 0 < m := by
    by_contra! hn
    have : m = 0 := by omega
    simp [this] at hT
    omega
  have hmLt : m < d := by
    by_contra! hn
    have hdd : d * d ≤ m * d := Nat.mul_le_mul_right d hn
    omega
  rw [hT] at hpD
  rcases hp.dvd_mul.mp hpD with h | h
  · exact (Nat.le_of_dvd hm h).trans hmLt.le
  · exact ((Nat.prime_dvd_prime_iff_eq hp hd).mp h).le

theorem large_prime_factor_unique {t V m m' d d' : ℕ} (ht : 0 < t) (hTV : t ≤ V)
    (hT : t = m * d) (hT' : t = m' * d') (hd : d.Prime) (hd' : d'.Prime)
    (hdLarge : V < d * d) (hdLarge' : V < d' * d') : d = d' ∧ m = m' := by
  have h1 := large_prime_factor_max ht hTV hT hd hdLarge hd' (hT' ▸ dvd_mul_left d' m')
  have h2 := large_prime_factor_max ht hTV hT' hd' hdLarge' hd (hT ▸ dvd_mul_left d m)
  have hEq : d = d' := le_antisymm h2 h1
  refine ⟨hEq, Nat.eq_of_mul_eq_mul_right hd'.pos ?_⟩
  simpa only [hEq] using hT.symm.trans hT'

#print axioms prime_divisor_swap
#print axioms physical_factor_row
#print axioms physical_prime_divisor_residue
#print axioms physical_residue_exists
#print axioms physical_residue_requires_coprime
#print axioms exact_divisor_window
#print axioms affine_fromFactors
#print axioms affine_determinant
#print axioms large_prime_factor_unique

end Chen39PrimeDivisorExchange
