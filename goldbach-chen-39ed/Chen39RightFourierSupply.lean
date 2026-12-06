import Chen39OneDimensionalTransfer

/-! Localized mass and supply forced by a right-end Fourier comparison. -/

namespace Chen39RightFourierSupply

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open Chen39OneDimensionalTransfer
open scoped Classical Topology

noncomputable section

open private ChenPrescribedProgressions.primeSum_eq_sum ChenPrescribedProgressions.primeSum_continuous
  ChenPrescribedProgressions.fourier_mask ChenPrescribedProgressions.mask
  from Conjectures.Goldbach.ChenPrescribedProgressions

def row (X d a : ℕ) := (Ioc (scale X) (2*scale X)).filter fun q => q % d = a

def candidates (X d a : ℕ) (γ : ℝ) := (row X d a).filter fun q => q ∈ rightSet X γ

def endpoints (X d a : ℕ) := (row X d a).filter IsTrueRight

private theorem row_sum_le {X d a : ℕ} {M : ℝ} {u : ℕ → ℝ} (hd : 0 < d) (ha : a < d)
    (hF : FourierBound (Ioc (scale X) (2*scale X)) u M) :
    (∑ q ∈ row X d a, u q) ≤ M := by
  let I := Ioc (scale X) (2*scale X)
  have h := ChenPrescribedProgressions.fourier_mask hd ha hF 0
  have heq : primeSum I (ChenPrescribedProgressions.mask d a u) 0 =
      Complex.ofReal (∑ q ∈ row X d a, u q) := by
    rw [ChenPrescribedProgressions.primeSum_eq_sum, Complex.ofReal_sum, row, sum_filter]
    simp only [mul_zero, GoldbachTripleMomentCharacter.E, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one]
    apply sum_congr rfl
    intro q _
    change (↑(if q % d = a then u q else 0) : ℂ) = if q % d = a then ↑(u q) else 0
    by_cases hq : q%d = a <;> simp [hq]
  change ‖primeSum I _ 0‖ ≤ M at h
  rw [heq,Complex.norm_real,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private theorem energy_le {S : Finset ℕ} {u : ℕ → ℝ} {M : ℝ} (hF : FourierBound S u M) :
    (∑ q ∈ S, (u q)^2) ≤ M^2 := by
  rw [← prime_sum_energy S u]
  calc
    _ ≤ ∫ _x in (0:ℝ)..1, M^2 := intervalIntegral.integral_mono zero_le_one
      (((ChenPrescribedProgressions.primeSum_continuous S u).norm.pow 2).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hF x) 2)
    _ = _ := by simp

/-- A certificate must place negative mass on actual endpoints in each populated progression.
The modulus is arbitrary and the Fourier cost has no factor depending on the modulus. -/
theorem supply_in_progression {X d a : ℕ} {γ M : ℝ} {u : ℕ → ℝ}
    (hd : 0 < d) (ha : a < d) (hM : 0 ≤ M)
    (hmajor : MajorizesOffTrue X γ u) (hF : FourierBound (Ioc (scale X) (2*scale X)) u M) :
    ((candidates X d a γ).card : ℝ) ≤ M + Real.sqrt ((endpoints X d a).card : ℝ) *
      (Real.sqrt ((candidates X d a γ).card : ℝ) + M) := by
  let I := Ioc (scale X) (2*scale X)
  let C := row X d a
  let T := endpoints X d a
  let A := candidates X d a γ
  let r := indicator (rightSet X γ)
  have hTC : T ⊆ C := filter_subset ..
  have hCI : C ⊆ I := filter_subset ..
  have hrq (q : ℕ) : (r q)^2 = r q := by
    by_cases h : q ∈ rightSet X γ <;> simp [r,indicator,h]
  have hcount : (∑ q ∈ C, r q) = (A.card:ℝ) := by
    change (∑ q ∈ C, if q ∈ rightSet X γ then (1:ℝ) else 0) = _
    rw [← sum_filter]
    simp [A,C,candidates]
  have hpos (q : ℕ) : 0 ≤ r q := by dsimp [r,indicator]; split <;> norm_num
  have htrue_r : (∑ q ∈ T, r q) ≤ Real.sqrt (T.card:ℝ)*Real.sqrt (A.card:ℝ) := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt T (fun _ => (1:ℝ)) r
    have henergy : (∑ q ∈ T, (r q)^2) ≤ (A.card:ℝ) := by
      simp_rw [hrq]
      exact (sum_le_sum_of_subset_of_nonneg hTC fun q _ _ => hpos q).trans_eq hcount
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy) (Real.sqrt_nonneg _))
  have htrue_u : (∑ q ∈ T, |u q|) ≤ Real.sqrt (T.card:ℝ)*M := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt T (fun _ => (1:ℝ)) (fun q => |u q|)
    have henergy := (sum_le_sum_of_subset_of_nonneg (s := T) (t := I) (f := fun q => (u q)^2)
      (hTC.trans hCI) (fun q _ _ => sq_nonneg _)).trans (energy_le hF)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hCS
    exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hM,henergy⟩)
      (Real.sqrt_nonneg _))
  have hcomp : (∑ q ∈ C, r q) ≤ (∑ q ∈ C, u q) + ∑ q ∈ T, (r q + |u q|) := by
    change _ ≤ (∑ q ∈ C, u q) + ∑ q ∈ C.filter IsTrueRight, (r q + |u q|)
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    by_cases h : IsTrueRight q
    · rw [ite_eq_left h]
      linarith only [neg_le_abs (u q)]
    · rw [ite_eq_right h,add_zero]
      exact hmajor q (hCI hq) h
  rw [hcount,sum_add_distrib] at hcomp
  change (A.card:ℝ) ≤ M + Real.sqrt (T.card:ℝ) * (Real.sqrt (A.card:ℝ) + M)
  rw [mul_add]
  exact hcomp.trans (add_le_add (row_sum_le hd ha hF) (add_le_add htrue_r htrue_u))

/-- An explicit lower bound on actual pairs, when the error budget is at least
the square root of the count and at most half its mass. -/
theorem square_supply {X d a : ℕ} {γ M : ℝ} {u : ℕ → ℝ}
    (hd : 0 < d) (ha : a < d) (hM : 0 < M)
    (hmajor : MajorizesOffTrue X γ u) (hF : FourierBound (Ioc (scale X) (2*scale X)) u M)
    (hl : 2*M ≤ ((candidates X d a γ).card : ℝ))
    (hu : Real.sqrt ((candidates X d a γ).card : ℝ) ≤ M) :
    (((candidates X d a γ).card : ℝ)/(4*M))^2 ≤ ((endpoints X d a).card : ℝ) := by
  have h := supply_in_progression hd ha hM.le hmajor hF
  let s := Real.sqrt ((endpoints X d a).card : ℝ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hb := mul_le_mul_of_nonneg_left hu hs
  change _ ≤ M + s*(_+M) at h
  rw [mul_add] at h
  have hroot : ((candidates X d a γ).card : ℝ)/(4*M) ≤ s := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h,hb,hl]
  exact (pow_le_pow_left₀ (by positivity) hroot 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))

#print axioms supply_in_progression
#print axioms square_supply

end
end Chen39RightFourierSupply
