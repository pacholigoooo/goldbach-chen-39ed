import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Exact constants for the two-level Richert calculation on the hard 39ed rows. -/

namespace Chen39VectorRichertConstants

open Finset

noncomputable section

def lowerMain (a b : ℝ) : ℝ := a / (a + b) * Real.log (b / a)

def markedIntegral (a b : ℝ) : ℝ :=
  ∫ h in a..b, ((1 - h / b) / h) * (a / (a + b - h))

/-- The two logarithmic integrals coincide by the reflection `h ↦ a+b-h`. -/
theorem markedIntegral_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    markedIntegral a b = (b - a) / b * lowerMain a b := by
  have hb := ha.trans_le hab
  have hd := add_pos ha hb
  have hMem (h : ℝ) (hh : h ∈ Set.uIcc a b) : a ≤ h ∧ h ≤ b :=
    Set.mem_Icc.mp (by simpa only [Set.uIcc_of_le hab] using hh)
  have hReflect (h : ℝ) (hh : h ∈ Set.uIcc a b) : 0 < a + b - h := by
    have hh' := (hMem h hh).2
    linarith only [ha, hh']
  have h1 : ContinuousOn (fun h : ℝ => h⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ (fun h hh => (ha.trans_le (hMem h hh).1).ne')
  have h2 : ContinuousOn (fun h : ℝ => (a + b - h)⁻¹) (Set.uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun h hh => (hReflect h hh).ne')
  have hInv : (∫ h in a..b, h⁻¹) = Real.log (b / a) := integral_inv_of_pos ha hb
  have hInvR : (∫ h in a..b, (a + b - h)⁻¹) = Real.log (b / a) := by
    calc
      _ = ∫ h in (a + b - b)..(a + b - a), h⁻¹ :=
        intervalIntegral.integral_comp_sub_left (fun h : ℝ => h⁻¹) (a + b)
      _ = _ := by rw [show a + b - b = a by ring, show a + b - a = b by ring, hInv]
  let c₁ := a / (a + b)
  let c₂ := c₁ * a / b
  unfold markedIntegral
  calc
    _ = ∫ h in a..b, c₁ * h⁻¹ - c₂ * (a + b - h)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro h hh
      dsimp only [c₁, c₂]
      field_simp [(ha.trans_le (hMem h hh).1).ne', (hReflect h hh).ne', hb.ne', hd.ne']
      ring
    _ = c₁ * (∫ h in a..b, h⁻¹) - c₂ * (∫ h in a..b, (a + b - h)⁻¹) := by
      rw [intervalIntegral.integral_sub (h1.const_mul c₁).intervalIntegrable
        (h2.const_mul c₂).intervalIntegrable, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [hInv, hInvR]
      dsimp only [c₁, c₂, lowerMain]
      field_simp [hb.ne', hd.ne']

def roughExponent (η : ℝ) : ℝ := 1 / 4 - η

def markExponent (η : ℝ) : ℝ := 1 / 4 + 3 * η / 4

def linearLevel (η : ℝ) : ℝ := 1 / 2 - η / 4

def smallLevel (η : ℝ) : ℝ := η / 16

def markedLevel (η : ℝ) : ℝ := linearLevel η + η / 64

def distributionLevel (η : ℝ) : ℝ := 1 / 2 - η / 8

def richertLambda (η : ℝ) : ℝ := (5 * η / 2) / markExponent η

/-- Both moduli fit below the distribution level. The marked upper sieve
has strict slack at `s=1` and remains in the first branch of `F`. -/
theorem parameters {η : ℝ} (hη : 0 < η) (hηSmall : η ≤ 1 / 100) :
    0 < roughExponent η ∧ roughExponent η < markExponent η ∧
      linearLevel η = roughExponent η + markExponent η ∧
      0 < smallLevel η ∧ linearLevel η + smallLevel η < distributionLevel η ∧
      markedLevel η + smallLevel η < distributionLevel η ∧ distributionLevel η < 1 / 2 ∧
      2 < linearLevel η / roughExponent η ∧ linearLevel η / roughExponent η < 4 ∧
      ∀ h ∈ Set.Icc (roughExponent η) (markExponent η),
        1 < (markedLevel η - h) / roughExponent η ∧ (markedLevel η - h) / roughExponent η < 3 := by
  have ha : 0 < roughExponent η := by unfold roughExponent; linarith only [hηSmall]
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold roughExponent markExponent
    linarith only [hη]
  · unfold roughExponent markExponent linearLevel
    ring
  · unfold smallLevel
    positivity
  · unfold linearLevel smallLevel distributionLevel
    linarith only [hη]
  · unfold markedLevel linearLevel smallLevel distributionLevel
    linarith only [hη]
  · unfold distributionLevel
    linarith only [hη]
  · apply (lt_div_iff₀ ha).mpr
    unfold roughExponent linearLevel
    linarith only [hη]
  · apply (div_lt_iff₀ ha).mpr
    unfold roughExponent linearLevel
    linarith only [hηSmall]
  · intro h hh
    obtain ⟨hLo, hHi⟩ := Set.mem_Icc.mp hh
    constructor
    · apply (lt_div_iff₀ ha).mpr
      unfold markedLevel linearLevel roughExponent markExponent at *
      linarith only [hη, hHi]
    · apply (div_lt_iff₀ ha).mpr
      unfold markedLevel linearLevel roughExponent at *
      linarith only [hηSmall, hLo]

/-- The mark removes exactly seven tenths of the normalized linear lower
factor before the arbitrarily small error from the small-prime block. -/
theorem normalized_gap {η : ℝ} (hη : 0 < η) (hηSmall : η ≤ 1 / 100) :
    let a := roughExponent η
    let b := markExponent η
    let penalty := richertLambda η
    0 < lowerMain a b ∧ 0 < penalty ∧ penalty < 4 - 1 / b ∧
      markedIntegral a b / penalty = (7 / 10 : ℝ) * lowerMain a b ∧
      lowerMain a b - markedIntegral a b / penalty = (3 / 10 : ℝ) * lowerMain a b := by
  intro a b penalty
  obtain ⟨ha, hab, _⟩ := parameters hη hηSmall
  have hb := ha.trans hab
  have hF : 0 < lowerMain a b := mul_pos (div_pos ha (add_pos ha hb))
    (Real.log_pos ((lt_div_iff₀ ha).mpr (by simpa only [one_mul] using hab)))
  have hLambda : 0 < penalty := div_pos (by positivity : 0 < 5 * η / 2) hb
  have hThreshold : penalty < 4 - 1 / b := by
    apply (div_lt_iff₀ hb).mpr
    have hOne : (4 - 1 / b) * b = 4 * b - 1 := by rw [sub_mul, div_mul_cancel₀ _ hb.ne']
    rw [hOne]
    change 5 * η / 2 < 4 * markExponent η - 1
    unfold markExponent
    linarith only [hη]
  have hRatio : (b - a) / b = (7 / 10 : ℝ) * penalty := by
    change (b - a) / b = (7 / 10 : ℝ) * ((5 * η / 2) / b)
    rw [← mul_div_assoc]
    congr 1
    dsimp only [a, b, roughExponent, markExponent]
    ring
  have hPay : markedIntegral a b / penalty = (7 / 10 : ℝ) * lowerMain a b := by
    rw [markedIntegral_eq ha hab.le, hRatio]
    calc
      _ = (((7 / 10 : ℝ) * lowerMain a b) * penalty) / penalty := by ring
      _ = _ := mul_div_cancel_right₀ _ hLambda.ne'
  exact ⟨hF, hLambda, hThreshold, hPay, by rw [hPay]; ring⟩

/-- A finite version of the nonnegative upper sequence minus the sieve gap.
The factor selected by the linear sieve is the same in all three sums. -/
theorem sum_lower_by_upper_and_gap {ι : Type*} (S : Finset ι) (w A Aminus Aplus T : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hT : ∀ i ∈ S, 0 ≤ T i) (hA : ∀ i ∈ S, Aminus i ≤ A i) :
    (∑ i ∈ S, w i * Aplus i * T i) - (∑ i ∈ S, w i * (Aplus i - Aminus i) * T i) ≤
      ∑ i ∈ S, w i * A i * T i := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  calc
    _ = w i * Aminus i * T i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA i hi) (hw i hi)) (hT i hi)

/-- Finite lower vector sieve with a shared index for both factor tests. -/
theorem sum_vector_lower {ι : Type*} (S : Finset ι) (w A Aminus Aplus T Tminus Tplus : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hAminus : ∀ i ∈ S, Aminus i ≤ A i) (hAplus : ∀ i ∈ S, A i ≤ Aplus i)
    (hT : ∀ i ∈ S, 0 ≤ T i)
    (hTminus : ∀ i ∈ S, Tminus i ≤ T i) (hTplus : ∀ i ∈ S, T i ≤ Tplus i) :
    (∑ i ∈ S, w i * (Aplus i * Tminus i - (Aplus i - Aminus i) * Tplus i)) ≤
      ∑ i ∈ S, w i * A i * T i := by
  apply sum_le_sum
  intro i hi
  have hGap := sub_nonneg.mpr ((hAminus i hi).trans (hAplus i hi))
  have hl := mul_le_mul_of_nonneg_left (hTminus i hi) ((hA i hi).trans (hAplus i hi))
  have hu := mul_le_mul_of_nonneg_left (hTplus i hi) hGap
  calc
    _ ≤ w i * (Aplus i * T i - (Aplus i - Aminus i) * T i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub hl hu) (hw i hi)
    _ = w i * Aminus i * T i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAminus i hi) (hw i hi)) (hT i hi)

/-- The root of `5*u-2` is already among the four other roots exactly at
the primes dividing one of the two indicated shifts of the target. -/
theorem small_root_overlap {n ℓ : ℕ} (hℓ : 7 ≤ ℓ) :
    (2 : ZMod ℓ) ∈ ({8, 6, (n : ZMod ℓ) + 8, (n : ZMod ℓ) + 10} : Finset (ZMod ℓ)) ↔
      ℓ ∣ n + 6 ∨ ℓ ∣ n + 8 := by
  have h8 : (2 : ZMod ℓ) ≠ 8 := by
    intro h
    have hz : ((6 : ℕ) : ZMod ℓ) = 0 := by
      push_cast
      linear_combination -h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) ((ZMod.natCast_eq_zero_iff 6 ℓ).mp hz)
    omega
  have h6 : (2 : ZMod ℓ) ≠ 6 := by
    intro h
    have hz : ((4 : ℕ) : ZMod ℓ) = 0 := by
      push_cast
      linear_combination -h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 ℓ).mp hz)
    omega
  have hLeft : (2 : ZMod ℓ) = (n : ZMod ℓ) + 8 ↔ ℓ ∣ n + 6 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have hRight : (2 : ZMod ℓ) = (n : ZMod ℓ) + 10 ↔ ℓ ∣ n + 8 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  simp only [mem_insert, mem_singleton, h8, h6, hLeft, hRight, false_or]

theorem two_block_gap {f upper ε : ℝ} (hf : 0 < f) (hε : 0 ≤ ε)
    (hSmall : ε * (upper + f) ≤ f / 40) :
    f / 4 ≤ f - 2 * ε * upper - (1 + ε) * ((7 / 10 : ℝ) * f) := by
  have hPay : ε * (2 * upper + (7 / 10 : ℝ) * f) ≤ 2 * (ε * (upper + f)) := by
    calc
      _ ≤ ε * (2 * (upper + f)) := mul_le_mul_of_nonneg_left (by linarith only [hf]) hε
      _ = _ := by ring
  linarith only [hPay, hSmall]

#print axioms markedIntegral_eq
#print axioms parameters
#print axioms normalized_gap
#print axioms sum_lower_by_upper_and_gap
#print axioms sum_vector_lower
#print axioms small_root_overlap
#print axioms two_block_gap

end

end Chen39VectorRichertConstants
