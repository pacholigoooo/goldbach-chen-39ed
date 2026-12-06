import Chen39FiveDilatedPrimePositive
import Chen39PhysicalSignedBenchmark

/-! The short logarithmic score and the second moment have opposite
bare signed means on the same three calibrated central bands. -/

namespace Chen39ShortScoreBenchmark

open Finset Filter Chen39PhysicalSignedBenchmark Chen39PhysicalMomentAP Chen39PhysicalPrimeAP
open Chen39ScaledPrimeBands Chen39SemiprimeInventory Chen39MobiusLogMoments Chen39PhysicalLogMoment
open Chen39FiveDilatedPrimePositive Chen39FiveDilatedPrimeDetector
open private Chen39ActualSecondMoment.two_value from Chen39ActualSecondMoment
open private Chen39SemiprimePhysicalLimit.clear_middle from Chen39SemiprimePhysicalLimit
open scoped Classical Topology

noncomputable section

def shortBand (W u X : ℕ) (a b : ℝ) : ℝ :=
  ∑ z ∈ actual W u X a b, shortScore (z.1*z.2) 0.008

def shortNumerator (W u X : ℕ) : ℝ :=
  shortBand W u X 0.105 0.290 + shortBand W u X 0.296 0.400 +
    shortBand W u X 0.401 0.491 - (primeCount W u X:ℝ)

theorem eventually_band_lower (W u : ℕ) {a b : ℝ}
    (ha : 0.105≤a) (hab : a≤b) (hb : b≤0.491) :
    ∀ᶠ X : ℕ in atTop, band W u X a b/(1-a) ≤ shortBand W u X a b := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (500*Real.log 2)
  filter_upwards [Chen39SemiprimePhysicalLimit.clear_middle (show b<1/2 by linarith),hL,eventually_ge_atTop (120:ℕ)]
    with X hMid hLog hX
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have ha0 : 0≤a := by linarith
  have hOne : 0<1-a := by linarith
  rw [band,div_eq_mul_inv,Finset.sum_mul,shortBand]
  apply sum_le_sum
  intro z hz
  obtain ⟨hRS,hlo,hhi,_⟩ := mem_filter.mp hz
  obtain ⟨hr,hs⟩ := mem_product.mp hRS
  obtain ⟨hR,hAR,hBR⟩ := (mem_between (Real.rpow_nonneg hx.le a)
    (Real.rpow_nonneg hx.le b)).mp hr
  have hS := (Nat.mem_primesLE.mp hs).2
  let L := Real.log ((z.1*z.2:ℕ):ℝ)
  have hW : X≤2*(z.1*z.2) ∧ z.1*z.2≤X := by
    unfold lo at hlo
    unfold hi at hhi
    omega
  have hBand : (X:ℝ)^(0.105:ℝ)≤z.1 ∧ (z.1:ℝ)≤(X:ℝ)^(0.491:ℝ) := by
    have hx₁ : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
    exact ⟨(Real.rpow_le_rpow_of_exponent_le hx₁ ha).trans hAR.le,
      hBR.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hb)⟩
  have hCut := (physical_visibility (by omega) hLog hW hBand).2
  have hSort : z.1 < z.2 := by
    by_contra! H
    have H' : (z.2:ℝ)≤(X:ℝ)^b := (Nat.cast_le.mpr H).trans hBR
    have hp := mul_le_mul hBR H' (Nat.cast_nonneg z.2) (Real.rpow_nonneg hx.le b)
    have hstrict : X<2*(z.1*z.2) := by unfold lo at hlo; omega
    have hstrict' : (X:ℝ)<2*((z.1:ℝ)*z.2) := by exact_mod_cast hstrict
    linarith only [hp,hMid,hstrict']
  have hp : 1<z.1*z.2 := hR.one_lt.trans_le (Nat.le_mul_of_pos_right _ hS.pos)
  have hLP : 0<L := Real.log_pos (Nat.one_lt_cast.mpr hp)
  have hLR : 0<Real.log (z.1:ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hR.one_lt)
  have hsplit : L = Real.log (z.1:ℝ)+Real.log (z.2:ℝ) := by
    dsimp only [L]
    rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hR.ne_zero) (Nat.cast_ne_zero.mpr hS.ne_zero)]
  have hAlt := Real.log_le_log (Real.rpow_pos_of_pos hx a) hAR.le
  rw [Real.log_rpow hx] at hAlt
  have hLX : L≤Real.log (X:ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<z.1*z.2)) (Nat.cast_le.mpr hW.2)
  have hSec : Real.log (z.2:ℝ) ≤ (1-a)*L := by
    nlinarith only [hsplit,hAlt,mul_nonneg ha0 (sub_nonneg.mpr hLX)]
  rw [←div_eq_mul_inv,div_le_iff₀ hOne,
    score_two hR hS hSort (by norm_num) (by norm_num) hCut,Chen39ActualSecondMoment.two_value hR hS hSort.ne]
  unfold weight
  change 2*(Real.log (z.1:ℝ)*Real.log (z.2:ℝ))/L^2 ≤
    (2*Real.log (z.1:ℝ)/L)*(1-a)
  apply (div_le_iff₀ (sq_pos_of_pos hLP)).mpr
  calc
    _ = (2*Real.log (z.1:ℝ))*Real.log (z.2:ℝ) := by ring
    _ ≤ (2*Real.log (z.1:ℝ))*((1-a)*L) := mul_le_mul_of_nonneg_left hSec (by positivity)
    _ = (2*Real.log (z.1:ℝ)/L)*(1-a)*L^2 := by field_simp

private theorem renormalized_limit {W u : ℕ} [NeZero W] (hu : u.Coprime W)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1/2) :
    Tendsto (fun X : ℕ => (band W u X a b/(1-a))*Real.log X/X)
      atTop (𝓝 ((2*(b-a)/(1-a))*((1/24)/(W.totient:ℝ)))) := by
  convert ((physical_second_mod hu ha hab hb).div_const (1-a)) using 1
  · funext X
    unfold band
    ring
  · congr 1
    ring

/-- For each fixed reduced wheel, the bare signed short score has a
positive lower bound. The second-moment ratio on the same stock is negative. -/
theorem eventually_short_numerator_pos {W u : ℕ} [NeZero W]
    (hu : u.Coprime W) (huW : u<W) :
    ∀ᶠ X : ℕ in atTop,
      ((1/24)/(W.totient:ℝ))/200 ≤ shortNumerator W u X*Real.log X/X := by
  let C : ℝ := (1/24)/(W.totient:ℝ)
  have hC : 0<C := div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos W)))
  have h₁ := renormalized_limit hu (a:=0.105) (b:=0.290) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := renormalized_limit hu (a:=0.296) (b:=0.400) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := renormalized_limit hu (a:=0.401) (b:=0.491) (by norm_num) (by norm_num) (by norm_num)
  have h := ((h₁.add h₂).add h₃).sub (prime_count_limit hu huW)
  have hLim :
      C/200 < (2*(0.290-0.105)/(1-0.105))*C +
        (2*(0.400-0.296)/(1-0.296))*C + (2*(0.491-0.401)/(1-0.401))*C - C := by
    norm_num
    nlinarith only [hC]
  have hP := h.eventually (lt_mem_nhds hLim)
  filter_upwards [hP,
    eventually_band_lower W u (a:=0.105) (b:=0.290) (by norm_num) (by norm_num) (by norm_num),
    eventually_band_lower W u (a:=0.296) (b:=0.400) (by norm_num) (by norm_num) (by norm_num),
    eventually_band_lower W u (a:=0.401) (b:=0.491) (by norm_num) (by norm_num) (by norm_num)]
    with X hX e₁ e₂ e₃
  have he := mul_le_mul_of_nonneg_right (sub_le_sub_right (add_le_add (add_le_add e₁ e₂) e₃)
    (primeCount W u X:ℝ)) (div_nonneg (Real.log_natCast_nonneg X) (Nat.cast_nonneg X))
  change C/200 < (band W u X 0.105 0.290/(1-0.105))*Real.log X/X +
    (band W u X 0.296 0.400/(1-0.296))*Real.log X/X +
    (band W u X 0.401 0.491/(1-0.401))*Real.log X/X -
    (primeCount W u X:ℝ)*Real.log X/X at hX
  unfold shortNumerator
  rw [mul_div_assoc]
  apply le_trans hX.le
  simpa only [mul_div_assoc,add_mul,sub_mul] using he

#print axioms eventually_band_lower
#print axioms eventually_short_numerator_pos

end

end Chen39ShortScoreBenchmark

