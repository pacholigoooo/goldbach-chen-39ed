import Chen39FiveDilatedFourier
import Chen39FiveDilatedGeometry
import Chen39PeriodicBrunMask
import QuantRowsToJoint39ExplicitFourier

/-! The two canonical scale parameters and the common auxiliary cutoff. -/
namespace Chen39FiveDilatedScale

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open QuantRowsToJoint39ExplicitFourier
open QuantRowsToJoint39Auxiliary (maskExponent savingExponent mask_exponent_slack power_cutoff_log_scale)
open scoped Classical Topology

def long (N : ℕ) : ℕ := 5*N+1

theorem long_tendsto : Tendsto long atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k] with N hN
  unfold long
  omega

theorem cut_order (N Q : ℕ) (hα : 0 ≤ rankAlpha Q) : smallCut (3*N) Q ≤ smallCut (3*long N) Q := by
  apply Nat.floor_le_floor
  apply Real.rpow_le_rpow (Nat.cast_nonneg _)
  · exact_mod_cast (show 3*N ≤ 3*long N by unfold long; omega)
  · positivity

theorem long_le_short_sq {N : ℕ} (hN : 2 ≤ N) : (3*long N : ℕ) ≤ (3*N)^2 := by
  have ht : 0 ≤ ((N : ℤ)-2)^2 := sq_nonneg _
  have hN' : (2 : ℤ) ≤ N := by exact_mod_cast hN
  have he : (15 : ℤ)*N+3 ≤ (3*(N : ℤ))^2 := by nlinarith only [ht,hN']
  unfold long
  exact_mod_cast (show (3 : ℤ)*(5*(N : ℤ)+1) ≤ (3*(N : ℤ))^2 by linarith only [he])

theorem common_cut_small {N Q : ℕ} (hN : 2 ≤ N) (hα : 0 ≤ rankAlpha Q)
    (hα' : 2*rankAlpha Q ≤ 1/262144) : smallCut (3*long N) Q ≤ FareyBrun.cut (3*N) 131072 := by
  apply Nat.floor_le_floor
  have hB : 1 ≤ ((3*N : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hB' : (((3*long N : ℕ) : ℝ)) ≤ (((3*N : ℕ) : ℝ))^2 := by exact_mod_cast long_le_short_sq hN
  calc
    _ ≤ ((((3*N : ℕ) : ℝ))^2)^(2*rankAlpha Q) := Real.rpow_le_rpow (Nat.cast_nonneg _) hB' (by positivity)
    _ = (((3*N : ℕ) : ℝ))^(2*(2*rankAlpha Q)) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg (3*N))]
      norm_num only [Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hα'])

theorem logs {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((3*N : ℕ) : ℝ) ≤ Real.log ((3*long N : ℕ) : ℝ) ∧
      Real.log ((3*long N : ℕ) : ℝ) ≤ 2*Real.log ((3*N : ℕ) : ℝ) ∧
      Real.log (((3*long N : ℕ) : ℝ)+3) ≤ 2*Real.log (((3*N : ℕ) : ℝ)+3) := by
  let B := 3*N
  let C := 3*long N
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
  have hC : 0 < (C : ℝ) := Nat.cast_pos.mpr (by dsimp only [C,long]; omega)
  have hBC : (B : ℝ) ≤ C := Nat.cast_le.mpr (by dsimp only [B,C,long]; omega)
  have hSq : (C : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast long_le_short_sq hN
  have h₁ := Real.log_le_log hB hBC
  have h₂ := Real.log_le_log hC hSq
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  have hSq' : (C : ℝ)+3 ≤ ((B : ℝ)+3)^2 := by nlinarith only [hSq,hB]
  have h₃ := Real.log_le_log (by positivity) hSq'
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  exact ⟨h₁,h₂,h₃⟩

theorem square_cutoffs {N Q b W K : ℕ} {η τ c₀ C δ : ℝ} (hN : 2 ≤ N)
    (hL : RankedBlock N Q b W K η τ c₀ C δ) (hR : RankedBlock (long N) Q b W K η τ c₀ C δ) :
    (((3*long N : ℕ) : ℝ)^(1/32 : ℝ) ≤ roughCut (3*N) η) ∧
      (((3*long N : ℕ) : ℝ)^(1/32 : ℝ) ≤ roughCut (3*long N) η) := by
  let B := 3*N
  let C' := 3*long N
  have hB : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr (by dsimp only [B]; omega)
  have hC : 1 ≤ (C' : ℝ) := Nat.one_le_cast.mpr (by dsimp only [C',long]; omega)
  have hSq : (C' : ℝ) ≤ (B : ℝ)^2 := by exact_mod_cast long_le_short_sq hN
  constructor
  · have he : ((B : ℝ)^2)^(1/32 : ℝ) = (B : ℝ)^(1/16 : ℝ) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg B)]
      norm_num
    exact ((Real.rpow_le_rpow (Nat.cast_nonneg C') hSq (by norm_num : (0 : ℝ) ≤ 1/32)).trans_eq he).trans
      ((Real.rpow_le_rpow_of_exponent_le hB (by norm_num)).trans hL.levels.rough_lo)
  · exact (Real.rpow_le_rpow_of_exponent_le hC (by norm_num)).trans hR.levels.rough_lo

private theorem eventually_long_fourier_height {κ : ℝ} (hκ : 0<κ) (hκ₁ : κ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, (long N : ℝ)^(1-κ/2) ≤ (N : ℝ)^(1-κ/4) := by
  have ht := ((tendsto_rpow_atTop (show 0<κ/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((6 : ℝ)^(1-κ/2))
  filter_upwards [ht,eventually_ge_atTop (1 : ℕ)] with N ht hN
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hA : (long N : ℝ) ≤ 6*(N : ℝ) := by exact_mod_cast (show long N ≤ 6*N by unfold long; omega)
  have hB : 0 ≤ 1-κ/2 := by linarith only [hκ₁]
  calc
    _ ≤ (6*(N : ℝ))^(1-κ/2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hA hB
    _ = (6 : ℝ)^(1-κ/2)*(N : ℝ)^(1-κ/2) := Real.mul_rpow (by norm_num) hN'.le
    _ ≤ (N : ℝ)^(κ/4)*(N : ℝ)^(1-κ/2) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← Real.rpow_add hN']; congr 1; ring

theorem simultaneous_masks {Q : ℕ} (hα : 0<rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1) (H j : ℕ) :
    let κ := savingExponent (rankAlpha Q)
    let γ := maskExponent (rankAlpha Q) H j
    let ζ := γ/8
    ∀ᶠ N : ℕ in atTop,
      let M := long N
      let Y := powerFloor (3*N) γ
      2 ≤ Y ∧ Y ≤ smallCut (3*N) Q ∧ smallCut (3*N) Q ≤ smallCut (3*M) Q ∧
        0<ζ ∧ ζ ≤ 1 ∧ ζ*Real.log (((3*M : ℕ) : ℝ)+3) ≤ Real.log (Y : ℝ) ∧
        ∀ (b W K : ℕ) (η τ c₀ C δ : ℝ) (P_L P_R : Chen39PeriodicBrunMask.LocalPredicate),
          RankedBlock N Q b W K η τ c₀ C δ → RankedBlock M Q b W K η τ c₀ C δ →
          FourierBound (Ioc N (2*N))
            (fun v => canonicalU N Q b η τ v*Chen39PeriodicBrunMask.upper P_L Y H j v) ((N : ℝ)^(1-κ/4)) ∧
          FourierBound (Ioc N (2*N))
            (fun u => canonicalU M Q b η τ (5*u+1)*Chen39PeriodicBrunMask.upper P_R Y H j (5*u+1)) ((N : ℝ)^(1-κ/4)) := by
  intro κ γ ζ
  have hκ : 0<κ := by unfold κ savingExponent; positivity
  have hκ₁ : κ ≤ 1 := by unfold κ savingExponent; linarith only [hα₁]
  have hγ : 0<γ := by unfold γ maskExponent; positivity
  have hγa : γ ≤ rankAlpha Q := by
    unfold γ maskExponent
    exact div_le_self hα.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) H,Nat.cast_nonneg (α := ℝ) j]))
  have hR := power_cutoff_log_scale hγ (show γ ≤ 2*rankAlpha Q by linarith only [hγa,hα])
  have hMask := Chen39PeriodicBrunMask.fourier_upper_power hγ.le H j (mask_exponent_slack hα H j)
  filter_upwards [hR,hMask,long_tendsto.eventually hMask,eventually_long_fourier_height hκ hκ₁,
    eventually_ge_atTop (2 : ℕ)] with N hCut hL hR hHeight hN
  intro M Y
  obtain ⟨hY,hYw,hYP,hYLog⟩ := hCut
  have hζ : 0<ζ := by unfold ζ; positivity
  have hζ₁ : ζ ≤ 1 := by unfold ζ; linarith only [hγa,hα₁]
  have hYlog' : ζ*Real.log (((3*M : ℕ) : ℝ)+3) ≤ Real.log (Y : ℝ) :=
    ((mul_le_mul_of_nonneg_left (logs hN).2.2 hζ.le).trans_eq (by unfold ζ; ring)).trans hYLog
  refine ⟨hY,hYw,cut_order N Q hα.le,hζ,hζ₁,hYlog',?_⟩
  intro b W K η τ c₀ C δ P_L P_R hBlockL hBlockR
  have hYP' : (Y : ℝ) ≤ ((3*M : ℕ) : ℝ)^γ := hYP.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by dsimp only [M,long]; omega)) hγ.le)
  have hLeft := hL P_L Y hY hYP (Ioc N (2*N)) _ hBlockL.fourier
  have hRight := hR P_R Y hY hYP' (Ioc M (2*M)) _ hBlockR.fourier
  exact ⟨hLeft.mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by linarith only [hκ])),
    (Chen39FiveDilatedFourier.fourier_affine (d := 5) (c := 1) (by decide) hRight).mono hHeight⟩

#print axioms logs
#print axioms common_cut_small
#print axioms square_cutoffs
#print axioms simultaneous_masks

end Chen39FiveDilatedScale
