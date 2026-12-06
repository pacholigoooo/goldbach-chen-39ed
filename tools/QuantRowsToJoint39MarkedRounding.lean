import QuantRowsToJoint39MarkedMain

/-! Absolute interval rounding for the widened model, followed by the
uniform loss after summing a power-size family of marked moduli. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

private theorem eventually_absolute_rounding :
    ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 →
      sixRounding w ≤ ((3*N:ℕ):ℝ)^(1/4:ℝ) := by
  obtain ⟨C, hC, hWidth⟩ := ChenSquareSample.ChenMinor.width_log
  have hLog := ChenPrescribedProgressions.log_power_le 1 (by norm_num : (0 : ℝ) < 1 / 8)
     (show 0 < 1 / (2 * C) by positivity)
  have hL₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hBproof := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (hLog.and hL₁)
  filter_upwards [hBproof, eventually_ge_atTop (2 : ℕ)] with N hBproof hN w hw hwcut
  obtain ⟨hLog,hL₁⟩ := hBproof
  let B := 3 * N
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hB₁ : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hBpos : 0 < (B : ℝ) := zero_lt_one.trans_le hB₁
  have hwB := hwcut.trans ((FareyBrun.cut_le_sqrt B 131072 hB (by decide)).trans (Nat.sqrt_le_self B))
  have hwR : (w : ℝ) ≤ (B : ℝ) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hwcut).trans (Nat.floor_le (Real.rpow_nonneg hBpos.le _))
  have hWpow : ((w ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ (1 / 8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hwR _).trans
    rw [← Real.rpow_mul_natCast hBpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hB₁ (by norm_num)
  have hL₁' : 1 ≤ Real.log (B : ℝ) := hL₁
  have hwidth : ChenSquareSample.BrunCut.width w ≤ (B : ℝ) ^ (1 / 8 : ℝ) := calc
    _ ≤ C * (1 + Real.log (B : ℝ)) := hWidth B w (by omega) hwB
    _ ≤ (2 * C) * (Real.log (B : ℝ)) := by
      have h : 1 + Real.log (B : ℝ) ≤ 2 * Real.log (B : ℝ) := by linarith only [hL₁']
      exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring)
    _ ≤ _ := by
      change Real.log (B : ℝ) ^ 1 ≤ 1 / (2 * C) * (B : ℝ) ^ (1 / 8 : ℝ) at hLog
      rw [pow_one] at hLog
      apply (mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2 * C by positivity)).trans_eq
      field_simp [hC.ne']
  calc
    sixRounding w ≤ (B : ℝ) ^ (1 / 8 : ℝ) * (B : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul hwidth hWpow (by positivity) (by positivity)
    _ = (B : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hBpos]; norm_num

theorem eventually_rounding_after_marks {γ ε : ℝ} (hγ : γ ≤ 1/64) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ T w : ℕ, 2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 →
      ((3*N:ℕ):ℝ)^(8*γ) * sixRounding w ≤ ε*(N:ℝ)*density (rightRoots T) w := by
  obtain ⟨A,hA,hV⟩ := eventually_density_log
  have hScale := ChenSquareSample.ChenMinor.tendsto_triple_nat
  have hC := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hScale
  have hPowLog := hScale.eventually (ChenPrescribedProgressions.log_power_le 6
    (by norm_num : (0:ℝ)<1/8) (by norm_num : (0:ℝ)<1))
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hC).eventually_ge_atTop
    (3/(ε*A))
  filter_upwards [eventually_absolute_rounding,hV,hPowLog,hGrow,eventually_ge_atTop (1:ℕ)] with
    N hRound hV hLog hGrow hN
  intro T w hw hCut
  let B := 3*N
  let L := Real.log (B:ℝ)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBr : 1 ≤ (B:ℝ) := Nat.one_le_cast.mpr hB
  have hBp := zero_lt_one.trans_le hBr
  have hLp : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [B]; omega))
  have hwB := hCut.trans ((FareyBrun.cut_le_sqrt B 131072 hB (by decide)).trans (Nat.sqrt_le_self B))
  have hV' : A/L^6 ≤ density (rightRoots T) w := hV T w hwB
  change L^6 ≤ 1*(B:ℝ)^(1/8:ℝ) at hLog
  change (3:ℝ)/(ε*A) ≤ (B:ℝ)^(1/2:ℝ) at hGrow
  rw [one_mul] at hLog
  have hHalf : (B:ℝ)^(1/2:ℝ) * (B:ℝ)^(1/2:ℝ) = B := by
    rw [← Real.rpow_add hBp]; norm_num
  have hSmall : (B:ℝ)^(1/2:ℝ) ≤ (ε*A/3)*(B:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hBp.le (1/2:ℝ))
    rw [hHalf] at h
    have hs := (div_le_iff₀ (mul_pos hε hA)).mp (show 3*(B:ℝ)^(1/2:ℝ)/(ε*A) ≤ B by
      simpa only [div_mul_eq_mul_div, mul_assoc] using h)
    nlinarith only [hs]
  have hSize : (B:ℝ)^(3/8:ℝ) * L^6 ≤ (ε*A/3)*(B:ℝ) := by
    calc
      _ ≤ (B:ℝ)^(3/8:ℝ) * (B:ℝ)^(1/8:ℝ) :=
        mul_le_mul_of_nonneg_left hLog (Real.rpow_nonneg hBp.le _)
      _ = (B:ℝ)^(1/2:ℝ) := by rw [←Real.rpow_add hBp]; norm_num
      _ ≤ _ := hSmall
  calc
    _ ≤ (B:ℝ)^(1/8:ℝ) * (B:ℝ)^(1/4:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hBr (by linarith only [hγ]))
        (hRound w hw hCut) (by unfold sixRounding; positivity) (Real.rpow_nonneg hBp.le _)
    _ = (B:ℝ)^(3/8:ℝ) := by rw [←Real.rpow_add hBp]; norm_num
    _ ≤ (ε*A/3)*(B:ℝ)/L^6 := (le_div_iff₀ (pow_pos hLp _)).mpr hSize
    _ = ε*(N:ℝ)*(A/L^6) := by dsimp [B]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV' (by positivity)

#print axioms eventually_rounding_after_marks

end QuantRowsToJoint39MarkedOverlap