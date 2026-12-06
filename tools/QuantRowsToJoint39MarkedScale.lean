import QuantRowsToJoint39MarkerBands
import QuantRowsToJoint39MarkedGenuine

/-! The genuine prime marker bands fit the physical box and the original
Fourier budget. All scale estimates are uniform once the exponent is fixed. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39MarkerBands
open scoped Classical BigOperators Topology
noncomputable section

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

def firstMarks (N : ℕ) (γ : ℝ) : Finset ℕ := primeBand (3*N) (2*γ) (3*γ)

def secondMarks (N : ℕ) (γ : ℝ) : Finset ℕ := primeBand (3*N) (4*γ) (5*γ)

def markerCap (γ : ℝ) : ℝ := (1/γ)^2

structure MarkerGeometry (N : ℕ) (γ : ℝ) : Prop where
  separated : Disjoint (firstMarks N γ) (secondMarks N γ)
  first : ∀ r ∈ firstMarks N γ, r.Prime ∧ 8 < r ∧ powerFloor (3*N) γ < r
  second : ∀ s ∈ secondMarks N γ, s.Prime ∧ 8 < s ∧ powerFloor (3*N) γ < s
  modulus : ∀ r ∈ firstMarks N γ, ∀ s ∈ secondMarks N γ, 16*(1050*(r*s)) ≤ N
  first_proper : ∀ q ∈ Ioc N (2*N), ∀ r ∈ firstMarks N γ, r.Prime ∧ r < q+6
  second_proper : ∀ q ∈ Ioc N (2*N), ∀ s ∈ secondMarks N γ, s.Prime ∧ s ≠ 5 ∧ 5*s < q+8
  cap : ∀ q ∈ Ioc N (2*N), markCount (firstMarks N γ) (secondMarks N γ) q ≤ markerCap γ

theorem marker_card_product_le (N : ℕ) (γ : ℝ) (hN : 0 < N) :
    ((firstMarks N γ).card : ℝ) * (secondMarks N γ).card ≤ ((3*N:ℕ):ℝ)^(8*γ) := by
  have hB : 0 < ((3*N:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ ((3*N:ℕ):ℝ)^(3*γ) * ((3*N:ℕ):ℝ)^(5*γ) :=
      mul_le_mul (band_card_le _ _ _) (band_card_le _ _ _) (Nat.cast_nonneg _)
        (Real.rpow_nonneg hB.le _)
    _ = _ := by rw [← Real.rpow_add hB]; congr 1; ring

theorem eventually_marker_geometry {γ : ℝ} (hγ : 0 < γ) (hγ₀ : γ ≤ 1/64) :
    ∀ᶠ N : ℕ in atTop, MarkerGeometry N γ := by
  have hScale := ChenSquareSample.ChenMinor.tendsto_triple_nat
  have hR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hScale
  have hMin := ((tendsto_rpow_atTop hγ).comp hR).eventually_ge_atTop (9:ℝ)
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hR).eventually_ge_atTop (50400:ℝ)
  filter_upwards [hMin,hGrow,eventually_ge_atTop (120:ℕ)] with N hMin hGrow hN
  let B := 3*N
  have hB : (1:ℝ) < B := Nat.one_lt_cast.mpr (by dsimp [B]; omega)
  have hBp : 0 < (B:ℝ) := zero_lt_one.trans hB
  change (9:ℝ) ≤ (B:ℝ)^γ at hMin
  change (50400:ℝ) ≤ (B:ℝ)^(1/2:ℝ) at hGrow
  have hBig := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hBp.le (1/2:ℝ))
  have hSquare : (B:ℝ)^(1/2:ℝ) * (B:ℝ)^(1/2:ℝ) = B := by
    rw [← Real.rpow_add hBp]
    norm_num
  rw [hSquare] at hBig
  have hCast : (B:ℝ) = 3*(N:ℝ) := by simp [B]
  have hEnd : (16800:ℝ)*(B:ℝ)^(1/2:ℝ) ≤ N := by linarith only [hBig,hCast]
  have hEnd' : (5:ℝ)*(B:ℝ)^(1/2:ℝ) ≤ N := by
    exact (mul_le_mul_of_nonneg_right (by norm_num : (5:ℝ)≤16800)
      (Real.rpow_nonneg hBp.le _)).trans hEnd
  have hR' (r : ℕ) (hr : r ∈ firstMarks N γ) :=
    (mem_primeBand.mp (show r ∈ primeBand B (2*γ) (3*γ) from hr))
  have hS' (s : ℕ) (hs : s ∈ secondMarks N γ) :=
    (mem_primeBand.mp (show s ∈ primeBand B (4*γ) (5*γ) from hs))
  have hPow₂ : (B:ℝ)^γ ≤ (B:ℝ)^(2*γ) := Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
  have hPow₄ : (B:ℝ)^γ ≤ (B:ℝ)^(4*γ) := Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
  have hRlow (r : ℕ) (hr : r ∈ firstMarks N γ) : (B:ℝ)^γ < r := hPow₂.trans_lt (hR' r hr).2.1
  have hSlow (s : ℕ) (hs : s ∈ secondMarks N γ) : (B:ℝ)^γ < s := hPow₄.trans_lt (hS' s hs).2.1
  have hRup (r : ℕ) (hr : r ∈ firstMarks N γ) : (r:ℝ) ≤ (B:ℝ)^(1/2:ℝ) :=
    (hR' r hr).2.2.trans (Real.rpow_le_rpow_of_exponent_le hB.le (by linarith only [hγ₀]))
  have hSup (s : ℕ) (hs : s ∈ secondMarks N γ) : (s:ℝ) ≤ (B:ℝ)^(1/2:ℝ) :=
    (hS' s hs).2.2.trans (Real.rpow_le_rpow_of_exponent_le hB.le (by linarith only [hγ₀]))
  have hR8 (r : ℕ) (hr : r ∈ firstMarks N γ) : 8 < r := by
    have h := hMin.trans_lt (hRlow r hr)
    exact_mod_cast ((by norm_num : (8:ℝ)<9).trans h)
  have hS8 (s : ℕ) (hs : s ∈ secondMarks N γ) : 8 < s := by
    have h := hMin.trans_lt (hSlow s hs)
    exact_mod_cast ((by norm_num : (8:ℝ)<9).trans h)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro p hp hq
    have h := (hS' p hq).2.1
    have hMono : (B:ℝ)^(3*γ) ≤ (B:ℝ)^(4*γ) :=
      Real.rpow_le_rpow_of_exponent_le hB.le (by linarith)
    exact (not_lt_of_ge ((hR' p hp).2.2.trans hMono)) h
  · intro r hr
    refine ⟨(hR' r hr).1,hR8 r hr,?_⟩
    change ⌊(B:ℝ)^γ⌋₊ < r
    exact (Nat.floor_lt (by positivity)).mpr (hRlow r hr)
  · intro s hs
    refine ⟨(hS' s hs).1,hS8 s hs,?_⟩
    change ⌊(B:ℝ)^γ⌋₊ < s
    exact (Nat.floor_lt (by positivity)).mpr (hSlow s hs)
  · intro r hr s hs
    have hProd : (r:ℝ)*s ≤ (B:ℝ)^(8*γ) := by
      refine (mul_le_mul (hR' r hr).2.2 (hS' s hs).2.2 (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hBp]
      congr 1
      ring
    have hNprod : (16800:ℝ)*((r:ℝ)*s) ≤ N := by
      exact (mul_le_mul_of_nonneg_left
        (hProd.trans (Real.rpow_le_rpow_of_exponent_le hB.le (by linarith only [hγ₀])))
        (by norm_num)).trans hEnd
    rw [← mul_assoc]
    exact_mod_cast hNprod
  · intro q hq r hr
    have hn : (r:ℝ) ≤ N := (hRup r hr).trans ((by
      have h := Real.rpow_nonneg hBp.le (1/2:ℝ)
      linarith only [h] : (B:ℝ)^(1/2:ℝ) ≤ 5*(B:ℝ)^(1/2:ℝ)).trans hEnd')
    have hrN : r ≤ N := by exact_mod_cast hn
    exact ⟨(hR' r hr).1,(hrN.trans_lt (mem_Ioc.mp hq).1).trans_le (by omega)⟩
  · intro q hq s hs
    have hsn : (5:ℝ)*(s:ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_left (hSup s hs) (by norm_num)).trans hEnd'
    have hsN : 5*s ≤ N := by exact_mod_cast hsn
    exact ⟨(hS' s hs).1,by have := hS8 s hs; omega,
      (hsN.trans_lt (mem_Ioc.mp hq).1).trans_le (by omega)⟩
  · intro q hq
    have hqB₁ : q+6 ≤ B := by have := (mem_Ioc.mp hq).2; dsimp [B]; omega
    have hqB₂ : q+8 ≤ B := by have := (mem_Ioc.mp hq).2; dsimp [B]; omega
    have hBN : 1 < B := by dsimp [B]; omega
    have h₁ := markedCount_le hBN (by omega : 0 < q+6) hqB₁ hγ
      (fun r hr => ⟨(hR' r hr).1,(hRlow r hr).le⟩)
    have h₂ := markedCount_le hBN (by omega : 0 < q+8) hqB₂ hγ
      (fun s hs => ⟨(hS' s hs).1,(hSlow s hs).le⟩)
    have hK := Nat.floor_le (by positivity : 0 ≤ 1/γ)
    rw [markCount_eq,markerCap,pow_two]
    exact mul_le_mul ((Nat.cast_le.mpr h₁).trans hK) ((Nat.cast_le.mpr h₂).trans hK)
      (Nat.cast_nonneg _) (by positivity)

theorem eventually_marker_fourier {γ κ : ℝ} (hγ : 0 < γ) (hγ₀ : γ ≤ 1)
    (hκ : 8*γ < κ/4) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℝ, MarkerGeometry N γ →
      FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-κ/2)) →
      FourierBound (Ioc N (2*N))
        (fun q => u q * normalizedMarks N (firstMarks N γ) (secondMarks N γ) (markerCap γ) q)
        ((N:ℝ)^(1-κ/4)) := by
  have hE : 0 < κ/4 - 8*γ := by linarith only [hκ]
  have hGrowth := ((tendsto_rpow_atTop hE).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((3:ℝ)^(8*γ))
  filter_upwards [hGrowth,eventually_ge_atTop (1:ℕ)] with N hGrow hN
  intro u hGeo hU
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  change (3:ℝ)^(8*γ) ≤ (N:ℝ)^(κ/4-8*γ) at hGrow
  have hK : 0 < markerCap γ := by unfold markerCap; positivity
  have hK₁ : 1 ≤ markerCap γ := by
    unfold markerCap
    exact one_le_pow₀ ((one_le_div hγ).mpr hγ₀)
  have hF := fourier_normalized_marks (fun r hr => ⟨(hGeo.first r hr).2.1,(hGeo.first r hr).1⟩)
    (fun s hs => ⟨(hGeo.second s hs).2.1,(hGeo.second s hs).1⟩) hGeo.separated hK hU
  apply hF.mono
  calc
    _ ≤ ((firstMarks N γ).card:ℝ) * (secondMarks N γ).card * (N:ℝ)^(1-κ/2) :=
      div_le_self (by positivity) hK₁
    _ ≤ ((3*N:ℕ):ℝ)^(8*γ) * (N:ℝ)^(1-κ/2) :=
      mul_le_mul_of_nonneg_right (marker_card_product_le N γ (by omega)) (by positivity)
    _ ≤ _ := by
      push_cast
      rw [Real.mul_rpow (by norm_num) hn.le]
      calc
        _ ≤ (N:ℝ)^(κ/4-8*γ) * (N:ℝ)^(8*γ) * (N:ℝ)^(1-κ/2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGrow (by positivity)) (by positivity)
        _ = _ := by rw [←Real.rpow_add hn, ←Real.rpow_add hn]; congr 1; ring

#print axioms eventually_marker_geometry
#print axioms eventually_marker_fourier

end
end QuantRowsToJoint39MarkedOverlap