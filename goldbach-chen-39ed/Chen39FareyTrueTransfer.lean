import Chen39FareyPhysical
import Chen39FareyExceptional

namespace Chen39FareyTrueTransfer

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open QuantRowsToJoint39FourMoment Chen39TrueRightRoughTransfer Chen39FareyDetector
open Chen39FareyPhysical Chen39FareyDispersion Chen39FareyExceptional
open scoped Classical Topology
noncomputable section

def lowValue (X Z D Y : ℕ) (w : ℕ→ℝ) (n : ℕ) : ℝ :=
  (contribution (small D Y) (grouped D (fun d => (w d:ℂ))) (rightData X Z) n).re

/-- The remaining one-sided input uses denominator at most floor(X^θ).
Weights and the genuine right sequence are fixed before the target is chosen. -/
def LowSupply (κ θ : ℝ) : Prop :=
  ∃ a σ J : ℝ, 0<a ∧ 0<σ ∧ 0<J ∧ ∀ᶠ X : ℕ in atTop,
    ∃ (D : ℕ) (w : ℕ→ℝ) (E : Finset ℕ), 0<D ∧ D^2≤X ∧
      (∀ d∈Icc 1 D, |w d|≤1) ∧ (∀ d∈Icc 1 D, w d≠0 → Squarefree d) ∧
      LowerWeights D (powerFloor X κ) w ∧
      (E.card:ℝ)≤J*(X:ℝ)^(1-σ) ∧
      ∀ n ∈ ChenPowerRows.window X, n∉E →
        2*a*(X:ℝ)*density (rightRoots n) (powerFloor X κ) ≤
          lowValue X (powerFloor X κ) D (powerFloor X θ) w n

private theorem density_lower {κ : ℝ} (hκ : κ≤1) :
    ∃ A : ℝ, 0<A ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      A/(1+Real.log X)^6 ≤ density (rightRoots n) (powerFloor X κ) := by
  obtain ⟨C,hC,h⟩ := eventually_density_log
  refine ⟨C/2^6,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (3:ℕ)] with X h hX n
  have hX₁ : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
  have hx : (0:ℝ)<X := by linarith only [hX₁]
  have hZ : powerFloor X κ ≤ X := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX₁ hκ
  have hL : (0:ℝ) < 1+Real.log X := by linarith only [Real.log_natCast_nonneg X]
  have hlog : Real.log ((3*X:ℕ):ℝ) ≤ 2*(1+Real.log X) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
    have h3 := Real.log_le_log (by norm_num : (0:ℝ)<3) (Nat.cast_le.mpr hX)
    linarith
  have hpos : 0 < Real.log ((3*X:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<3*X by omega))
  apply le_trans _ (h n (powerFloor X κ) (by omega))
  rw [div_div,← mul_pow]
  exact div_le_div_of_nonneg_left hC.le (pow_pos hpos 6) (pow_le_pow_left₀ hpos.le hlog _)

private theorem half_floor {X : ℕ} (hX : 1≤X) {θ : ℝ} (hθ : 0≤θ) :
    (X:ℝ)^θ ≤ 2*(powerFloor X θ:ℝ) := by
  have hone := Real.one_le_rpow (Nat.one_le_cast.mpr hX) hθ
  have hp : 1 ≤ powerFloor X θ := Nat.le_floor (by simpa using hone)
  have hl := Nat.lt_floor_add_one ((X:ℝ)^θ)
  change (X:ℝ)^θ < (powerFloor X θ:ℝ) + 1 at hl
  have hh : (1:ℝ)≤(powerFloor X θ:ℝ) := Nat.one_le_cast.mpr hp
  linarith

theorem rough_of_low {κ θ : ℝ} (hκ : κ≤1) (hθ : 0<θ) (h : LowSupply κ θ) :
    RoughTrueSupply κ := by
  obtain ⟨a,σ,J,ha,hσ,hJ,hs⟩ := h
  obtain ⟨A,hA,hden⟩ := density_lower hκ
  obtain ⟨K,hK,hlarge⟩ := exceptional_power (θ:=θ) (mul_pos ha hA) hθ
  let δ := min σ θ
  refine ⟨a,δ,J+K,ha,lt_min hσ hθ,add_pos hJ hK,?_⟩
  filter_upwards [hs,hden,hlarge,eventually_ge_atTop (120:ℕ)] with X hs hden hh hX
  obtain ⟨D,w,E,hD,hDX,hw,hsf,hminor,hE,hlo⟩ := hs
  let Z := powerFloor X κ
  let Y := powerFloor X θ
  let W := fun d : ℕ => (w d:ℂ)
  let B := rightData X Z
  let H := (a*A)*(X:ℝ)/(1+Real.log X)^6
  let F := exceptions X D Y W B H
  let Fnat := F.image Fin.val
  have hF : (F.card:ℝ) ≤ K*(X:ℝ)^(1-θ) := by
    have h0 := hh D Y hD hDX (half_floor (by omega) hθ.le) W B
      (fun d hd => by simpa only [W,Complex.norm_real,Real.norm_eq_abs] using hw d hd)
      (fun d hd hn => hsf d hd (fun h => hn (by simp [W,h]))) (norm_right X Z)
    simpa only [show 1-2*θ+θ=1-θ by ring] using h0
  have hsub : ChenPowerRows.window X \ enoughRough X κ a ⊆ E ∪ Fnat := by
    intro n hn
    obtain ⟨hnw,hnot⟩ := mem_sdiff.mp hn
    by_cases he : n∈E
    · exact mem_union_left _ he
    apply mem_union_right
    by_contra hf
    have hnlt : n<targetLength X := by
      have hu := (mem_Icc.mp (mem_filter.mp hnw).1).2
      unfold targetLength
      omega
    let i : Fin (targetLength X) := ⟨n,hnlt⟩
    have hni : i ∉ F := fun hi => hf (mem_image.mpr ⟨i,hi,rfl⟩)
    have herr : ‖error X D Y W B n‖ < H := lt_of_not_ge
      (fun hz => hni (mem_filter.mpr ⟨mem_univ i,hz⟩))
    have hreal : -‖error X D Y W B n‖ ≤ (error X D Y W B n).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
    change -‖error X D Y W B n‖ ≤ (sieveSum D W B n).re-lowValue X Z D Y w n at hreal
    have hweight : H ≤ a*(X:ℝ)*density (rightRoots n) Z := by
      calc _ = a*(X:ℝ)*(A/(1+Real.log X)^6) := by unfold H; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hden n) (by positivity)
    have hcount := lower_count hX hnw w hminor
    change (sieveSum D W B n).re ≤ _ at hcount
    have hlow := hlo n hnw he
    change 2*a*(X:ℝ)*density (rightRoots n) Z ≤ lowValue X Z D Y w n at hlow
    exact hnot (mem_filter.mpr ⟨hnw,by linarith only [hlow,hweight,herr,hreal,hcount]⟩)
  have hx : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (sub_le_sub_left (min_le_left σ θ) 1)) hJ.le)
  have hF' := hF.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (sub_le_sub_left (min_le_right σ θ) 1)) hK.le)
  calc _ ≤ (E.card:ℝ)+(Fnat.card:ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (E.card:ℝ)+(F.card:ℝ) := add_le_add_right (Nat.cast_le.mpr card_image_le) _
    _ ≤ _ := by unfold δ; linarith only [hE',hF']

/-- The frozen 39ed statement follows from a one-sided small-denominator
estimate on the actual right tuple in the original narrow physical window. -/
theorem frozen_of_low {κ θ : ℝ} (hκ : 0<κ) (hκ₁ : κ≤1) (hθ : 0<θ)
    (h : LowSupply κ θ) : FrozenRightBound :=
  frozen_of_rough_true_supply hκ hκ₁ (rough_of_low hκ₁ hθ h)

#print axioms rough_of_low
#print axioms frozen_of_low

end
end Chen39FareyTrueTransfer
