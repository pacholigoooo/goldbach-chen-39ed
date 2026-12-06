import Chen39JointRightWheel

namespace Chen39JointRightWheel

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open QuantRowsToJoint39FourMoment QuantRowsToJoint39WideWheel
open Chen39TrueRightRoughTransfer Chen39FareyDetector Chen39FareyPhysical
open Chen39FareyDispersion Chen39FareyExceptional Chen39CofactorChenCore
open scoped Classical Topology
noncomputable section

open private density_lower half_floor from Chen39FareyTrueTransfer

def wheelLow (X Z D Y r : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (contribution (small D Y) (grouped D (fun d => (w d : ℂ))) (data X Z r) n).re

def deficit (X Z D Y r : ℕ) (w : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  max 0 (3 * a - wheelLow X Z D Y r w n / ((X : ℝ) * density (rightRoots n) Z))

/-- Dimensionless one-sided second moment. The actual four right sequences and
the single left sieve are fixed before the target is chosen. Selection among
compatible rows may depend on the target and the low-frequency values. -/
def WheelLowerTail (κ θ : ℝ) : Prop :=
  ∃ a σ C : ℝ, 0 < a ∧ 0 < σ ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∃ (D : ℕ) (w : ℕ → ℝ) (pick : ℕ → ℕ), 0 < D ∧ D ^ 2 ≤ X ∧
      (∀ d ∈ Icc 1 D, |w d| ≤ 1) ∧ (∀ d ∈ Icc 1 D, w d ≠ 0 → Squarefree d) ∧
      LowerWeights D (powerFloor X κ) w ∧
      (∀ n ∈ ChenPowerRows.window X, pick n ∈ wheels ∧ compatibleRow n (pick n)) ∧
      (∑ n ∈ ChenPowerRows.window X,
        deficit X (powerFloor X κ) D (powerFloor X θ) (pick n) w a n ^ 2) ≤
          C * (X : ℝ) ^ (1 - σ)

private theorem count_bad {S : Finset ℕ} {f : ℕ → ℝ} {a J : ℝ} (ha : 0 < a)
    (h : (∑ n ∈ S, f n ^ 2) ≤ J) :
    ((S.filter (fun n => a ≤ f n)).card : ℝ) ≤ J / a ^ 2 := by
  let E := S.filter (fun n => a ≤ f n)
  apply (le_div_iff₀ (pow_pos ha 2)).mpr
  calc (E.card : ℝ) * a ^ 2 = ∑ _n ∈ E, a ^ 2 := by simp
    _ ≤ ∑ n ∈ E, f n ^ 2 := sum_le_sum fun n hn =>
      pow_le_pow_left₀ ha.le (mem_filter.mp hn).2 2
    _ ≤ ∑ n ∈ S, f n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun n _ _ => sq_nonneg (f n))
    _ ≤ J := h

theorem rough_of_wheel_lower_tail {κ θ : ℝ} (hκ : κ ≤ 1) (hθ : 0 < θ)
    (h : WheelLowerTail κ θ) : RoughTrueSupply κ := by
  obtain ⟨a,σ,C,ha,hσ,hC,hs⟩ := h
  obtain ⟨A,hA,hden⟩ := density_lower hκ
  obtain ⟨K,hK,hDisp⟩ := exceptional_power (θ := θ) (mul_pos ha hA) hθ
  let δ := min σ θ
  refine ⟨a,δ,C / a ^ 2 + 4 * K,ha,lt_min hσ hθ,by positivity,?_⟩
  filter_upwards [hs,hden,hDisp,eventually_ge_atTop (120 : ℕ)] with X hs hden hh hX
  obtain ⟨D,w,pick,hD,hDX,hw,hsf,hminor,hpick,henergy⟩ := hs
  let Z := powerFloor X κ
  let Y := powerFloor X θ
  let W := fun d : ℕ => (w d : ℂ)
  let H := (a * A) * (X : ℝ) / (1 + Real.log X) ^ 6
  let E := (ChenPowerRows.window X).filter (fun n => a ≤ deficit X Z D Y (pick n) w a n)
  let F := fun r => exceptions X D Y W (data X Z r) H
  let U := wheels.biUnion (fun r => (F r).image Fin.val)
  have hE : (E.card : ℝ) ≤ (C / a ^ 2) * (X : ℝ) ^ (1 - σ) := by
    calc _ ≤ (C * (X : ℝ) ^ (1 - σ)) / a ^ 2 := count_bad ha henergy
      _ = _ := by ring
  have hF (r : ℕ) : ((F r).card : ℝ) ≤ K * (X : ℝ) ^ (1 - θ) := by
    have h0 := hh D Y hD hDX (half_floor (by omega) hθ.le) W (data X Z r)
      (fun d hd => by simpa only [W,Complex.norm_real,Real.norm_eq_abs] using hw d hd)
      (fun d hd hn => hsf d hd (fun h0 => hn (by simp [W,h0]))) (data_bounded hX Z r)
    simpa only [show 1 - 2 * θ + θ = 1 - θ by ring] using h0
  have hU : (U.card : ℝ) ≤ 4 * K * (X : ℝ) ^ (1 - θ) := by
    have hCard : wheels.card = 4 := by decide
    calc _ ≤ ∑ r ∈ wheels, (((F r).image Fin.val).card : ℝ) := by
          exact_mod_cast (card_biUnion_le (s := wheels) (t := fun r => (F r).image Fin.val))
      _ ≤ ∑ _r ∈ wheels, K * (X : ℝ) ^ (1 - θ) :=
        sum_le_sum (fun r _ => (Nat.cast_le.mpr card_image_le).trans (hF r))
      _ = _ := by simp only [sum_const,hCard,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hsub : ChenPowerRows.window X \ enoughRough X κ a ⊆ E ∪ U := by
    intro n hn
    obtain ⟨hnw,hnot⟩ := mem_sdiff.mp hn
    by_cases he : n ∈ E
    · exact mem_union_left _ he
    apply mem_union_right
    by_contra hf
    let r := pick n
    have hr : r ∈ wheels := (hpick n hnw).1
    have hnlt : n < targetLength X := by
      have hu := (mem_Icc.mp (mem_filter.mp hnw).1).2
      unfold targetLength
      omega
    let i : Fin (targetLength X) := ⟨n,hnlt⟩
    have hni : i ∉ F r := fun hi => hf (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨i,hi,rfl⟩⟩)
    have herr : ‖error X D Y W (data X Z r) n‖ < H := lt_of_not_ge
      (fun hz => hni (mem_filter.mpr ⟨mem_univ i,hz⟩))
    have hreal : -‖error X D Y W (data X Z r) n‖ ≤ (error X D Y W (data X Z r) n).re :=
      (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
    change -‖error X D Y W (data X Z r) n‖ ≤
      (sieveSum D W (data X Z r) n).re - wheelLow X Z D Y r w n at hreal
    have hweight : H ≤ a * (X : ℝ) * density (rightRoots n) Z := by
      calc _ = a * (X : ℝ) * (A / (1 + Real.log X) ^ 6) := by unfold H; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hden n) (by positivity)
    have hBench : 0 < (X : ℝ) * density (rightRoots n) Z := by
      have hV := (show 0 < A / (1 + Real.log (X : ℝ)) ^ 6 by positivity).trans_le (hden n)
      exact mul_pos (by exact_mod_cast (show 0 < X by omega)) hV
    have hDef : deficit X Z D Y r w a n < a := lt_of_not_ge
      (fun he' => he (mem_filter.mpr ⟨hnw,he'⟩))
    have hL : 2 * a < wheelLow X Z D Y r w n / ((X : ℝ) * density (rightRoots n) Z) := by
      have hh' := (le_max_right (0 : ℝ) _).trans_lt hDef
      linarith only [hh']
    have hL' := (lt_div_iff₀ hBench).mp hL
    rw [← mul_assoc] at hL'
    have hcount := lower_count (Z := Z) (r := r) hX hnw w hminor
    exact hnot (mem_filter.mpr ⟨hnw,by linarith only [hL',hweight,herr,hreal,hcount]⟩)
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (sub_le_sub_left (min_le_left σ θ) 1)) (by positivity))
  have hU' := hU.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (sub_le_sub_left (min_le_right σ θ) 1)) (by positivity))
  calc _ ≤ (E.card : ℝ) + (U.card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by dsimp only [δ]; linarith only [hE',hU']

/-- A one-sided low-denominator estimate on the four genuine right stocks
would give the official 39ed statement, with a power exceptional set. -/
theorem frozen_of_wheel_lower_tail {κ θ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hθ : 0 < θ)
    (h : WheelLowerTail κ θ) : FrozenRightBound :=
  frozen_of_rough_true_supply hκ hκ₁ (rough_of_wheel_lower_tail hκ₁ hθ h)

#print axioms rough_of_wheel_lower_tail
#print axioms frozen_of_wheel_lower_tail

end
end Chen39JointRightWheel
