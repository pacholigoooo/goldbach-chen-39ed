import Chen39CompanionCrossBias

/-! The deterministic floor in the physical deficit survives deletion of
all nearby right endpoints. -/

set_option autoImplicit false

namespace Chen39CompanionLongBias

open Finset Filter ArithmeticFunction ChenSquareSample
open Chen39CompanionCrossDeficit Chen39CompanionCrossBias Chen39CompanionJ2Carrier
open Chen39PrimeQEarlyBandTransfer Chen39PrimeQForwardTransfer Chen39PrimeQWholeWindow
open Chen39HardCentralCount
open ChenSquareSample.ChenMinor (powerFloor)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open scoped Classical Topology

noncomputable section

/-- Both right endpoints are literal members of the same proven candidate
pool at each target. All pairs with distance at most X^θ can be removed
while retaining the logarithmic-scale cubic deficit lower bound. -/
theorem actual_raw_long_cross_lower {θ : ℝ} (hθ : 0≤θ) (hθ₁ : θ<1) :
    ∃ (K : ℕ) (c d ρ : ℝ), 0<c ∧ 0<d ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ (E : Finset ℕ) (S : ℕ→Finset ℕ),
        (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        let T := hardWindow X\E
        let w := powerFloor X (companionExponent K)
        (∀ n∈T, d*(X:ℝ)/Real.log X^6≤((S n).card:ℝ) ∧
          ∀ q∈S n, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
            q%1050=rightWheel n ∧
            RightData (companionBound K) X w q (921/10000) (companionExponent K) (fun _ _ => True)) ∧
        c*(X:ℝ)^3/Real.log X^14≤
          ∑ n ∈ T,crossAt w w S S (fun p => ¬shortLag (powerFloor X θ) p) n := by
  obtain ⟨K,c,d,ρ,hc,hd,hρ,hρ₁,hStage⟩ := actual_raw_deficit_square_lower
  let M := 2*Real.log (5:ℝ)
  let C := 18*M^2
  have hM : 0<M := by dsimp only [M]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  have hBound := raw_lower_exceeds_power (half_pos hc) hC (sub_pos.mpr hθ₁)
  have hPow := ((tendsto_rpow_atTop (exponent_pos K)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (5:ℝ)
  refine ⟨K,c/2,d,ρ,half_pos hc,hd,hρ,hρ₁,?_⟩
  filter_upwards [hStage,hBound,hPow,eventually_ge_atTop (480:ℕ)] with X hStage hBound hPow hX
  obtain ⟨E,S,hE,hS,hRaw⟩ := hStage
  let T := hardWindow X\E
  let w := powerFloor X (companionExponent K)
  let H := powerFloor X θ
  let L := Real.log (X:ℝ)
  let Short := fun n => crossAt w w S S (shortLag H) n
  let Long := fun n => crossAt w w S S (fun p => ¬shortLag H p) n
  refine ⟨E,S,hE,hS,?_⟩
  change (c/2)*(X:ℝ)^3/L^14≤ ∑ n ∈ T,Long n
  have hw : 5≤w := Nat.le_floor hPow
  have hReal : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hXpos : (0:ℝ)<X := zero_lt_one.trans_le hReal
  have hXA : (1:ℝ)≤(X:ℝ)^θ := Real.one_le_rpow hReal hθ
  have hH : (H:ℝ)≤(X:ℝ)^θ := Nat.floor_le (by positivity)
  have hT : T⊆range (2*X+1) := by
    intro n hn
    have hw' := (mem_filter.mp (mem_sdiff.mp hn).1).1
    exact mem_range.mpr (by have h := (mem_Icc.mp (mem_filter.mp hw').1).2; omega)
  have hTC : (T.card:ℝ)≤3*(X:ℝ) := by
    have h := (card_le_card hT).trans_eq (card_range _)
    exact (Nat.cast_le.mpr h).trans (by push_cast; linarith only [hReal])
  have hInputs (n : ℕ) (hn : n∈T) (q : ℕ) (hq : q∈S n) : HardData w q ∧ q∈range (X+1) := by
    obtain ⟨he,_,_,hRow,dq⟩ := (hS n hn).2 q hq
    obtain ⟨hnW,hHard⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    have hMod := (mem_filter.mp hnW).2
    obtain ⟨_,_,_,_,_,_,_,_,hFive,_⟩ := all_target_rows hMod (by omega : q≤n) hRow
    obtain ⟨hLo,hHi⟩ := mem_Ioc.mp dq.window
    change 5*X/6<q at hLo
    change q≤7*(5*X)/40 at hHi
    have hs := dq.squarefree
    change Squarefree ((q*(q+2))*((q+6)*(q+8))) at hs
    exact ⟨⟨by omega,hFive.mpr hHard,hs.of_mul_left.of_mul_right,hs.of_mul_right.of_mul_right,
      dq.cleanV,dq.cleanU⟩,mem_range.mpr (by omega)⟩
  have hShort : ∑ n ∈ T,Short n≤C*(X:ℝ)^(3-(1-θ)) := calc
    _ ≤ ∑ _n ∈ T,((X:ℝ)+1)*(2*(H:ℝ)+1)*M^2 :=
      sum_le_sum (fun n hn => short_piece_upper hw hw
        (fun q hq => (hInputs n hn q hq).1) (fun q hq => (hInputs n hn q hq).1)
        (fun q hq => (hInputs n hn q hq).2))
    _ = (T.card:ℝ)*(((X:ℝ)+1)*(2*(H:ℝ)+1)*M^2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3*(X:ℝ))*( (2*(X:ℝ))*(3*(X:ℝ)^θ)*M^2 ) := by
      apply mul_le_mul hTC _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul (by linarith only [hReal]) (by linarith only [hXA,hH])
        (by positivity) (by positivity)
    _ = C*((X:ℝ)^2*(X:ℝ)^θ) := by dsimp only [C]; ring
    _ = _ := by
      have he : ((2:ℕ):ℝ)+θ=3-(1-θ) := by push_cast; ring
      rw [←Real.rpow_natCast (X:ℝ) 2,←Real.rpow_add hXpos,he]
  have hId : (∑ n ∈ T,Short n)+(∑ n ∈ T,Long n) =
      ∑ n ∈ T,(JointDeficit w (S n))^2 := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun n _ => (cross_partition w w n S S (shortLag H)).trans (by rw [pow_two])
  change c*(X:ℝ)^3/L^14 ≤ _ at hRaw
  change _ < (c/2)*(X:ℝ)^3/L^14 at hBound
  have hH₂ := hShort.trans hBound.le
  have hHalf : c*(X:ℝ)^3/L^14 = 2*((c/2)*(X:ℝ)^3/L^14) := by ring
  linarith only [hRaw,hId,hH₂,hHalf]

end

end Chen39CompanionLongBias

#print axioms Chen39CompanionLongBias.actual_raw_long_cross_lower
