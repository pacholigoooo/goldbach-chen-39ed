import Chen39FilteredHyperbola

namespace Chen39FilteredLowerTail

open Finset Filter Chen39FilteredHyperbola Chen39HighPowerInventory
  Chen39FilteredEndpoint Chen39HyperbolaWeights Sol39Chen
open scoped Classical
noncomputable section

private theorem threshold_bound (d n : ℕ) :
    let B := n+8
    threshold d n ≤ (288/Real.log 2)*(B:ℝ)^exponent d*Real.log B^10 := by
  let B := n+8
  have hB : (2:ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by dsimp [B]; omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
  have hratio : 1 ≤ Real.log B/Real.log 2 := (one_le_div hlog).mpr hl
  have hx := Real.natLog_le_logb B 2
  change (Nat.log 2 B:ℝ) ≤ Real.log B/Real.log (2:ℕ) at hx
  norm_num only [Nat.cast_ofNat] at hx
  have hc : ((Nat.log 2 B+1:ℕ):ℝ) ≤ 2*(Real.log B/Real.log 2) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hratio,hx]
  change 144*((Nat.log 2 B+1:ℕ):ℝ)*(B:ℝ)^exponent d*Real.log B^9 ≤ _
  calc _ ≤ 144*(2*(Real.log B/Real.log 2))*(B:ℝ)^exponent d*Real.log B^9 := by gcongr
       _ = _ := by dsimp only [B]; ring

theorem eventually_threshold_le (d : ℕ) {s : ℝ} (hs : exponent d < s) :
    ∀ᶠ n : ℕ in atTop, threshold d n ≤ ((n+8:ℕ):ℝ)^s := by
  let K := 288/Real.log 2
  have hK : 0<K := by dsimp [K]; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop (10:ℝ) (sub_pos.mpr hs)).bound
    (show 0<1/K by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog)
  filter_upwards [eventually_ge_atTop N] with n hn
  let B := n+8
  have hB : 0<(B:ℝ) := by dsimp [B]; positivity
  have h := hN B (by dsimp [B]; omega)
  change ‖Real.log (B:ℝ)^(10:ℝ)‖ ≤ 1/K*‖(B:ℝ)^(s-exponent d)‖ at h
  rw [show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg B) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hB.le _)] at h
  calc _ ≤ K*(B:ℝ)^exponent d*Real.log B^10 := threshold_bound d n
       _ ≤ K*(B:ℝ)^exponent d*(1/K*(B:ℝ)^(s-exponent d)) :=
         mul_le_mul_of_nonneg_left h (by positivity)
       _ = (B:ℝ)^exponent d*(B:ℝ)^(s-exponent d) := by field_simp
       _ = _ := by rw [←Real.rpow_add hB]; congr 1; ring

def low (d : ℕ) (s : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc (X+X/2+1) (2*X)).filter fun n => n%6=4 ∧
    tripleMass (filtered (d+2)) n ≤ ((n+8:ℕ):ℝ)^s

def LowerTail (d : ℕ) (s : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((low d s X).card:ℝ) ≤ C*(X:ℝ)^(1-δ)

theorem frozen_of_lower_tail {d : ℕ} {s : ℝ} (hs : exponent d < s)
    (htail : LowerTail d s) : FrozenRightBound := by
  obtain ⟨δ,C,hδ,hδ',hC,T,hT⟩ := htail
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_threshold_le d hs)
  refine ⟨δ,C,hδ,hδ',hC,max N T,fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t:=low d s X) ?_)) (hT X (by omega))
  intro n hn
  obtain ⟨hw,hm,hfail⟩ := mem_filter.mp hn
  have hlo := (mem_Icc.mp hw).1
  exact mem_filter.mpr ⟨hw,hm,(le_of_not_gt (fun h => hfail (representation_of_threshold h))).trans
    (hN n (by omega))⟩

theorem squares {s : ℝ} (hs : 2/3 < s) (h : LowerTail 1 s) : FrozenRightBound :=
  frozen_of_lower_tail (by norm_num [exponent]; exact hs) h

theorem squares_cubes {s : ℝ} (hs : 3/5 < s) (h : LowerTail 3 s) : FrozenRightBound :=
  frozen_of_lower_tail (by norm_num [exponent]; exact hs) h

/-- The cutoff d is fixed independently of the window. -/
theorem fixed_cutoff_for_epsilon {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, exponent d < 1/2+ε ∧ (LowerTail d (1/2+ε) → FrozenRightBound) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hprod := (div_lt_iff₀ hε).mp hd
  have hs : exponent d < 1/2+ε := by
    unfold exponent
    apply add_lt_add_right
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [hprod,hε,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hε.le]
  exact ⟨d,hs,frozen_of_lower_tail hs⟩

#print axioms frozen_of_lower_tail
#print axioms squares_cubes
#print axioms fixed_cutoff_for_epsilon

end
end Chen39FilteredLowerTail
