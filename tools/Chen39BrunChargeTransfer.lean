import Chen39PeriodicBrunMask
import ChenEightAffineMoment39
import QuantRowsToJoint39DebitBudget

/-! Summing the two Brun rank costs against a supplied common slice moment. -/
namespace Chen39BrunChargeTransfer

open Finset ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open ChenEightAffineMoment39 QuantRowsToJoint39ExplicitFourier
open scoped Classical BigOperators

open private ChenSquareSample.RoughModel.tau_pos ChenSquareSample.BrunCut.rank_sum
  ChenSquareSample.ChenMinor.squares_total from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Auxiliary.geometric_rank_payment from QuantRowsToJoint39Auxiliary

theorem log_ratio_nonneg (B y : ℕ) : 0 ≤ logRatio B y := by
  unfold logRatio
  have hB := Real.log_nonneg (show 1 ≤ (B : ℝ)+3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
  have hy := Real.log_nonneg (show 1 ≤ (y : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
  exact div_nonneg (by linarith only [hB]) (by linarith only [hy])

theorem old_rank_charge {A : Finset ℕ} {a : ℕ → ℕ} {B w Y b Q D m : ℕ} {V ζ δ : ℝ}
    (hY : 2 ≤ Y) (hYw : Y ≤ w) (hb : D+3 ≤ b) (hV : 0 ≤ V)
    (hPos : ∀ v ∈ A, 0<a v) (hζ : 0<ζ) (hζ₁ : ζ ≤ 1) (hLog : ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ))
    (hδ : 0 ≤ δ) (hSlice : ∀ y ≤ w,
      (∑ v ∈ A.filter (fun v => Clean y (a v) ∧ Clean y (a v+2)), divisorMoment (m+2) (a v)) ≤ 
        V*logRatio B (min y Y)^D) :
    (∑ v ∈ A, tolerance w (a v) δ*pairEnvelope w b Q (a v)*divisorMoment m (a v)) ≤ 
      V*((δ+18/(2 : ℝ)^Q)/ζ^D) := by
  let G (v : ℕ) := divisorMoment (m+2) (a v)
  let inc (y v : ℕ) := if Clean y (a v) ∧ Clean y (a v+2) then G v else 0
  let coeff' (j : Index w) := (2*(j.val : ℝ)+3)^2/(2 : ℝ)^deg b Q j
  have hw := hY.trans hYw
  have hLogw := hLog.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<Y)) (Nat.cast_le.mpr hYw))
  have hG (v : ℕ) : 0 ≤ G v := by dsimp only [G,divisorMoment]; positivity
  have hi (y v : ℕ) : 0 ≤ inc y v := by dsimp only [inc]; split_ifs <;> simp_all
  have hCoeff (j : Index w) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hPoint (v : ℕ) (hv : v ∈ A) :
      tolerance w (a v) δ*pairEnvelope w b Q (a v)*divisorMoment m (a v) ≤ 
        δ*inc w v+ ∑ j : Index w, coeff' j*inc (bottom j) v := by
    have hv₀ := hPos v hv
    have hRest : 0 ≤ ∑ j : Index w, coeff' j*inc (bottom j) v :=
      sum_nonneg fun j _ => mul_nonneg (hCoeff j) (hi _ _)
    by_cases hClean : Clean w (a v) ∧ Clean w (a v+2)
    · have hm : divisorMoment m (a v) ≤ G v := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hv₀)) (by omega)
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))) (by omega)
        · positivity
        · positivity
      simp only [tolerance,ite_eq_left hClean,pairEnvelope,(envelope_clean hw hClean.1 b Q).1,
        (envelope_clean hw hClean.2 b Q).1,mul_one,inc]
      exact (mul_le_mul_of_nonneg_left hm hδ).trans (by linarith only [hRest])
    · simp only [tolerance,ite_eq_right hClean,one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hi w v)))
      by_cases he : pairEnvelope w b Q (a v)=0
      · rw [he,zero_mul]
        exact hRest
      obtain ⟨j,h₁,h₂,hj⟩ := last_occupied hw hv₀ b Q m hClean he
      apply le_trans _ (single_le_sum (s := (univ : Finset (Index w)))
        (f := fun i => coeff' i*inc (bottom i) v) (fun i _ => mul_nonneg (hCoeff i) (hi _ _)) (mem_univ j))
      simpa only [inc,ite_eq_left (And.intro h₁ h₂),coeff',G] using hj
  have hRow (y : ℕ) (hy : y ≤ w) : (∑ v ∈ A, inc y v) ≤ V*logRatio B (min y Y)^D := by
    dsimp only [inc]
    rw [← sum_filter]
    exact hSlice y hy
  have hY' : logRatio B Y ≤ 1/ζ := full_log_ratio hζ hζ₁ (by omega) hLog
  have hw' : logRatio B (min w Y) ≤ 1/ζ := by simpa only [min_eq_right hYw] using hY'
  have hWrow := (hRow w le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_ratio_nonneg B (min w Y)) hw' D) hV)
  have hjRatio (j : Index w) : logRatio B (min (bottom j) Y) ≤ (2 : ℝ)^(j.val+1)/ζ := by
    rcases le_total (bottom j) Y with h | h
    · rw [min_eq_left h]
      exact ChenSquareSample.RoughModel.edge_log_ratio hζ hζ₁ (by omega) hLogw (j.val+1)
    · rw [min_eq_right h]
      exact hY'.trans (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hζ.le)
  have hjRow (j : Index w) := (hRow (bottom j) (bottom_le hw j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_ratio_nonneg B _) (hjRatio j) D) hV)
  apply (sum_le_sum hPoint).trans
  rw [sum_add_distrib,← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hWrow hδ)
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hjRow j) (hCoeff j))).trans
  have hterm (j : Index w) : coeff' j*(V*((2 : ℝ)^(j.val+1)/ζ)^D) =
      V*(coeff' j*((2 : ℝ)^(j.val+1)/ζ)^D) := by ring
  simp_rw [hterm]
  rw [← mul_sum]
  have h := mul_le_mul_of_nonneg_left (ChenSquareSample.BrunCut.rank_sum (z := w) b Q D hb hζ) hV
  apply (add_le_add le_rfl h).trans_eq
  change δ*(V*(1/ζ)^D)+V*(18/((2 : ℝ)^Q*ζ^D)) = V*((δ+18/(2 : ℝ)^Q)/ζ^D)
  rw [one_div_pow]
  field_simp

theorem weighted_old_charge {A : Finset ℕ} {a : ℕ → ℕ} {N B Q b W K Y D : ℕ}
    {η τ c₀ C δ ζ V M : ℝ} {g : ℕ → ℝ} (hb : RankedBlock N Q b W K η τ c₀ C δ)
    (hN : 2 ≤ N) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hY : 2 ≤ Y) (hD : D+3 ≤ b) (hV : 0 ≤ V)
    (hζ : 0<ζ) (hζ₁ : ζ ≤ 1) (hLog : ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ))
    (hInj : Set.InjOn a (A : Set ℕ)) (hA : ∀ v∈A, a v ∈ Ioc N (2*N))
    (hM : 0 ≤ M) (hg : ∀ v ∈ A,g v ≤ M)
    (hYw : Y ≤ smallCut (3*N) Q)
    (hSlice : ∀ y ≤ smallCut (3*N) Q,
      (∑ v ∈ A.filter (fun v => Clean y (a v) ∧ Clean y (a v+2)), divisorMoment 4 (a v)) ≤ 
        V*logRatio B (min y Y)^D) :
    let B₁ := 3*N
    let z := roughCut B₁ η
    let L := Real.log (B₁ : ℝ)
    (∑ v ∈ A, canonicalDebit N Q b η C δ (a v)*g v) ≤ 
      M*((16*C^3*L)*(V*((δ+18/(2 : ℝ)^Q)/ζ^D))+L*((B₁/z : ℕ) : ℝ)) := by
  intro B₁ z L
  let w := smallCut (3*N) Q
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hz : 0<z := Nat.cast_pos.mp ((Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0<B₁ by unfold B₁; omega)) _).trans_le hb.sieve.z_min)
  have hSq := ChenSquareSample.ChenMinor.squares_total (A := A.image a) hz (fun n hn => by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    have hh := (mem_Ioc.mp (hA v hv)).2
    unfold B₁
    omega) hL
  rw [sum_image (fun _ hu _ hv h => hInj hu hv h)] at hSq
  have hRank := old_rank_charge (m := 2) (Q := Q) hY hYw hD hV
    (fun v hv => (Nat.zero_le _).trans_lt (mem_Ioc.mp (hA v hv)).1)
    hζ hζ₁ hLog hδ hSlice
  have hsum : (∑ v ∈ A, canonicalDebit N Q b η C δ (a v)) =
      (16*C^3*L)*(∑ v ∈ A, errorWeight w b Q δ (a v))+∑ v ∈ A,squares B₁ z (a v) := by
    calc
      _ = ∑ v ∈ A, ((16*C^3*L)*errorWeight w b Q δ (a v)+squares B₁ z (a v)) := by
        apply sum_congr rfl
        intro v hv
        simp only [canonicalDebit,onBlock,ite_eq_left (hA v hv),debit,B₁,w,z,L]
      _ = _ := by rw [sum_add_distrib,← mul_sum]
  calc
    _ ≤ ∑ v ∈ A, M*canonicalDebit N Q b η C δ (a v) := by
      apply sum_le_sum
      intro v hv
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg v hv) (QuantRowsToJoint39DebitBudget.canonical_debit_nonneg hC hδ)
    _ = M*((16*C^3*L)*(∑ v ∈ A, errorWeight w b Q δ (a v))+∑ v ∈ A,squares B₁ z (a v)) := by rw [← mul_sum,hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hRank (by positivity)) hSq) hM

theorem auxiliary_gap_charge {A : Finset ℕ} {a : ℕ → ℕ} {P : Chen39PeriodicBrunMask.LocalPredicate}
    {G : ℕ → ℝ} {B Y H b D m : ℕ} {V ζ : ℝ} (hY : 2 ≤ Y) (hb : D+1 ≤ 2*b)
    (hV : 0 ≤ V) (hG : ∀ v∈A, 0 ≤ G v) (hζ : 0<ζ) (hζ₁ : ζ ≤ 1)
    (hLog : ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ))
    (hPoint : ∀ v∈A, divisorMoment m (a v)*((Chen39PeriodicBrunMask.argument P Y (a v)).divisors.card : ℝ)^2 ≤ G v)
    (hSlice : ∀ j : Index Y, (∑ v ∈ A.filter (fun v => Clean (bottom j)
      (Chen39PeriodicBrunMask.argument P Y (a v))), G v) ≤ V*logRatio B (bottom j)^D) :
    (∑ v ∈ A, divisorMoment m (a v)*
      (Chen39PeriodicBrunMask.upper P Y H b (a v)-Chen39PeriodicBrunMask.selector P Y (a v))) ≤ 
      V*(2*(2/ζ)^D/(2 : ℝ)^(2*H)) := by
  let coeff' (j : Index Y) := 1/(2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j
  let inc (j : Index Y) (v : ℕ) := if Clean (bottom j) (Chen39PeriodicBrunMask.argument P Y (a v)) then G v else 0
  have hi (j : Index Y) (v : ℕ) (hv : v∈A) : 0 ≤ inc j v := by dsimp only [inc]; split_ifs <;> simp_all
  have hc (j : Index Y) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hRow (j : Index Y) : (∑ v∈ A, inc j v) ≤ V*((2 : ℝ)^(j.val+1)/ζ)^D := by
    dsimp only [inc]
    rw [← sum_filter]
    exact (hSlice j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_ratio_nonneg B _) (ChenSquareSample.RoughModel.edge_log_ratio hζ hζ₁ (by omega) hLog (j.val+1)) D) hV)
  have hPt (v : ℕ) (hv : v∈A) : divisorMoment m (a v)*
      (Chen39PeriodicBrunMask.upper P Y H b (a v)-Chen39PeriodicBrunMask.selector P Y (a v)) ≤ 
      ∑ j : Index Y, coeff' j*inc j v := by
    let gap := Chen39PeriodicBrunMask.upper P Y H b (a v)-Chen39PeriodicBrunMask.selector P Y (a v)
    have hgap₀ : 0 ≤ gap := sub_nonneg.mpr (Chen39PeriodicBrunMask.selector_bounds hY H b (a v) (P := P)).2
    by_cases hg : 0<gap
    · obtain ⟨j,hClean,_,hCost⟩ := Chen39PeriodicBrunMask.bottom_rank_payment hY H b (a v) hg
      apply le_trans _ (single_le_sum (f := fun i => coeff' i*inc i v)
        (fun i _ => mul_nonneg (hc i) (hi i v hv)) (mem_univ j))
      have hD : 0 ≤ divisorMoment m (a v) := by unfold divisorMoment; positivity
      change divisorMoment m (a v)*gap ≤ _
      calc
        _ ≤ divisorMoment m (a v)*(((Chen39PeriodicBrunMask.argument P Y (a v)).divisors.card : ℝ)^2 /
                (2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j) := mul_le_mul_of_nonneg_left hCost hD
        _ = coeff' j *(divisorMoment m (a v)*((Chen39PeriodicBrunMask.argument P Y (a v)).divisors.card : ℝ)^2) := by
          dsimp only [coeff']
          ring
        _ ≤ _ := by simpa only [inc,ite_eq_left hClean] using mul_le_mul_of_nonneg_left (hPoint v hv) (hc j)
    · change divisorMoment m (a v)*gap ≤ _
      rw [le_antisymm (le_of_not_gt hg) hgap₀,mul_zero]
      exact sum_nonneg fun i _ => mul_nonneg (hc i) (hi i v hv)
  apply (sum_le_sum hPt).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hRow j) (hc j)).trans
  have he (j : Index Y) : coeff' j*(V*((2 : ℝ)^(j.val+1)/ζ)^D) =
      V*(coeff' j*((2 : ℝ)^(j.val+1)/ζ)^D) := by ring
  simp_rw [he]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (QuantRowsToJoint39Auxiliary.geometric_rank_payment H b D hb hζ) hV

#print axioms old_rank_charge
#print axioms weighted_old_charge
#print axioms auxiliary_gap_charge

end Chen39BrunChargeTransfer
