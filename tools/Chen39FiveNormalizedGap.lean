import Chen39FiveNormalizedMask
import Chen39FiveNormalizedDebit

/-! The two auxiliary gaps use the same eight-root Euler measure as the model. -/
namespace Chen39FiveNormalizedGap

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open Chen39FiveNormalized Chen39FiveNormalizedRoots Chen39FiveNormalizedMoment
open Chen39FiveNormalizedMask Chen39FiveNormalizedDebit ChenEightAffineMoment39
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39FiveNormalizedMoment.physical_forms from Chen39FiveNormalizedMoment
open private QuantRowsToJoint39Auxiliary.geometric_rank_payment from QuantRowsToJoint39Auxiliary
open private Chen39FiveNormalizedDebit.adjacent_le_full from Chen39FiveNormalizedDebit

private theorem branch_moment_le_full {N s v : ℕ} (hN : 3 ≤ N) (hv : v ∈ Ioc N (2*N))
    (hu : s-v ∈ Ioc N (2*N)) (m : ℕ) (right : Bool) :
    branchMoment right m (endpoint s right v) ≤ ∏ i, ((forms s i v).divisors.card : ℝ)^m := by
  let f (i : Fin 8) := ((forms s i v).divisors.card : ℝ)^m
  have hF (i : Fin 8) : 1 ≤ f i := one_le_pow₀ (Nat.one_le_cast.mpr
    (ChenSquareSample.RoughModel.tau_pos (Chen39FiveNormalizedMoment.physical_forms hN hv hu i).1))
  have hProd (B : Finset (Fin 8)) : (∏ i ∈ B, f i) ≤ ∏ i, f i :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun i _ => zero_le_one.trans (hF i))
      (fun i _ _ => hF i)
  cases right
  · simpa [f,forms,endpoint,branchMoment,divisorMoment,mul_assoc] using hProd {0,1,2}
  · simpa [f,forms,endpoint,branchMoment,divisorMoment,mul_assoc] using hProd {3,4,5,6,7}

private theorem branch_mono {right : Bool} {n y z : ℕ} (hle : y ≤ z)
    (h : branchClean right z n) : branchClean right y n := by
  intro p hp
  obtain ⟨hpLe,hpP⟩ := Nat.mem_primesLE.mp hp
  exact h p (Nat.mem_primesLE.mpr ⟨hpLe.trans hle,hpP⟩)

private theorem both_branches_roots {s v y : ℕ} {right : Bool} (hv : 0 < v) (hu : 0 < s-v)
    (h₁ : branchClean right y (endpoint s right v))
    (h₂ : branchClean (!right) y (endpoint s (!right) v)) :
    ∀ p ∈ y.primesLE, (v : ZMod p) ∉ roots s p := by
  have hpair : branchClean false y v ∧ branchClean true y (s-v) := by
    cases right
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  intro p hp
  by_cases h7 : 7 < p
  · apply (nat_roots_iff (Nat.prime_of_mem_primesLE hp) h7 hv hu).mpr
    obtain ⟨h₀,h₁,h₂,_⟩ := hpair.1 p hp
    obtain ⟨h₃,h₄,h₅,hR⟩ := hpair.2 p hp
    obtain ⟨h₆,h₇⟩ := hR rfl
    intro i
    fin_cases i <;> simpa [forms]
  · rw [roots,ite_eq_right h7]
    exact notMem_empty _

/-- On a physical row the auxiliary gap in either direction, multiplied by
the adjacent-pair moment of the old signed residual, is charged at the full
eight-root density. The partner is the exact mask at `Y`. -/
theorem relative_gap_charge (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s Y w H b : ℕ) (A : Finset ℕ) (right : Bool) (ζ : ℝ),
        s % 6 = 4 → 2 ≤ Y → Y ≤ w → w ≤ FareyBrun.cut (3*N) 131072 → D+1 ≤ 2*b →
        (∀ v ∈ A, v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v ∧
          branchClean (!right) Y (endpoint s (!right) v)) →
        0 < ζ → ζ ≤ 1 → ζ*Real.log (((3*N : ℕ) : ℝ)+3) ≤ Real.log (Y : ℝ) →
        (∑ v ∈ A, divisorMoment m (endpoint s right v)*
          (upperMask right Y H b (endpoint s right v)-exactMask right Y (endpoint s right v))) ≤
          C*((3*N : ℕ) : ℝ)*density (roots s) w*(2*(2/ζ)^D/(2 : ℝ)^(2*H)) := by
  obtain ⟨C,D,hC,hMom⟩ := physical_eight_divisor_moment (m+2)
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hMom,eventually_ge_atTop (3 : ℕ)] with N hMom' hN
    s Y w H b A right ζ hs hY hYw hW hb hA hζ hζ₁ hLogY
  let B := 3*N
  let V := C*(B : ℝ)*density (roots s) w
  let a := endpoint s right
  let G (v : ℕ) (k : ℕ) := ∏ i, ((forms s i v).divisors.card : ℝ)^k
  let coeff' (j : Index Y) := 1/(2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j
  let clean (j : Index Y) (v : ℕ) := branchClean right (bottom j) (a v)
  let inc (j : Index Y) (v : ℕ) := if clean j v then G v (m+2) else 0
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg B))
    (ChenEightDensity39.density_pos (roots s) w (fun p hp => (roots_local s p hp).2)).le
  have hG (v k : ℕ) : 0 ≤ G v k := by dsimp only [G]; positivity
  have hCoeff (j : Index Y) : 0 ≤ coeff' j := by dsimp only [coeff']; positivity
  have hInc (j : Index Y) (v : ℕ) : 0 ≤ inc j v := by dsimp only [inc]; split_ifs <;> simp_all
  have hPos (v : ℕ) (hv : v ∈ A) : 0 < v ∧ 0 < s-v :=
    ⟨(Nat.zero_le N).trans_lt (mem_Ioc.mp (hA v hv).1).1,
      (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA v hv).2.1).1⟩
  have hRow (j : Index Y) : (∑ v ∈ A, inc j v) ≤ V*(((2 : ℝ)^(j.val+1))/ζ)^D := by
    have hjY := bottom_le hY j
    dsimp only [inc]
    rw [← sum_filter]
    have h := hMom' s (A.filter (clean j)) (bottom j) w hs (hjY.trans hYw) hW (by
      intro v hv
      obtain ⟨hvA,hvJ⟩ := mem_filter.mp hv
      obtain ⟨hL,hR,hWheel,hOther⟩ := hA v hvA
      exact ⟨hL,hR,hWheel,both_branches_roots (hPos v hvA).1 (hPos v hvA).2 hvJ (branch_mono hjY hOther)⟩)
    have hRatio : logRatio B (bottom j) ≤ ((2 : ℝ)^(j.val+1))/ζ :=
      ChenSquareSample.RoughModel.edge_log_ratio hζ hζ₁ (by omega) hLogY (j.val+1)
    have hRatio₀ : 0 ≤ logRatio B (bottom j) := by
      unfold logRatio
      have ha := Real.log_nonneg (show 1 ≤ (B : ℝ)+3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
      have hbb := Real.log_nonneg (show 1 ≤ (bottom j : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) (bottom j)])
      exact div_nonneg (by linarith only [ha]) (by linarith only [hbb])
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio₀ hRatio D) hV)
  have hPoint (v : ℕ) (hv : v ∈ A) : divisorMoment m (a v)*
      (upperMask right Y H b (a v)-exactMask right Y (a v)) ≤ ∑ j : Index Y, coeff' j*inc j v := by
    obtain ⟨hL,hR,_,_⟩ := hA v hv
    have hApos : 0 < a v := by
      cases right
      · exact (hPos v hv).1
      · exact (hPos v hv).2
    let e := upperMask right Y H b (a v)-exactMask right Y (a v)
    have he₀ : 0 ≤ e := sub_nonneg.mpr
      (Chen39PeriodicBrunMask.selector_bounds (P := localHit right) hY H b (a v)).2
    by_cases he : 0 < e
    · obtain ⟨j,hClean,hCost⟩ := actual_bottom_payment right hApos hY H b he
      have hD := Chen39FiveNormalizedDebit.adjacent_le_full hN hL hR m right
      have hM := branch_moment_le_full hN hL hR 2 right
      have hGmul : G v m * G v 2 = G v (m+2) := by
        simp only [G,pow_add,prod_mul_distrib]
      apply le_trans _ (single_le_sum (f := fun i => coeff' i*inc i v)
        (fun i _ => mul_nonneg (hCoeff i) (hInc i v)) (mem_univ j))
      calc
        _ ≤ G v m * (branchMoment right 2 (a v)/(2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j) :=
          mul_le_mul hD hCost he₀ (hG v m)
        _ ≤ G v m * (G v 2/(2 : ℝ)^QuantRowsToJoint39Auxiliary.rank H b j) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hM (by positivity)) (hG v m)
        _ = _ := by
          have hJ : clean j v := hClean
          dsimp only [coeff',inc]
          rw [ite_eq_left hJ,← hGmul]
          ring
    · change divisorMoment m (a v)*e ≤ _
      rw [le_antisymm (le_of_not_gt he) he₀,mul_zero]
      exact sum_nonneg (fun i _ => mul_nonneg (hCoeff i) (hInc i v))
  apply (sum_le_sum hPoint).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hRow j) (hCoeff j))).trans
  have he (j : Index Y) : coeff' j*(V*(((2 : ℝ)^(j.val+1))/ζ)^D) =
      V*(coeff' j*(((2 : ℝ)^(j.val+1))/ζ)^D) := by ring
  simp_rw [he]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (QuantRowsToJoint39Auxiliary.geometric_rank_payment H b D hb hζ) hV

#print axioms relative_gap_charge

end Chen39FiveNormalizedGap
