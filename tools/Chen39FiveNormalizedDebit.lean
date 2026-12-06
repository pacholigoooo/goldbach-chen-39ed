import Chen39FiveNormalizedMoment
import QuantRowsToJoint39DebitBudget

/-! The original last-occupied-block debit in both normalized directions. -/
namespace Chen39FiveNormalizedDebit

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open Chen39FiveNormalized Chen39FiveNormalizedRoots Chen39FiveNormalizedMoment ChenEightAffineMoment39
open ChenSquareSample.ChenMinor QuantRowsToJoint39ExplicitFourier
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos ChenSquareSample.BrunCut.rank_sum
  ChenSquareSample.ChenMinor.squares_total
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39FiveNormalizedMoment.physical_forms from Chen39FiveNormalizedMoment

def endpoint (s : ℕ) (reflected : Bool) (v : ℕ) : ℕ := if reflected then s-v else v

private theorem adjacent_le_full {N s v : ℕ} (hN : 3 ≤ N) (hv : v ∈ Ioc N (2*N))
    (hu : s-v ∈ Ioc N (2*N)) (m : ℕ) (reflected : Bool) :
    divisorMoment m (endpoint s reflected v) ≤ ∏ i, ((forms s i v).divisors.card : ℝ)^m := by
  let f (i : Fin 8) := ((forms s i v).divisors.card : ℝ)^m
  have hF (i : Fin 8) : 1 ≤ f i := one_le_pow₀ (Nat.one_le_cast.mpr
    (ChenSquareSample.RoughModel.tau_pos (Chen39FiveNormalizedMoment.physical_forms hN hv hu i).1))
  have hprod (B : Finset (Fin 8)) : (∏ i ∈ B, f i) ≤ ∏ i, f i :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun i _ => zero_le_one.trans (hF i))
      (fun i _ _ => hF i)
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have h34 : (3 : Fin 8) ≠ 4 := by decide
  cases reflected
  · simpa [f,forms,endpoint,divisorMoment,h01] using hprod {0,1}
  · simpa [f,forms,endpoint,divisorMoment,h34] using hprod {3,4}

/-- This estimate controls either of the old rank costs on the same true eight
forms. Both masks in the old debit ensure the `Y`-clean hypothesis. -/
theorem relative_old_rank_debit (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s z Y b Q : ℕ) (A : Finset ℕ) (reflected : Bool) (α δ : ℝ),
        s % 6 = 4 → 2 ≤ Y → Y ≤ z → z ≤ FareyBrun.cut (3*N) 131072 → D+3 ≤ b →
        (∀ v ∈ A, v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v ∧
          ∀ p ∈ Y.primesLE, (v : ZMod p) ∉ roots s p) →
        0 < α → α ≤ 1 → α*Real.log (((3*N : ℕ) : ℝ)+3) ≤ Real.log (Y : ℝ) → 0 ≤ δ →
        (∑ v ∈ A, tolerance z (endpoint s reflected v) δ * pairEnvelope z b Q (endpoint s reflected v) *
          divisorMoment m (endpoint s reflected v)) ≤
          C*((3*N : ℕ) : ℝ)*density (roots s) z*((δ+18/(2 : ℝ)^Q)/α^D) := by
  obtain ⟨C,D,hC,hMoment⟩ := physical_eight_divisor_moment (m+2)
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hMoment,eventually_ge_atTop (3 : ℕ)] with N hMoment' hN
    s z Y b Q A reflected α δ hs hY hYz hCut hb hA hα hα₁ hLogY hδ
  let B := 3*N
  let a := endpoint s reflected
  let V := C*(B : ℝ)*density (roots s) z
  let G (v : ℕ) := divisorMoment (m+2) (a v)
  let Cuv (w v : ℕ) := Clean w (a v) ∧ Clean w (a v+2)
  let incl (w v : ℕ) := if Cuv w v then G v else 0
  let cj (j : Index z) := (2*(j.val : ℝ)+3)^2 / (2 : ℝ)^deg b Q j
  have hZ : 2 ≤ z := hY.trans hYz
  have hLogZ : α*Real.log ((B : ℝ)+3) ≤ Real.log (z : ℝ) :=
    hLogY.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < Y)) (Nat.cast_le.mpr hYz))
  have hPos (v : ℕ) (hv : v ∈ A) : 0 < a v := by
    obtain ⟨hv₅,_⟩ := mem_Ioc.mp (hA v hv).1
    obtain ⟨hu₅,_⟩ := mem_Ioc.mp (hA v hv).2.1
    cases reflected <;> simp [a,endpoint] <;> omega
  have hG (v : ℕ) : 0 ≤ G v := by dsimp only [G,divisorMoment]; positivity
  have hi (w v : ℕ) : 0 ≤ incl w v := by dsimp only [incl]; split_ifs <;> simp_all
  have hc (j : Index z) : 0 ≤ cj j := by dsimp only [cj]; positivity
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg B))
    (ChenEightDensity39.density_pos (roots s) z (fun p hp => (roots_local s p hp).2)).le
  have hPoint (v : ℕ) (hv : v ∈ A) :
      tolerance z (a v) δ*pairEnvelope z b Q (a v)*divisorMoment m (a v) ≤
        δ*incl z v + ∑ j : Index z, cj j*incl (bottom j) v := by
    have hp := hPos v hv
    have hrest : 0 ≤ ∑ j : Index z, cj j*incl (bottom j) v :=
      sum_nonneg (fun j _ => mul_nonneg (hc j) (hi _ _))
    by_cases hzC : Clean z (a v) ∧ Clean z (a v+2)
    · have hm : divisorMoment m (a v) ≤ G v := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hp)) (by omega)
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))) (by omega)
        · positivity
        · positivity
      simp only [tolerance,ite_eq_left hzC,pairEnvelope,(envelope_clean hZ hzC.1 b Q).1,
        (envelope_clean hZ hzC.2 b Q).1,mul_one,incl,Cuv]
      exact (mul_le_mul_of_nonneg_left hm hδ).trans (by linarith only [hrest])
    · simp only [tolerance,ite_eq_right hzC,one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hi z v)))
      by_cases he : pairEnvelope z b Q (a v) = 0
      · rw [he,zero_mul]
        exact hrest
      obtain ⟨j,h₁,h₂,hj⟩ := last_occupied hZ hp b Q m hzC he
      apply le_trans _ (single_le_sum (s := (univ : Finset (Index z)))
        (f := fun i => cj i*incl (bottom i) v)
        (fun i _ => mul_nonneg (hc i) (hi _ _)) (mem_univ j))
      simpa only [incl,Cuv,ite_eq_left (And.intro h₁ h₂),cj,G] using hj
  have hRow (w : ℕ) (hw : w ≤ z) : (∑ v ∈ A, incl w v) ≤ V*logRatio B (min w Y)^D := by
    dsimp only [incl]
    rw [← sum_filter]
    have hmoment := hMoment' s (A.filter (Cuv w)) (min w Y) z hs
      ((min_le_left ..).trans hw) hCut (fun v hv => by
        obtain ⟨hvL,hvR,hWh,hCl⟩ := hA v (mem_filter.mp hv).1
        exact ⟨hvL,hvR,hWh,fun p hp => hCl p
          (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (min_le_right ..),Nat.prime_of_mem_primesLE hp⟩)⟩)
    apply (sum_le_sum (fun v hv => ?_)).trans hmoment
    obtain ⟨hL,hR,_,_⟩ := hA v (mem_filter.mp hv).1
    exact adjacent_le_full hN hL hR (m+2) reflected
  have hRatio (w : ℕ) : 0 ≤ logRatio B w := by
    unfold logRatio
    have h₁ := Real.log_nonneg (show 1 ≤ (B : ℝ)+3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
    have h₂ := Real.log_nonneg (show 1 ≤ (w : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) w])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hFullY : logRatio B Y ≤ 1/α := full_log_ratio hα hα₁ (by omega) hLogY
  have hZR : logRatio B (min z Y) ≤ 1/α := by simpa only [min_eq_right hYz] using hFullY
  have hZRow := (hRow z le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hRatio (min z Y)) hZR D) hV)
  have hJRatio (j : Index z) : logRatio B (min (bottom j) Y) ≤ (2 : ℝ)^(j.val+1)/α := by
    rcases le_total (bottom j) Y with h | h
    · rw [min_eq_left h]
      exact ChenSquareSample.RoughModel.edge_log_ratio hα hα₁ (by omega) hLogZ (j.val+1)
    · rw [min_eq_right h]
      exact hFullY.trans (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hα.le)
  have hJRow (j : Index z) := (hRow (bottom j) (bottom_le hZ j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hRatio (min (bottom j) Y)) (hJRatio j) D) hV)
  apply (sum_le_sum hPoint).trans
  rw [sum_add_distrib,← mul_sum,sum_comm]
  simp_rw [← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hZRow hδ)
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hJRow j) (hc j))).trans
  have hterm (j : Index z) : cj j*(V*((2 : ℝ)^(j.val+1)/α)^D) =
      V*(cj j*((2 : ℝ)^(j.val+1)/α)^D) := by ring
  simp_rw [hterm]
  rw [← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (ChenSquareSample.BrunCut.rank_sum (z := z) b Q D hb hα) hV
  apply (add_le_add le_rfl hh).trans_eq
  change δ*(V*(1/α)^D) + V*(18/((2 : ℝ)^Q*α^D)) = V*((δ+18/(2 : ℝ)^Q)/α^D)
  rw [one_div_pow]
  field_simp

/-- The actual canonical old debit, including the square tail, can be
charged in either direction with the opposite masked weight. -/
theorem weighted_canonical_old_debit :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s Q b W K Y : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (right : Bool) (g : ℕ → ℝ),
        let B := 3*N
        let w := smallCut B Q
        let z := roughCut B η
        let L := Real.log (B : ℝ)
        RankedBlock N Q b W K η τ c₀ C δ →
        0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ w → D+3 ≤ b →
        s % 6 = 4 → (∀ v ∈ A, v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v ∧
          ∀ p ∈ Y.primesLE, (v : ZMod p) ∉ roots s p) →
        0 < ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) →
        0 ≤ M → (∀ v ∈ A, g v ≤ M) →
        (∑ v ∈ A, canonicalDebit N Q b η C δ (endpoint s right v)*g v) ≤
          M*((16*C^3*L)*(C₁*(B : ℝ)*density (roots s) w*((δ+18/(2 : ℝ)^Q)/ζ^D)) +
            L*((B/z : ℕ) : ℝ)) := by
  obtain ⟨C₁,D,hC₁,hCost⟩ := relative_old_rank_debit 2
  refine ⟨C₁,D,hC₁,?_⟩
  filter_upwards [hCost,eventually_ge_atTop (2 : ℕ)] with N hCost' hN
    s Q b W K Y η τ c₀ C δ ζ M A right g B w z L hBlock hC hδ hY hYw hb hs hA hζ hζ₁ hLogY hM hg
  let a := endpoint s right
  have hI (v : ℕ) (hv : v ∈ A) : a v ∈ Ioc N (2*N) := by
    cases right
    · exact (hA v hv).1
    · exact (hA v hv).2.1
  have hinj : Set.InjOn a (A : Set ℕ) := by
    intro v hv u hu h
    cases right
    · exact h
    · have hV := (mem_Ioc.mp (hA _ hv).2.1).1
      have hU := (mem_Ioc.mp (hA _ hu).2.1).1
      change s-v = s-u at h
      omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hz : 0 < z := Nat.cast_pos.mp ((Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < B by unfold B; omega)) _).trans_le hBlock.sieve.z_min)
  have hSq := ChenSquareSample.ChenMinor.squares_total (A := A.image a) hz (fun n hn => by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    have hh := (mem_Ioc.mp (hI v hv)).2
    unfold B
    omega) hL
  rw [sum_image (fun u hu v hv h => hinj hu hv h)] at hSq
  have hRank := hCost' s w Y b Q A right ζ δ hs hY hYw hBlock.small.cutoffB hb hA hζ hζ₁ hLogY hδ
  have hsum : (∑ v ∈ A, canonicalDebit N Q b η C δ (a v)) =
      (16*C^3*L)*(∑ v ∈ A, errorWeight w b Q δ (a v)) + ∑ v ∈ A, squares B z (a v) := by
    calc
      _ = ∑ v ∈ A, ((16*C^3*L)*errorWeight w b Q δ (a v) + squares B z (a v)) := by
        apply sum_congr rfl
        intro v hv
        simp only [canonicalDebit,onBlock,ite_eq_left (hI v hv),debit,B,w,z,L]
      _ = _ := by rw [sum_add_distrib,← mul_sum]
  calc
    _ ≤ ∑ v ∈ A, M*canonicalDebit N Q b η C δ (a v) := by
      apply sum_le_sum
      intro v hv
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg v hv) (QuantRowsToJoint39DebitBudget.canonical_debit_nonneg hC hδ)
    _ = M*((16*C^3*L)*(∑ v ∈ A, errorWeight w b Q δ (a v)) + ∑ v ∈ A, squares B z (a v)) := by
      rw [← mul_sum,hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hRank (by positivity)) hSq) hM

#print axioms relative_old_rank_debit
#print axioms weighted_canonical_old_debit

end Chen39FiveNormalizedDebit
