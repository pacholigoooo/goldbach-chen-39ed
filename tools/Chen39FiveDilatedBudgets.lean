import Chen39FiveDilatedBox
import Chen39BrunChargeTransfer

/-! Directional debris in the two original scales, paid at the same seven-root product. -/
namespace Chen39FiveDilatedBudgets

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment Chen39FiveDilatedMasks Chen39FiveDilatedScale
open Chen39FiveDilatedBox (right_block_iff)
open ChenEightAffineMoment39 QuantRowsToJoint39ExplicitFourier
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos ChenSquareSample.RoughModel.tau_dvd
  ChenSquareSample.RoughModel.tau_mul_le from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def sideScale (right : Bool) (N : ℕ) : ℕ := if right then long N else N

def physicalWheel (N S : ℕ) (A : Finset ℕ) : Prop :=
  ∀ v ∈ A, v ∈ Ioc N (2*N) ∧ S-v ∈ Ioc N (2*N) ∧ wheelOk (5*S+1) v

theorem coordinate_pos {N S : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) {v : ℕ} (hv : v ∈ A) :
    0 < v ∧ v ≤ S := by
  obtain ⟨hvL,_⟩ := mem_Ioc.mp (hA v hv).1
  obtain ⟨huL,_⟩ := mem_Ioc.mp (hA v hv).2.1
  omega

theorem endpoint_in_block {N S : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) {v : ℕ} (hv : v∈A)
    (right : Bool) : endpoint S right v ∈ Ioc (sideScale right N) (2*sideScale right N) := by
  cases right
  · exact (hA v hv).1
  · exact right_block_iff.mpr (hA v hv).2.1

private theorem endpoint_pos {N S : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) {v : ℕ} (hv : v∈A)
    (right : Bool) : 0 < endpoint S right v :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp (endpoint_in_block hA hv right)).1

private theorem endpoint_inj {N S : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) (right : Bool) :
    Set.InjOn (endpoint S right) (A : Set ℕ) := by
  intro v hv u hu he
  have hV := (coordinate_pos hA hv).2
  have hU := (coordinate_pos hA hu).2
  cases right
  · exact he
  · change 5*(S-v)+1=5*(S-u)+1 at he
    omega

noncomputable def moment (S m v : ℕ) : ℝ := ∏ i, ((forms S i v).divisors.card : ℝ)^m

theorem adjacent_le_moment {N S : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) {v : ℕ}
    (hv : v∈A) (right : Bool) (m : ℕ) : divisorMoment m (endpoint S right v) ≤ moment S m v := by
  let f (i : Fin 8) := ((forms S i v).divisors.card : ℝ)^m
  have hF (i : Fin 8) : 1 ≤ f i := one_le_pow₀ (Nat.one_le_cast.mpr
    (ChenSquareSample.RoughModel.tau_pos (physical_forms (hA v hv).1 (hA v hv).2.1 i).1))
  have hprod (B : Finset (Fin 8)) : (∏ i ∈ B, f i) ≤ ∏ i, f i :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun i _ => zero_le_one.trans (hF i)) (fun i _ _ => hF i)
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have h34 : (3 : Fin 8) ≠ 4 := by decide
  cases right
  · simpa [f,forms,endpoint,divisorMoment,moment,h01] using hprod {0,1}
  · simpa [f,forms,endpoint,divisorMoment,moment,h34] using hprod {3,4}

private theorem tau_prod_le (P : Finset (Fin 8)) (f : Fin 8 → ℕ) (h : ∀ i ∈ P, 0<f i) :
    ((∏ i ∈ P,f i).divisors.card) ≤ ∏ i ∈ P,(f i).divisors.card := by
  induction P using Finset.induction with
  | empty => simp
  | @insert i P hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have hi₀ := h i (mem_insert_self _ _)
    have hP (j : Fin 8) (hj : j∈P) := h j (mem_insert_of_mem hj)
    exact (ChenSquareSample.RoughModel.tau_mul_le hi₀ (prod_pos hP)).trans (Nat.mul_le_mul_left _ (ih hP))

private theorem argument_moment {N S Y : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A) {v : ℕ}
    (hv : v∈A) (right : Bool) :
    ((Chen39PeriodicBrunMask.argument (predicates right) Y (endpoint S right v)).divisors.card : ℝ) ≤ moment S 1 v := by
  let a := endpoint S right v
  let F := forms S
  let W := ∏ i, F i v
  have hPositive (i : Fin 8) := (physical_forms (hA v hv).1 (hA v hv).2.1 i).1
  have hW : 0 < W := prod_pos fun i _ => hPositive i
  have hMark : Chen39PeriodicBrunMask.argument (predicates right) Y a ∣ W := by
    unfold Chen39PeriodicBrunMask.argument
    apply prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).prime)
    intro p hp
    have hh := (hit_iff right (endpoint_pos hA hv right)).mp (mem_filter.mp hp).2
    have hm (i : Fin 8) (hi : p ∣ F i v) : p ∣ W :=
      hi.trans (dvd_prod_of_mem (fun j => F j v) (mem_univ i))
    cases right
    · change p∣v ∨ p∣v+2 ∨ p∣Chen39FiveNormalized.restored v at hh
      rcases hh with h|h|h
      · exact hm 0 h
      · exact hm 1 h
      · exact hm 2 h
    · change p∣rightValue (S-v) ∨ p∣rightValue (S-v)+2 ∨ p∣rightValue (S-v)+6 ∨ p∣rightValue (S-v)+8 at hh
      rcases hh with h|h|h|h
      · exact hm 3 h
      · exact hm 4 h
      · exact hm 5 h
      · exact hm 6 h
  have h := (ChenSquareSample.RoughModel.tau_dvd hW hMark).trans
    (tau_prod_le univ (fun i => F i v) (fun i _ => hPositive i))
  simpa only [moment,pow_one,Nat.cast_prod,F] using (Nat.cast_le (α := ℝ)).mpr h

private theorem moment_mul (S m k v : ℕ) : moment S m v*moment S k v = moment S (m+k) v := by
  simp only [moment,pow_add,prod_mul_distrib]

noncomputable def oldTerm (S Y : ℕ) (A : Finset ℕ) (right : Bool) (d g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ A, (d (endpoint S right v)*exactMask right Y (endpoint S right v))*
    (g (endpoint S (!right) v)*exactMask (!right) Y (endpoint S (!right) v))

noncomputable def gapTerm (S Y H b : ℕ) (A : Finset ℕ) (right : Bool) (e g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ A, (|e (endpoint S right v)| * (upperMask right Y H b (endpoint S right v)-exactMask right Y (endpoint S right v)))*
    (g (endpoint S (!right) v)*exactMask (!right) Y (endpoint S (!right) v))

private theorem old_sum_eq {N S Y : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A)
    (right : Bool) (d g : ℕ → ℝ) :
    oldTerm S Y A right d g = ∑ v ∈ A.filter (fun v => clean right Y (endpoint S right v) ∧
      clean (!right) Y (endpoint S (!right) v)), d (endpoint S right v)*g (endpoint S (!right) v) := by
  rw [oldTerm,sum_filter]
  apply sum_congr rfl
  intro v hv
  rw [exactMask_eq right (endpoint_pos hA hv right),exactMask_eq (!right) (endpoint_pos hA hv (!right))]
  by_cases hR : clean right Y (endpoint S right v) <;> by_cases hL : clean (!right) Y (endpoint S (!right) v) <;> simp [*]

private theorem gap_sum_eq {N S Y H b : ℕ} {A : Finset ℕ} (hA : physicalWheel N S A)
    (right : Bool) (e g : ℕ → ℝ) :
    gapTerm S Y H b A right e g = ∑ v ∈ A.filter (fun v => clean (!right) Y (endpoint S (!right) v)),
      (|e (endpoint S right v)| * (upperMask right Y H b (endpoint S right v)-exactMask right Y (endpoint S right v)))*
        g (endpoint S (!right) v) := by
  rw [gapTerm,sum_filter]
  apply sum_congr rfl
  intro v hv
  rw [exactMask_eq (!right) (endpoint_pos hA hv (!right))]
  by_cases h : clean (!right) Y (endpoint S (!right) v) <;> simp [h]

theorem old_cost :
    ∃ (C₁ : ℝ) (D : ℕ), 0<C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (S Q b W K Y : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (right : Bool) (g : ℕ → ℝ),
        let n := sideScale right N
        let B := 3*long N
        let w := smallCut B Q
        let L := Real.log (B : ℝ)
        RankedBlock N Q b W K η τ c₀ C δ → RankedBlock (long N) Q b W K η τ c₀ C δ →
        0 ≤ rankAlpha Q → 0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ smallCut (3*N) Q → D+3 ≤ b → S%6=1 → physicalWheel N S A →
        0<ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) → 0 ≤ M → (∀ k,g k ≤ M) →
        oldTerm S Y A right (canonicalDebit n Q b η C δ) g ≤ 
          M*((16*C^3*L)*(C₁*(B : ℝ)*density (roots S) w*((δ+18/(2 : ℝ)^Q)/ζ^D)) +
            L*((B/roughCut (3*n) η : ℕ) : ℝ)) := by
  obtain ⟨C₁,D,hC₁,hMom⟩ := physical_divisor_moment 4
  refine ⟨C₁,D,hC₁,?_⟩
  filter_upwards [hMom,eventually_ge_atTop (2 : ℕ)] with N hMom' hN
    S Q b W K Y η τ c₀ C δ ζ M A right g n B w L hL hR hα hC hδ hY hYL hD hs hA hζ hζ₁ hLog hM hg
  let a := endpoint S right
  let U := A.filter (fun v => clean right Y (a v) ∧ clean (!right) Y (endpoint S (!right) v))
  let V := C₁*(B : ℝ)*density (roots S) w
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC₁.le (Nat.cast_nonneg _))
    (ChenEightDensity39.density_pos (roots S) w fun p hp => (roots_local_eight S p hp).2).le
  have hBlock : RankedBlock n Q b W K η τ c₀ C δ := by cases right <;> assumption
  have hNS : 2 ≤ n := by cases right <;> simp [n,sideScale,long] <;> omega
  have hY' : Y ≤ smallCut (3*n) Q := by cases right; exact hYL; exact hYL.trans (cut_order N Q hα)
  have hSide : smallCut (3*n) Q ≤ w := by cases right; exact cut_order N Q hα; exact le_rfl
  have hSub : physicalWheel N S U := fun v hv => hA v (mem_filter.mp hv).1
  have hSlice (y : ℕ) (hy : y ≤ smallCut (3*n) Q) :
      (∑ v ∈ U.filter (fun v => Clean y (a v) ∧ Clean y (a v+2)), divisorMoment 4 (a v)) ≤ 
        V*logRatio B (min y Y)^D := by
    let P := U.filter (fun v => Clean y (a v) ∧ Clean y (a v+2))
    have h := hMom' S P (min y Y) w hs ((min_le_left ..).trans (hy.trans hSide)) hR.small.cutoffB (by
      intro v hv
      obtain ⟨hvU,_⟩ := mem_filter.mp hv
      obtain ⟨hV,hU,hW⟩ := hSub v hvU
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hvU
      obtain ⟨hv₀,hvS⟩ := coordinate_pos hSub hvU
      exact ⟨hV,hU,hW,roots_of_both hv₀ hvS (Chen39FiveDilatedMasks.clean_mono (min_le_right ..) h₁)
        (Chen39FiveDilatedMasks.clean_mono (min_le_right ..) h₂)⟩)
    exact (sum_le_sum fun v hv => adjacent_le_moment hSub (mem_filter.mp hv).1 right 4).trans h
  have hOld := Chen39BrunChargeTransfer.weighted_old_charge hBlock hNS hC hδ hY hD hV hζ hζ₁ hLog
    (endpoint_inj hSub right) (fun v hv => endpoint_in_block hSub hv right) hM
    (fun v _ => hg (endpoint S (!right) v)) hY' hSlice
  rw [old_sum_eq hA]
  apply hOld.trans
  have hLs : Real.log ((3*n : ℕ) : ℝ) ≤ L := by cases right; exact (logs hN).1; exact le_rfl
  have hB : 3*n ≤ B := by
    cases right
    · simp only [n,sideScale,B,long,Bool.false_eq_true,ite_false]
      omega
    · exact le_rfl
  have hDvd : (((3*n/roughCut (3*n) η : ℕ)) : ℝ) ≤ ((B/roughCut (3*n) η : ℕ) : ℝ) := by
    exact_mod_cast (show 3*n/roughCut (3*n) η ≤ B/roughCut (3*n) η from Nat.div_le_div_right hB)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by positivity)) (by positivity))
    (mul_le_mul hLs hDvd (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))) hM

set_option maxHeartbeats 1500000 in
theorem gap_cost :
    ∃ (C₂ : ℝ) (D : ℕ), 0<C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (S Q b W K Y H j : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (right : Bool) (g : ℕ → ℝ),
        let n := sideScale right N
        let B := 3*long N
        let w := smallCut B Q
        let L := Real.log (B : ℝ)
        RankedBlock N Q b W K η τ c₀ C δ → RankedBlock (long N) Q b W K η τ c₀ C δ →
        0 ≤ rankAlpha Q → 0 ≤ c₀ → 0 ≤ C → δ ≤ 1 → 2 ≤ Y → Y ≤ smallCut (3*N) Q → D+1 ≤ 2*j → S%6=1 → physicalWheel N S A →
        0<ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) → 0 ≤ M → (∀ k,g k ≤ M) →
        gapTerm S Y H j A right (canonicalU n Q b η τ) g ≤ 
          M*((8+149*C^3)*L)*(C₂*(B : ℝ)*density (roots S) w)*(2*(2/ζ)^D/(2 : ℝ)^(2*H)) := by
  obtain ⟨C₂,D,hC₂,hMom⟩ := physical_divisor_moment 6
  refine ⟨C₂,D,hC₂,?_⟩
  filter_upwards [hMom,eventually_ge_atTop (2 : ℕ)] with N hMom' hN
    S Q b W K Y H j η τ c₀ C δ ζ M A right g n B w L hL hR hα hc₀ hC hδ hY hYL hD hs hA hζ hζ₁ hLog hM hg
  let a := endpoint S right
  let U := A.filter (fun v => clean (!right) Y (endpoint S (!right) v))
  let V := C₂*(B : ℝ)*density (roots S) w
  let E := (8+149*C^3)*L
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg hC₂.le (Nat.cast_nonneg _))
    (ChenEightDensity39.density_pos (roots S) w fun p hp => (roots_local_eight S p hp).2).le
  have hSub : physicalWheel N S U := fun v hv => hA v (mem_filter.mp hv).1
  have hG (v : ℕ) (_ : v∈U) : 0 ≤ moment S 6 v :=
    Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg (forms S i v).divisors.card) _
  have hBlock : RankedBlock n Q b W K η τ c₀ C δ := by cases right <;> assumption
  have hNS : 0<n := by
    cases right
    · change 0<N
      omega
    · change 0<5*N+1
      omega
  have hY' : Y ≤ smallCut (3*n) Q := by cases right; exact hYL; exact hYL.trans (cut_order N Q hα)
  have hSide := hYL.trans (cut_order N Q hα)
  have hLs : Real.log ((3*n : ℕ) : ℝ) ≤ L := by cases right; exact (logs hN).1; exact le_rfl
  have hs₀ : 0 ≤ modelScalar (3*n) Q η τ :=
    (mul_nonneg (mul_nonneg hc₀ (sq_nonneg _)) (Real.log_natCast_nonneg _)).trans hBlock.positive_model
  have hErr (v : ℕ) (hv : v∈U) : |canonicalU n Q b η τ (a v)| ≤ E*divisorMoment 4 (a v) := by
    have h := QuantRowsToJoint39RawBound.block_error_divisor_bound rfl hNS (hY.trans hY') hC hδ hs₀
      hBlock.core (endpoint_in_block hSub hv right)
    apply h.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by positivity)) (by unfold divisorMoment; positivity)
  have hPoint (v : ℕ) (hv : v∈U) : divisorMoment 4 (a v)*
      ((Chen39PeriodicBrunMask.argument (predicates right) Y (a v)).divisors.card : ℝ)^2 ≤ moment S 6 v := by
    have hA' := argument_moment (Y := Y) hSub hv right
    have hPow := (pow_le_pow_left₀ (Nat.cast_nonneg _) hA' 2).trans_eq
      (show moment S 1 v^2=moment S 2 v by rw [pow_two,moment_mul])
    have hMom₄ : 0 ≤ moment S 4 v :=
      Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg (forms S i v).divisors.card) _
    exact (mul_le_mul (adjacent_le_moment hSub hv right 4) hPow (by positivity) hMom₄).trans_eq
      (moment_mul S 4 2 v)
  have hSlice (i : Index Y) : (∑ v ∈ U.filter (fun v => Clean (bottom i)
      (Chen39PeriodicBrunMask.argument (predicates right) Y (a v))), moment S 6 v) ≤ V*logRatio B (bottom i)^D := by
    have hi := bottom_le hY i
    apply hMom' S _ (bottom i) w hs (hi.trans hSide) hR.small.cutoffB
    intro v hv
    obtain ⟨hvU,hcv⟩ := mem_filter.mp hv
    obtain ⟨hV,hU,hW⟩ := hSub v hvU
    obtain ⟨_,hOpp⟩ := mem_filter.mp hvU
    obtain ⟨hv₀,hvS⟩ := coordinate_pos hSub hvU
    exact ⟨hV,hU,hW,roots_of_both hv₀ hvS ((clean_iff right (endpoint_pos hSub hvU right) hi).mp hcv)
      (Chen39FiveDilatedMasks.clean_mono hi hOpp)⟩
  have h := Chen39BrunChargeTransfer.auxiliary_gap_charge (H := H) hY hD hV hG hζ hζ₁ hLog hPoint hSlice
  rw [gap_sum_eq hA]
  change (∑ v ∈ U, _ ) ≤ _
  calc
    _ ≤ ∑ v ∈ U, (M*E)*(divisorMoment 4 (a v)*(upperMask right Y H j (a v)-exactMask right Y (a v))) := by
      apply sum_le_sum
      intro v hv
      let G := upperMask right Y H j (a v)-exactMask right Y (a v)
      have hG' : 0 ≤ G := sub_nonneg.mpr (exact_le_upper hY right H j (a v))
      change (|canonicalU n Q b η τ (a v)| * G)*g (endpoint S (!right) v) ≤ (M*E)*(divisorMoment 4 (a v)*G)
      calc
        _ ≤ (|canonicalU n Q b η τ (a v)| * G)*M := mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (abs_nonneg _) hG')
        _ ≤ ((E*divisorMoment 4 (a v))*G)*M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hErr v hv) hG') hM
        _ = _ := by ring
    _ = (M*E)*∑ v ∈ U, divisorMoment 4 (a v)*(upperMask right Y H j (a v)-exactMask right Y (a v)) := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg hM (by dsimp only [E,L]; positivity))).trans_eq (by ring)

#print axioms old_cost
#print axioms gap_cost

end Chen39FiveDilatedBudgets
