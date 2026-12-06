import QuantRowsToJoint39Final
import Chen39RightProjectionUpper
import Chen39SignedFourier

/-! A one-dimensional transfer from the unconditional lower count.
The reference counts both genuine Chen anchors. A Fourier error is
bounded from below only off the true right endpoints; its values on
the true endpoints may have either sign. -/

namespace Chen39OneDimensionalTransfer

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.WindowModel ChenAllResidueRows
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open scoped Classical Topology
noncomputable section

open private ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.log_power_le
  from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

abbrev scale (X : ℕ) := 3*X/5

def leftSet (X : ℕ) (γ : ℝ) : Finset ℕ :=
  let w := powerFloor X γ
  (Ioc (scale X) (2*scale X)).filter fun p => IsChen p ∧ Clean w p ∧ Clean w (p+2)

def rightSet (X : ℕ) (γ : ℝ) : Finset ℕ :=
  let w := powerFloor X γ
  (leftSet X γ).filter fun q => q%6 = 5 ∧ (q+8)%25 ≠ 0 ∧
    Clean w (q+6) ∧ Clean w (stripFive (q+8)) ∧ rightWheel q

def indicator (A : Finset ℕ) (t : ℕ) : ℝ := if t ∈ A then 1 else 0

theorem mem_fixed_iff {X n q : ℕ} {γ : ℝ} :
    q ∈ fixedPowerRight X n γ ↔ q ∈ rightSet X γ ∧ n-q ∈ leftSet X γ := by
  simp only [fixedPowerRight, jointRight, rightSet,leftSet,mem_filter]
  tauto

/-- No reflected or target-dependent condition is hidden in either factor. -/
theorem exact_reference (X n : ℕ) (γ : ℝ) :
    pairValue n (indicator (rightSet X γ)) (indicator (leftSet X γ)) =
      ((fixedPowerRight X n γ).card : ℝ) := by
  have heq : fixedPowerRight X n γ =
      (range (n+1)).filter (fun q => q ∈ rightSet X γ ∧ n-q ∈ leftSet X γ) := by
    ext q
    rw [mem_fixed_iff,mem_filter]
    refine ⟨fun h => ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ?_),h⟩,fun h => h.2⟩
    have hh := (mem_Ioc.mp (mem_filter.mp h.2).1).1
    omega
  rw [heq, pairValue]
  classical
  rw [show (((range (n+1)).filter (fun q => q ∈ rightSet X γ ∧ n-q ∈ leftSet X γ)).card : ℝ) =
      ∑ _q ∈ (range (n+1)).filter (fun q => q ∈ rightSet X γ ∧ n-q ∈ leftSet X γ), (1:ℝ) by simp,
    sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hq : q ∈ rightSet X γ <;> by_cases hp : n-q ∈ leftSet X γ <;>
    simp [indicator,hq,hp]

def IsTrueRight (q : ℕ) : Prop := ChenPrime q ∧ ChenPrime (q+6)

def MajorizesOffTrue (X : ℕ) (γ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ q ∈ Ioc (scale X) (2*scale X), ¬ IsTrueRight q →
    indicator (rightSet X γ) q ≤ u q

theorem error_on_failure {X n : ℕ} {γ : ℝ} {u : ℕ → ℝ}
    (hu : ∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0)
    (hmajor : MajorizesOffTrue X γ u) (hf : ¬HasRepresentation n) :
    ((fixedPowerRight X n γ).card : ℝ) ≤ pairValue n u (indicator (leftSet X γ)) := by
  rw [← exact_reference, pairValue,pairValue]
  apply sum_le_sum
  intro q hq
  have hn := Nat.lt_succ_iff.mp (mem_range.mp hq)
  by_cases hp : n-q ∈ leftSet X γ
  · have hnp := (mem_filter.mp hp).2.1
    have ht : ¬ IsTrueRight q := by
      intro h
      apply hf
      refine ⟨n-q,mem_range.mpr (by omega),hnp,?_⟩
      rwa [show n-(n-q)=q by omega]
    by_cases hi : q ∈ Ioc (scale X) (2*scale X)
    · simpa only [indicator,ite_eq_left hp,mul_one] using hmajor q hi ht
    · have hr : q ∉ rightSet X γ := fun h => hi (mem_filter.mp (mem_filter.mp h).1).1
      simp [indicator,hr,hp,hu q hi]
  · simp [indicator,hp]

theorem error_energy {X : ℕ} {γ M : ℝ} {u : ℕ → ℝ} (hM : 0 ≤ M)
    (hs : ∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0)
    (hFourier : FourierBound (Ioc (scale X) (2*scale X)) u M) :
    (∑ n ∈ range (4*scale X+1),(pairValue n u (indicator (leftSet X γ)))^2) ≤
      M^2 * ((leftSet X γ).card:ℝ) := by
  let I := Ioc (scale X) (2*scale X)
  let L := leftSet X γ
  have hl : L ⊆ I := filter_subset _ _
  have hlout : ∀ p, p ∉ I → indicator L p = 0 := fun p hp =>
    ite_eq_right (fun hn => hp (hl hn))
  have hEq : (∑ p ∈ I, (indicator L p)^2) = (L.card:ℝ) := by
    rw [← sum_subset hl (fun p _ hp => by simp [indicator,hp])]
    simp [indicator]
  change (∑ n ∈ range (4*scale X+1), (pairValue n u (indicator L))^2) ≤ M^2 * (L.card:ℝ)
  rw [← hEq]
  exact ChenPrescribedProgressions.l2_conv_bound (scale X) u (indicator L) hM hs hlout hFourier

def largeError (X : ℕ) (γ th : ℝ) (u : ℕ → ℝ) : Finset ℕ :=
  (range (4*scale X+1)).filter fun n => th ≤ |pairValue n u (indicator (leftSet X γ))|

theorem finite_error_count {X : ℕ} {γ th M : ℝ} {u : ℕ → ℝ} (ht : 0 < th) (hM : 0 ≤ M)
    (hs : ∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0)
    (hFourier : FourierBound (Ioc (scale X) (2*scale X)) u M) :
    ((largeError X γ th u).card:ℝ) ≤ M^2 * ((leftSet X γ).card:ℝ) / th^2 :=
  Chen39SignedFourier.card_abs_le_of_l2 ht (error_energy hM hs hFourier)

def referenceGood (X n : ℕ) (γ c : ℝ) : Prop :=
  c*(X:ℝ)/(1+Real.log X)^6 ≤ ((fixedPowerRight X n γ).card:ℝ)

theorem cover_failed {X : ℕ} (hX : 120 ≤ X) {γ c : ℝ} {u : ℕ → ℝ} {E : Finset ℕ}
    (hs : ∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0)
    (hmajor : MajorizesOffTrue X γ u)
    (hG : ∀ n, X+X/2<n → n≤2*X → n%6=4 → n∉E → referenceGood X n γ c) :
    ((Icc (X+X/2+1) (2*X)).filter (fun n => n%6=4 ∧ ¬ HasRepresentation n)) ⊆
      E ∪ largeError X γ (c*(X:ℝ)/(1+Real.log X)^6) u := by
  intro n hn
  obtain ⟨hi,hm,hf⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  by_cases he : n ∈ E
  · exact mem_union_left _ he
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by unfold scale; omega),?_⟩)
    exact ((hG n (by omega) hhi hm he).trans (error_on_failure hs hmajor hf)).trans (le_abs_self _)

def OneDimensionalSaving (γ : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop, ∃ u : ℕ → ℝ,
    (∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0) ∧ MajorizesOffTrue X γ u ∧
    FourierBound (Ioc (scale X) (2*scale X)) u ((X:ℝ)^(1-σ))

theorem reference_mono {X n : ℕ} {γ γ₀ : ℝ} (hX : 1 ≤ X) (hγ : γ ≤ γ₀) :
    fixedPowerRight X n γ₀ ⊆ fixedPowerRight X n γ := by
  have hw : powerFloor X γ ≤ powerFloor X γ₀ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hγ)
  have hc {t : ℕ} (h : Clean (powerFloor X γ₀) t) : Clean (powerFloor X γ) t := by
    intro r hr
    exact h r (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans hw,Nat.prime_of_mem_primesLE hr⟩)
  intro q hq
  obtain ⟨hi,hj,hc₁,hc₂,h₀,h₂,hp,hp₂,h6,h25,hsc,hsg,hWheel⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hi,hj,hc₁,hc₂,hc h₀,hc h₂,hc hp,hc hp₂,h6,h25,hc hsc,hc hsg,hWheel⟩

theorem eventually_error_power {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∀ᶠ X : ℕ in atTop, ∀ {u : ℕ → ℝ} {γ : ℝ},
      (∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0) →
      FourierBound (Ioc (scale X) (2*scale X)) u ((X:ℝ)^(1-σ)) →
      ((largeError X γ (c*(X:ℝ)/(1+Real.log X)^6) u).card:ℝ) ≤ (X:ℝ)^(1-σ) := by
  have hR := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ChenPrescribedProgressions.log_power_le 6 (half_pos hσ)
    (show 0 < c/64 by positivity), (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with X hLog hL hX
  intro u γ hs hF
  let L := Real.log (X:ℝ)
  have hL' : 1 ≤ L := hL
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hDen : (1+L)^6 ≤ c*(X:ℝ)^(σ/2) := calc
    _ ≤ (2*L)^6 := pow_le_pow_left₀ (by linarith only [hL']) (by linarith only [hL']) 6
    _ ≤ 2^6*(c/64*(X:ℝ)^(σ/2)) := by rw [mul_pow]; gcongr
    _ = _ := by ring
  let H := c*(X:ℝ)/(1+L)^6
  have hLpos : 0 < 1+L := by linarith only [hL']
  have hH : (X:ℝ)^(1-σ/2) ≤ H := by
    apply (le_div_iff₀ (pow_pos hLpos 6)).mpr
    calc
      _ ≤ (X:ℝ)^(1-σ/2)*(c*(X:ℝ)^(σ/2)) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = c*((X:ℝ)^(1-σ/2)*(X:ℝ)^(σ/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hHp : 0 < H := (Real.rpow_pos_of_pos hx _).trans_le hH
  have hCard : ((leftSet X γ).card:ℝ) ≤ X := by
    have hi := card_le_card (filter_subset
      (fun p => IsChen p ∧ Clean (powerFloor X γ) p ∧ Clean (powerFloor X γ) (p+2))
      (Ioc (scale X) (2*scale X)))
    rw [Nat.card_Ioc] at hi
    change (leftSet X γ).card ≤ _ at hi
    exact Nat.cast_le.mpr (by unfold scale at hi; omega)
  apply (finite_error_count (γ := γ) hHp (Real.rpow_nonneg hx.le _) hs hF).trans
  apply (div_le_iff₀ (sq_pos_of_pos hHp)).mpr
  calc
    _ ≤ ((X:ℝ)^(1-σ))^2*X := mul_le_mul_of_nonneg_left hCard (sq_nonneg _)
    _ = (X:ℝ)^(1-σ)*((X:ℝ)^(1-σ/2))^2 := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
        ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']
      congr 1
      push_cast
      ring
    _ ≤ (X:ℝ)^(1-σ)*H^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) hH 2) (Real.rpow_nonneg hx.le _)

/-- The remaining input concerns only the right endpoint, and may use any
sufficiently small fixed power. The reference lower count is unconditional. -/
theorem frozen_of_one_dimensional :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → OneDimensionalSaving γ → FrozenRightBound := by
  obtain ⟨c,γ₀,ρ,hc,hγ₀,hρ,hCount⟩ := QuantRowsToJoint39Final.fixed_power_joint_count
  refine ⟨γ₀,hγ₀,?_⟩
  rintro γ _ hγ ⟨σ,hσ,hOne⟩
  let δ := min (min ρ σ) (1/2)
  have hd : 0 < δ := lt_min (lt_min hρ hσ) (by norm_num)
  have hd' : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hdρ : δ ≤ ρ := (min_le_left ..).trans (min_le_left ..)
  have hdσ : δ ≤ σ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨δ,1050^2+1,hd,hd',by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hCount,hOne,eventually_error_power hc hσ,eventually_ge_atTop (120:ℕ)]
    with X hG hOne hErr hX
  obtain ⟨E,hE,hCount⟩ := hG
  obtain ⟨u,hs,hm,hF⟩ := hOne
  have hcover := cover_failed (E := E) (c := c) hX hs hm (fun n hlo hhi hmod hNE =>
    (hCount n hlo hhi hmod hNE).trans (Nat.cast_le.mpr (card_le_card (reference_mono (by omega) hγ))))
  have hCard := (card_le_card hcover).trans (card_union_le _ _)
  have hR : (((Icc (X+X/2+1) (2*X)).filter (fun n => n%6=4 ∧ ¬HasRepresentation n)).card:ℝ) ≤
      (E.card:ℝ) + ((largeError X γ (c*(X:ℝ)/(1+Real.log X)^6) u).card:ℝ) := by exact_mod_cast hCard
  have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hρ' := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hdρ 1)
  have hσ' := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hdσ 1)
  exact hR.trans ((add_le_add (hE.trans (mul_le_mul_of_nonneg_left hρ' (by positivity)))
    ((hErr hs hF).trans hσ')).trans_eq (by ring))

#print axioms exact_reference
#print axioms error_on_failure
#print axioms finite_error_count
#print axioms cover_failed
#print axioms frozen_of_one_dimensional

end
end Chen39OneDimensionalTransfer
