import Chen39FiveDilatedMasks
import Chen39FiveDilatedScale
import Chen39FiveNormalizedBox

/-! The seven-root model term and the genuine same-pair count. -/
namespace Chen39FiveDilatedBox

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment Chen39FiveDilatedMasks Chen39FiveDilatedScale
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier
open Chen39FiveNormalizedBox (pair_left_index opposite_slot)
open Chen39FiveNormalizedMain (roughRowFor eventual_rough_row_for)
open scoped Classical BigOperators Topology

open private QuantRowsToJoint39Assembly.model_clean from QuantRowsToJoint39Assembly
open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

theorem right_block_iff {N u : ℕ} : rightValue u ∈ Ioc (long N) (2*long N) ↔ u ∈ Ioc N (2*N) :=
  Chen39FiveDilatedFourier.affine_block_iff (d := 5) (c := 1) (by decide)

theorem certified_row {N S a b v : ℕ} (ha : wheelOk (5*S+1) a)
    (hv : v ∈ rowLine N S 210 b a) :
    v ≤ S ∧ v ∈ Ioc N (2*N) ∧ S-v ∈ Ioc N (2*N) ∧ wheelOk (5*S+1) v := by
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := mem_rowLine.mp hv
  refine ⟨h₀,h₁,h₂,wheel_periodic ha ?_⟩
  simpa only [Nat.ModEq,Nat.mod_mod] using congrArg (fun n : ℕ => n%210) h₃

theorem rough_row_count :
    ∀ᶠ N : ℕ in atTop, ∀ (S w b : ℕ), 2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 → b<210 →
      5*N ≤ 2*S → 2*S ≤ 7*N → (N : ℝ)/3360*density (roots S) w ≤ 
        ((roughRowFor (roots S) N S w b).card : ℝ) := by
  filter_upwards [eventual_rough_row_for] with N hRow S w b hW hCut hb hLo hHi
  exact hRow (roots S) S w b hW hCut hb hLo hHi (roots_local_eight S)
    (fun p _ hp => by simp only [roots,ite_eq_right (not_lt_of_ge hp)])

theorem model_mass {N S a wL wR Y : ℕ} {sL sR : ℝ} (ha : a < 210) (hWheel : wheelOk (5*S+1) a)
    (hs : S%6=1) (hY : Y ≤ wL) (hW : wL ≤ wR) (hsL : 0 ≤ sL) (hsR : 0 ≤ sR) :
    let b := (S+210-a)%210
    let mL := fun v => sL*roughWeight (2*N) wL v
    let mR := fun u => sR*roughWeight (2*long N) wR (rightValue u)
    ((roughRowFor (roots S) N S wR a).card : ℝ)*(sL*sR) ≤ 
      rowPair S 210 a b (fun v => mL v*exactMask false Y v)
        (fun u => mR u*exactMask true Y (rightValue u)) := by
  intro b mL mR
  have hOutL (v : ℕ) (hv : v ∉ Ioc N (2*N)) : mL v=0 := by
    simp only [mL,rough_on_block,onBlock,ite_eq_right hv,mul_zero]
  have hOutR (u : ℕ) (hu : u ∉ Ioc N (2*N)) : mR u=0 := by
    have h' : rightValue u ∉ Ioc (long N) (2*long N) := mt right_block_iff.mp hu
    simp only [mR,rough_on_block,onBlock,ite_eq_right h',mul_zero]
  rw [pair_left_index (N := N) (fun v hv => by rw [hOutL v hv,zero_mul])
    (fun u hu => by rw [hOutR u hu,zero_mul])]
  let g (v : ℕ) := (mL v*exactMask false Y v)*(mR (S-v)*exactMask true Y (rightValue (S-v)))
  have hSub : roughRowFor (roots S) N S wR a ⊆ rowLine N S 210 b a := by
    intro v hv
    obtain ⟨hvS,hu,hMod⟩ := mem_filter.mp hv
    obtain ⟨hvI,_⟩ := mem_filter.mp hvS
    have hV : v ∈ Ioc N (2*N) := mem_Ioc.mpr ⟨by have := (mem_Icc.mp hvI).1; omega,(mem_Icc.mp hvI).2⟩
    have hvs : v ≤ S := by have := (mem_Ioc.mp hu).1; omega
    have hMod' : v%210=a%210 := hMod
    have hSlot : v%210=a := hMod'.trans (Nat.mod_eq_of_lt ha)
    exact mem_rowLine.mpr ⟨hvs,hV,hu,hSlot,opposite_slot ha hvs hSlot⟩
  have hg (v : ℕ) (hv : v ∈ roughRowFor (roots S) N S wR a) : g v = sL*sR := by
    obtain ⟨vS,_,_⟩ := mem_filter.mp hv
    obtain ⟨_,hvS⟩ := mem_filter.mp vS
    obtain ⟨hVS,hL,hR,hw⟩ := certified_row hWheel (hSub hv)
    have hv₀ : 0<v := (Nat.zero_le N).trans_lt (mem_Ioc.mp hL).1
    have hq₀ : 0<rightValue (S-v) := by unfold rightValue; omega
    have hF (p : ℕ) (hp : p ∈ wR.primesLE) (i : Fin 8) : ¬p ∣ forms S i v :=
      clean_at_all_primes hs hv₀ hVS hw (fun p hp => hvS p (by rwa [ChenSquareSample.RoughModel.primes_eq])) p
        (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (le_max_left ..),Nat.prime_of_mem_primesLE hp⟩) i
    obtain ⟨hCL,hCR⟩ := clean_of_forms hF
    have hCL' := Chen39FiveDilatedMasks.clean_mono hW hCL
    have hML := QuantRowsToJoint39Assembly.model_clean (m₀ := sL) hL
      (show Clean wL v ∧ Clean wL (v+2) from ⟨fun p hp => (hCL' p hp).1,fun p hp => (hCL' p hp).2.1⟩)
    have hMR := QuantRowsToJoint39Assembly.model_clean (m₀ := sR) (right_block_iff.mpr hR)
      (show Clean wR (rightValue (S-v)) ∧ Clean wR (rightValue (S-v)+2) from
        ⟨fun p hp => (hCR p hp).1,fun p hp => (hCR p hp).2.1⟩)
    dsimp only [g,mL,mR]
    rw [hML,hMR,exactMask_eq false hv₀,exactMask_eq true hq₀,
      ite_eq_left (Chen39FiveDilatedMasks.clean_mono hY hCL'),
      ite_eq_left (Chen39FiveDilatedMasks.clean_mono (hY.trans hW) hCR)]
    simp only [mul_one]
  have hML (v : ℕ) : 0 ≤ mL v := mul_nonneg hsL (rough_weight_bounds (2*N) wL v).1
  have hMR (v : ℕ) : 0 ≤ mR v := mul_nonneg hsR (rough_weight_bounds (2*long N) wR (rightValue v)).1
  change _ ≤ ∑ v ∈ rowLine N S 210 b a,g v
  calc
    _ = ∑ v ∈ roughRowFor (roots S) N S wR a,g v := by rw [sum_congr rfl (fun v hv => hg v hv),sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun v _ _ =>
      mul_nonneg (mul_nonneg (hML v) (bounds false Y v).1)
        (mul_nonneg (hMR (S-v)) (bounds true Y (rightValue (S-v))).1))

noncomputable def witnesses (N S Y : ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter fun v =>
    S-v ∈ Ioc N (2*N) ∧ IsChen v ∧ IsChen (rightValue (S-v)) ∧
      clean false Y v ∧ clean true Y (rightValue (S-v))

theorem genuine_mass_le_card (N Q S a b Y : ℕ) (hN : 2 ≤ N) :
    let νL := canonicalGenuine N Q
    let νR := fun u => canonicalGenuine (long N) Q (rightValue u)
    let L := Real.log ((3*long N : ℕ) : ℝ)
    rowPair S 210 a b (fun v => νL v*exactMask false Y v) (fun u => νR u*exactMask true Y (rightValue u)) ≤ 
      ((witnesses N S Y).card : ℝ)*L^2 := by
  intro νL νR L
  have hOutL (v : ℕ) (hv : v ∉ Ioc N (2*N)) : νL v=0 := by
    by_contra h
    exact hv (canonical_genuine_support h).1
  have hOutR (u : ℕ) (hu : u ∉ Ioc N (2*N)) : νR u=0 := by
    by_contra h
    exact hu (right_block_iff.mp (canonical_genuine_support h).1)
  rw [pair_left_index (N := N) (fun v hv => by rw [hOutL v hv,zero_mul])
    (fun u hu => by rw [hOutR u hu,zero_mul])]
  let g (v : ℕ) := (νL v*exactMask false Y v)*(νR (S-v)*exactMask true Y (rightValue (S-v)))
  let I := rowLine N S 210 b a
  let P := I.filter (fun v => g v ≠ 0)
  have hSum : (∑ v ∈ P,g v) = ∑ v ∈ I,g v := by
    apply sum_subset (filter_subset ..)
    intro v hv hP
    by_contra he
    exact hP (mem_filter.mpr ⟨hv,he⟩)
  have hSub : P ⊆ witnesses N S Y := by
    intro v hv
    obtain ⟨_,hg⟩ := mem_filter.mp hv
    obtain ⟨hL,hR⟩ := mul_ne_zero_iff.mp hg
    obtain ⟨hνL,hfL⟩ := mul_ne_zero_iff.mp hL
    obtain ⟨hνR,hfR⟩ := mul_ne_zero_iff.mp hR
    obtain ⟨hvL,hv₀,hvC,_,_⟩ := canonical_genuine_support hνL
    obtain ⟨hvR,hu₀,huC,_,_⟩ := canonical_genuine_support hνR
    rw [exactMask_eq false (by omega)] at hfL
    rw [exactMask_eq true (by omega)] at hfR
    refine mem_filter.mpr ⟨hvL,right_block_iff.mp hvR,hvC,huC,?_,?_⟩
    · by_contra h
      exact hfL (ite_eq_right h)
    · by_contra h
      exact hfR (ite_eq_right h)
  have hV (v : ℕ) := canonical_genuine_bounds N Q v
  have hU (v : ℕ) := canonical_genuine_bounds (long N) Q (rightValue v)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hVtrue (v : ℕ) : νL v*exactMask false Y v ≤ L := by
    have hv := (hV v).2.trans (logs hN).1
    simpa only [mul_one] using mul_le_mul hv (bounds false Y v).2 (bounds false Y v).1 hL
  have hUtrue (v : ℕ) : νR v*exactMask true Y (rightValue v) ≤ L := by
    simpa only [mul_one] using mul_le_mul (hU v).2 (bounds true Y (rightValue v)).2
      (bounds true Y (rightValue v)).1 hL
  change (∑ v∈I,g v) ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ _v ∈ P,L^2 := sum_le_sum fun v _ => by
      rw [pow_two]
      exact mul_le_mul (hVtrue v) (hUtrue (S-v))
        (mul_nonneg (hU (S-v)).1 (bounds true Y (rightValue (S-v))).1) hL
    _ = (P.card : ℝ)*L^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (sq_nonneg _)

#print axioms model_mass
#print axioms genuine_mass_le_card

end Chen39FiveDilatedBox
