import Chen39FiveNormalizedMain
import Chen39FiveNormalizedGap
import Chen39TwoMaskedAssembly

/-! Common model mass and genuine witness counts for the normalized Chen box. -/
namespace Chen39FiveNormalizedBox

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39FiveNormalized Chen39FiveNormalizedRoots Chen39FiveNormalizedMoment
open Chen39FiveNormalizedMain Chen39FiveNormalizedMask
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Assembly QuantRowsToJoint39DebitBudget
open scoped Classical BigOperators Topology

open private Chen39FiveNormalizedMoment.clean_forms from Chen39FiveNormalizedMoment
open private QuantRowsToJoint39Assembly.model_clean from QuantRowsToJoint39Assembly
open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

theorem exact_bounds (right : Bool) (Y n : ℕ) : 0 ≤ exactMask right Y n ∧ exactMask right Y n ≤ 1 := by
  unfold exactMask Chen39PeriodicBrunMask.selector
  split_ifs <;> norm_num

theorem exact_le_upper {Y : ℕ} (hY : 2 ≤ Y) (right : Bool) (H b n : ℕ) :
    exactMask right Y n ≤ upperMask right Y H b n :=
  (Chen39PeriodicBrunMask.selector_bounds (P := localHit right) hY H b n).2

theorem pair_left_index {N s d a b : ℕ} {l r : ℕ → ℝ}
    (hl : ∀ p, p ∉ Ioc N (2*N) → l p = 0) (hr : ∀ q, q ∉ Ioc N (2*N) → r q = 0) :
    rowPair s d a b l r = ∑ v ∈ rowLine N s d b a, l v*r (s-v) := by
  rw [rowPair_swap, rowPair_eq_sum_line hr hl]
  simp only [mul_comm]

theorem opposite_slot {s a v : ℕ} (ha : a < 210) (hv : v ≤ s) (hva : v % 210 = a) :
    (s-v)%210 = (s+210-a)%210 := by omega

theorem certified_row {N s a b v : ℕ} (ha : wheelOk s a)
    (hv : v ∈ rowLine N s 210 b a) :
    v ≤ s ∧ v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := mem_rowLine.mp hv
  refine ⟨h₀,h₁,h₂,wheel_periodic ha ?_⟩
  simpa only [Nat.ModEq,Nat.mod_mod] using congrArg (fun n : ℕ => n%210) h₃

private theorem branch_of_forms {s v w Y : ℕ} (hYw : Y ≤ w)
    (hForms : ∀ p ∈ w.primesLE, ∀ i, ¬ p ∣ forms s i v) :
    branchClean false Y v ∧ branchClean true Y (s-v) := by
  have hF (p : ℕ) (hp : p ∈ Y.primesLE) := hForms p (Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hYw,Nat.prime_of_mem_primesLE hp⟩)
  constructor
  · intro p hp
    exact ⟨hF p hp 0,hF p hp 1,hF p hp 2,by simp⟩
  · intro p hp
    exact ⟨hF p hp 3,hF p hp 4,hF p hp 5,fun _ => ⟨hF p hp 6,hF p hp 7⟩⟩

/-- The exact lower model on the actual normalized row uses the common
eight-root Euler factor and the original canonical model scalar. -/
theorem model_mass {N s a w Y : ℕ} {m₀ : ℝ} (ha : a < 210) (hWheel : wheelOk s a)
    (hs : s % 6 = 4) (hYw : Y ≤ w) (hm₀ : 0 ≤ m₀) :
    let b := (s+210-a)%210
    let m := fun v => m₀*roughWeight (2*N) w v
    ((roughRow N s w a).card : ℝ)*m₀^2 ≤
      rowPair s 210 a b (fun v => m v*exactMask false Y v) (fun u => m u*exactMask true Y u) := by
  intro b m
  have hOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : m v = 0 := by
    simp only [m,rough_on_block,onBlock,ite_eq_right hv,mul_zero]
  rw [pair_left_index (N := N) (fun v hv => by rw [hOut v hv,zero_mul])
    (fun u hu => by rw [hOut u hu,zero_mul])]
  let g (v : ℕ) := m v*exactMask false Y v*(m (s-v)*exactMask true Y (s-v))
  have hSub : roughRow N s w a ⊆ rowLine N s 210 b a := by
    intro v hv
    obtain ⟨hvS,hu,hMod⟩ := mem_filter.mp hv
    obtain ⟨hvI,_⟩ := mem_filter.mp hvS
    have hV : v ∈ Ioc N (2*N) := mem_Ioc.mpr
      ⟨by have := (mem_Icc.mp hvI).1; omega,(mem_Icc.mp hvI).2⟩
    have hvs : v ≤ s := by have := (mem_Ioc.mp hu).1; omega
    have hmEq : v % 210 = a % 210 := hMod
    have hmod : v % 210 = a := hmEq.trans (Nat.mod_eq_of_lt ha)
    exact mem_rowLine.mpr ⟨hvs,hV,hu,hmod,opposite_slot ha hvs hmod⟩
  have hg (v : ℕ) (hv : v ∈ roughRow N s w a) : g v = m₀^2 := by
    obtain ⟨vS,_,_⟩ := mem_filter.mp hv
    obtain ⟨_,hvS⟩ := mem_filter.mp vS
    obtain ⟨_,hvL,hvR,hvW⟩ := certified_row hWheel (hSub hv)
    have hv₀ : 0 < v := (Nat.zero_le N).trans_lt (mem_Ioc.mp hvL).1
    have hu₀ : 0 < s-v := (Nat.zero_le N).trans_lt (mem_Ioc.mp hvR).1
    have hF (p : ℕ) (hp : p ∈ w.primesLE) (i : Fin 8) : ¬p ∣ forms s i v :=
      Chen39FiveNormalizedMoment.clean_forms hs hv₀ hu₀ hvW
        (fun p hp => hvS p (by rwa [ChenSquareSample.RoughModel.primes_eq])) p
        (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (le_max_left ..),Nat.prime_of_mem_primesLE hp⟩) i
    obtain ⟨hL,hR⟩ := branch_of_forms hYw hF
    obtain ⟨hc₀,hc₁⟩ := branch_of_forms (le_refl w) hF
    have hM₀ := QuantRowsToJoint39Assembly.model_clean (m₀ := m₀) hvL
      (show Clean w v ∧ Clean w (v+2) from ⟨fun p hp => (hc₀ p hp).1,fun p hp => (hc₀ p hp).2.1⟩)
    have hM₁ := QuantRowsToJoint39Assembly.model_clean (m₀ := m₀) hvR
      (show Clean w (s-v) ∧ Clean w (s-v+2) from ⟨fun p hp => (hc₁ p hp).1,fun p hp => (hc₁ p hp).2.1⟩)
    dsimp only [g,m]
    rw [hM₀,hM₁,exactMask_eq false hv₀,exactMask_eq true hu₀,ite_eq_left hL,ite_eq_left hR]
    simp only [mul_one,pow_two]
  have hm (v : ℕ) : 0 ≤ m v := mul_nonneg hm₀ (rough_weight_bounds (2*N) w v).1
  change _ ≤ ∑ v ∈ rowLine N s 210 b a, g v
  calc
    _ = ∑ v ∈ roughRow N s w a, g v := by rw [sum_congr rfl (fun v hv => hg v hv),sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun v _ _ =>
      mul_nonneg (mul_nonneg (hm v) (exact_bounds false Y v).1)
        (mul_nonneg (hm (s-v)) (exact_bounds true Y (s-v)).1))

noncomputable def witnesses (N s Y : ℕ) : Finset ℕ :=
  (Ioc N (2*N)).filter fun v =>
    s-v ∈ Ioc N (2*N) ∧ IsChen v ∧ IsChen (s-v) ∧ branchClean false Y v ∧ branchClean true Y (s-v)

/-- The genuine weighted convolution counts the same normalized pair on
both masks. The count is over distinct physical left endpoints. -/
theorem genuine_mass_le_card (N Q s a b Y : ℕ) :
    let ν := canonicalGenuine N Q
    let L := Real.log ((3*N : ℕ) : ℝ)
    rowPair s 210 a b (fun v => ν v*exactMask false Y v) (fun u => ν u*exactMask true Y u) ≤
      ((witnesses N s Y).card : ℝ)*L^2 := by
  intro ν L
  have hOut (v : ℕ) (hv : v ∉ Ioc N (2*N)) : ν v = 0 := by
    by_contra h
    exact hv (canonical_genuine_support h).1
  rw [pair_left_index (N := N) (fun v hv => by rw [hOut v hv,zero_mul])
    (fun u hu => by rw [hOut u hu,zero_mul])]
  let g (v : ℕ) := ν v*exactMask false Y v*(ν (s-v)*exactMask true Y (s-v))
  let I := rowLine N s 210 b a
  let P := I.filter (fun v => g v ≠ 0)
  have hSum : (∑ v ∈ P,g v) = ∑ v ∈ I,g v := by
    apply sum_subset (filter_subset ..)
    intro v hv hP
    by_contra he
    exact hP (mem_filter.mpr ⟨hv,he⟩)
  have hSub : P ⊆ witnesses N s Y := by
    intro v hv
    obtain ⟨hvI,hg⟩ := mem_filter.mp hv
    obtain ⟨hL,hR⟩ := mul_ne_zero_iff.mp hg
    obtain ⟨hνL,hfL⟩ := mul_ne_zero_iff.mp hL
    obtain ⟨hνR,hfR⟩ := mul_ne_zero_iff.mp hR
    obtain ⟨hvL,hv₀,hvC,_,_⟩ := canonical_genuine_support hνL
    obtain ⟨hvR,hu₀,huC,_,_⟩ := canonical_genuine_support hνR
    rw [exactMask_eq false (by omega)] at hfL
    rw [exactMask_eq true (by omega)] at hfR
    refine mem_filter.mpr ⟨hvL,hvR,hvC,huC,?_,?_⟩
    · by_contra h
      exact hfL (ite_eq_right h)
    · by_contra h
      exact hfR (ite_eq_right h)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have h₀ (v : ℕ) (right : Bool) : 0 ≤ ν v*exactMask right Y v :=
    mul_nonneg (canonical_genuine_bounds N Q v).1 (exact_bounds right Y v).1
  have h₁ (v : ℕ) (right : Bool) : ν v*exactMask right Y v ≤ L := by
    simpa only [mul_one] using mul_le_mul (canonical_genuine_bounds N Q v).2 (exact_bounds right Y v).2
      (exact_bounds right Y v).1 hL
  change (∑ v ∈ I,g v) ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ _v ∈ P,L^2 := sum_le_sum fun v _ => by
      rw [pow_two]
      exact mul_le_mul (h₁ v false) (h₁ (s-v) true) (h₀ (s-v) true) hL
    _ = (P.card : ℝ)*L^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (sq_nonneg _)

#print axioms model_mass
#print axioms genuine_mass_le_card

end Chen39FiveNormalizedBox
