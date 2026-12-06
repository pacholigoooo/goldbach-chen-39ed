import Chen39FiveDilatedBudgets
import Chen39TwoMaskedAssembly

/-! A finite one-sided transfer for a prescribed true left factor constraint. -/
namespace Chen39FiveDilatedLeftSupply

open Finset ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedBox Chen39FiveDilatedMasks
open Chen39FiveDilatedBudgets Chen39FiveDilatedScale
open Chen39FiveNormalizedBox (pair_left_index)
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier
open scoped Classical BigOperators

open private QuantRowsToJoint39Assembly.model_clean from QuantRowsToJoint39Assembly
open private ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def leftWeight (N : ℕ) (P : ℕ → Prop) (v : ℕ) : ℝ :=
  if v ∈ Ioc N (2*N) ∧ IsChen v ∧ P v then 1 else 0

noncomputable def seedRow (N S a b Y w : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (rowLine N S 210 b a).filter fun v => IsChen v ∧ P v ∧ clean false Y v ∧ clean true w (rightValue (S-v))

noncomputable def genuineLeftSelection (N S Y : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (witnesses N S Y).filter P

private theorem left_bounds (N : ℕ) (P : ℕ → Prop) (v : ℕ) : 0 ≤ leftWeight N P v ∧ leftWeight N P v ≤ 1 := by
  unfold leftWeight
  split_ifs <;> norm_num

set_option maxHeartbeats 1200000 in
theorem seed_main {N S a b Y w : ℕ} {s : ℝ} (P : ℕ → Prop) (hY : Y ≤ w) (hs : 0 ≤ s) :
    let g := leftWeight N P
    let m := fun q => s*roughWeight (2*long N) w q
    s*((seedRow N S a b Y w P).card : ℝ) ≤
      rowPair S 210 a b (fun v => g v*exactMask false Y v)
        (fun u => m (rightValue u)*exactMask true Y (rightValue u)) := by
  intro g m
  have hL (v : ℕ) (hv : v ∉ Ioc N (2*N)) : g v*exactMask false Y v=0 := by
    simp only [g,leftWeight,hv,false_and,ite_false,zero_mul]
  have hR (u : ℕ) (hu : u ∉ Ioc N (2*N)) : m (rightValue u)*exactMask true Y (rightValue u)=0 := by
    have hOut := mt right_block_iff.mp hu
    simp only [m,rough_on_block,onBlock,ite_eq_right hOut,mul_zero,zero_mul]
  rw [pair_left_index (N := N) hL hR]
  let A := rowLine N S 210 b a
  let I := seedRow N S a b Y w P
  let W (v : ℕ) := (g v*exactMask false Y v)*(m (rightValue (S-v))*exactMask true Y (rightValue (S-v)))
  have hSub : I ⊆ A := filter_subset ..
  have hPoint (v : ℕ) (hv : v ∈ I) : W v=s := by
    obtain ⟨hv,hC,hP,hF,hQ⟩ := mem_filter.mp hv
    obtain ⟨_,hvI,huI,_,_⟩ := mem_rowLine.mp hv
    have hv₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hvI).1
    have hq₀ : 0 < rightValue (S-v) := by unfold rightValue; omega
    have hM : m (rightValue (S-v))=s := QuantRowsToJoint39Assembly.model_clean (m₀ := s) (right_block_iff.mpr huI)
      (show Clean w (rightValue (S-v)) ∧ Clean w (rightValue (S-v)+2) from
        ⟨fun p hp => (hQ p hp).1,fun p hp => (hQ p hp).2.1⟩)
    have hG : g v=1 := ite_eq_left ⟨hvI,hC,hP⟩
    dsimp only [W]
    rw [hG,hM,exactMask_eq false hv₀,ite_eq_left hF,
      exactMask_eq true hq₀,ite_eq_left (Chen39FiveDilatedMasks.clean_mono hY hQ)]
    ring
  have hPos (v : ℕ) : 0 ≤ W v :=
    mul_nonneg (mul_nonneg (left_bounds N P v).1 (bounds false Y v).1)
      (mul_nonneg (mul_nonneg hs (rough_weight_bounds (2*long N) w _).1) (bounds true Y _).1)
  change _ ≤ ∑ v ∈ A,W v
  calc
    _ = ∑ v ∈ I,W v := by rw [sum_congr rfl hPoint,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub fun v _ _ => hPos v

set_option maxHeartbeats 1400000 in
theorem true_mass {N S a b Y Q : ℕ} (P : ℕ → Prop) :
    let g := leftWeight N P
    let ν := canonicalGenuine (long N) Q
    let L := Real.log ((3*long N : ℕ) : ℝ)
    rowPair S 210 a b (fun v => g v*exactMask false Y v)
      (fun u => ν (rightValue u)*exactMask true Y (rightValue u)) ≤
      ((genuineLeftSelection N S Y P).card : ℝ)*L := by
  intro g ν L
  have hL (v : ℕ) (hv : v ∉ Ioc N (2*N)) : g v*exactMask false Y v=0 := by
    simp only [g,leftWeight,hv,false_and,ite_false,zero_mul]
  have hR (u : ℕ) (hu : u ∉ Ioc N (2*N)) : ν (rightValue u)*exactMask true Y (rightValue u)=0 := by
    have he : ν (rightValue u)=0 := by
      by_contra hh
      exact hu (right_block_iff.mp (canonical_genuine_support hh).1)
    rw [he,zero_mul]
  rw [pair_left_index (N := N) hL hR]
  let A := rowLine N S 210 b a
  let W (v : ℕ) := (g v*exactMask false Y v)*(ν (rightValue (S-v))*exactMask true Y (rightValue (S-v)))
  let C := A.filter (fun v => W v ≠ 0)
  have hSum : (∑ v ∈ C,W v) = ∑ v ∈ A,W v := by
    apply sum_subset (filter_subset ..)
    intro v hv hC
    by_contra hW
    exact hC (mem_filter.mpr ⟨hv,hW⟩)
  have hSub : C ⊆ genuineLeftSelection N S Y P := by
    intro v hv
    obtain ⟨hv,hne⟩ := mem_filter.mp hv
    obtain ⟨hnL,hnR⟩ := mul_ne_zero_iff.mp hne
    obtain ⟨hG,hFL⟩ := mul_ne_zero_iff.mp hnL
    obtain ⟨hν,hFR⟩ := mul_ne_zero_iff.mp hnR
    obtain ⟨_,hvI,huI,_,_⟩ := mem_rowLine.mp hv
    have hv₀ := (Nat.zero_le _).trans_lt (mem_Ioc.mp hvI).1
    have hq₀ : 0 < rightValue (S-v) := by unfold rightValue; omega
    have hg : v ∈ Ioc N (2*N) ∧ IsChen v ∧ P v := by
      by_contra hh
      exact hG (ite_eq_right hh)
    have hV := (canonical_genuine_support hν).2.2.1
    have hfL : clean false Y v := by
      by_contra hh
      exact hFL ((exactMask_eq false hv₀).trans (ite_eq_right hh))
    have hfR : clean true Y (rightValue (S-v)) := by
      by_contra hh
      exact hFR ((exactMask_eq true hq₀).trans (ite_eq_right hh))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hvI,huI,hg.2.1,hV,hfL,hfR⟩,hg.2.2⟩
  have hPos : 0 ≤ L := Real.log_natCast_nonneg _
  have hCap (v : ℕ) : W v ≤ L := by
    have hν := canonical_genuine_bounds (long N) Q (rightValue (S-v))
    have h₁ := mul_le_mul (left_bounds N P v).2 (bounds false Y v).2 (bounds false Y v).1 (by norm_num : (0 : ℝ) ≤ 1)
    have hR := bounds true Y (rightValue (S-v))
    have h₂ := mul_le_mul hν.2 hR.2 hR.1 hPos
    exact (mul_le_mul h₁ h₂ (mul_nonneg hν.1 (bounds true Y _).1) (by norm_num)).trans_eq (by ring)
  change (∑ v ∈ A,W v) ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ _v ∈ C,L := sum_le_sum fun v _ => hCap v
    _ = (C.card : ℝ)*L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) hPos

set_option maxHeartbeats 1500000 in
/-- A true left supply enters unchanged. The only Fourier term and the
two analytic costs are those of the right canonical Chen weight. -/
theorem one_side_row_supply {N S a b Y Q H j r W K : ℕ} {η τ c₀ C δ : ℝ} (P : ℕ → Prop)
    (hY : 2 ≤ Y) (hw : Y ≤ smallCut (3*long N) Q)
    (hBlock : RankedBlock (long N) Q r W K η τ c₀ C δ) (hs : 0 ≤ c₀) :
    let A := rowLine N S 210 b a
    let g := leftWeight N P
    let s := modelScalar (3*long N) Q η τ
    let e := canonicalU (long N) Q r η τ
    let d := canonicalDebit (long N) Q r η C δ
    let w := smallCut (3*long N) Q
    let L := Real.log ((3*long N : ℕ) : ℝ)
    s*((seedRow N S a b Y w P).card : ℝ) ≤
      ((genuineLeftSelection N S Y P).card : ℝ)*L +
        |rowPair S 210 a b (fun v => g v*exactMask false Y v)
          (fun u => e (rightValue u)*upperMask true Y H j (rightValue u))|+
        oldTerm S Y A true d g+gapTerm S Y H j A true e g := by
  intro A g s e d w L
  let ν := canonicalGenuine (long N) Q
  let m := canonicalModel (long N) Q η τ
  let fL := exactMask false Y
  let fR := exactMask true Y
  let UR := upperMask true Y H j
  have hNeg (v : ℕ) (hv : v ∉ Ioc N (2*N)) : g v*fL v=0 := by
    simp only [g,fL,leftWeight,hv,false_and,ite_false,zero_mul]
  have hd (u : ℕ) (hu : u ∉ Ioc N (2*N)) : d (rightValue u)*fR (rightValue u)=0 := by
    have he : d (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
    rw [he,zero_mul]
  have he (u : ℕ) (hu : u ∉ Ioc N (2*N)) : |e (rightValue u)| * (UR (rightValue u)-fR (rightValue u))=0 := by
    have h' : e (rightValue u)=0 := ite_eq_right (mt right_block_iff.mp hu)
    rw [h',abs_zero,zero_mul]
  have hPos : 0 ≤ s := (mul_nonneg (mul_nonneg hs (sq_nonneg _)) (Real.log_natCast_nonneg _)).trans hBlock.positive_model
  have hMain := seed_main (N := N) (S := S) (a := a) (b := b) P hw hPos
  have hTrue := true_mass (N := N) (S := S) (a := a) (b := b) (Y := Y) (Q := Q) P
  have hLower := Chen39TwoMaskedAssembly.row_lower_independent S 210 a b g (fun u => ν (rightValue u))
    g (fun u => m (rightValue u)) (fun _ => 0) (fun u => e (rightValue u)) (fun _ => 0) (fun u => d (rightValue u))
    fL (fun u => fR (rightValue u)) fL (fun u => UR (rightValue u))
    (fun _ => (canonical_genuine_bounds _ _ _).1) (fun v => (left_bounds N P v).1)
    (fun _ => (bounds false Y _).1) (fun _ => (bounds true Y _).1) (fun _ => le_rfl)
    (fun u => exact_le_upper hY true H j (rightValue u)) (fun _ => by simp)
    (fun u => canonical_lower hBlock (rightValue u))
  have hOld : rowPair S 210 a b (fun v => g v*fL v) (fun u => d (rightValue u)*fR (rightValue u)) =
      oldTerm S Y A true d g := by
    rw [pair_left_index (N := N) hNeg hd]
    simp only [oldTerm,A,endpoint,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,fL,fR,mul_comm]
  have hGap : rowPair S 210 a b (fun v => g v*fL v)
      (fun u => |e (rightValue u)| * (UR (rightValue u)-fR (rightValue u))) = gapTerm S Y H j A true e g := by
    rw [pair_left_index (N := N) hNeg he]
    simp only [gapTerm,A,endpoint,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,fL,fR,UR,mul_comm]
  have hZ₁ : rowPair S 210 a b (fun v => (0 : ℝ)*fL v) (fun u => ν (rightValue u)*fR (rightValue u))=0 := by
    simp only [rowPair,pairValue,zero_mul,ChenPrescribedProgressions.mask,ite_self,sum_const,nsmul_zero]
  have hZ₂ : rowPair S 210 a b (fun v => |(0 : ℝ)| * (fL v-fL v)) (fun u => ν (rightValue u)*fR (rightValue u))=0 := by
    simpa only [abs_zero,zero_mul] using hZ₁
  rw [hZ₁,hZ₂,hOld,hGap,add_zero,sub_zero,sub_zero] at hLower
  let E := rowPair S 210 a b (fun v => g v*fL v) (fun u => e (rightValue u)*UR (rightValue u))
  change s*((seedRow N S a b Y w P).card : ℝ) ≤
    rowPair S 210 a b (fun v => g v*fL v) (fun u => m (rightValue u)*fR (rightValue u)) at hMain
  change rowPair S 210 a b (fun v => g v*fL v) (fun u => ν (rightValue u)*fR (rightValue u)) ≤
    ((genuineLeftSelection N S Y P).card : ℝ)*L at hTrue
  change rowPair S 210 a b (fun v => g v*fL v) (fun u => m (rightValue u)*fR (rightValue u))+
    E-oldTerm S Y A true d g-gapTerm S Y H j A true e g ≤
      rowPair S 210 a b (fun v => g v*fL v) (fun u => ν (rightValue u)*fR (rightValue u)) at hLower
  change s*((seedRow N S a b Y w P).card : ℝ) ≤ _ + |E| + _ + _
  linarith only [hMain,hTrue,hLower,neg_abs_le E]

#print axioms seed_main
#print axioms true_mass
#print axioms one_side_row_supply

end Chen39FiveDilatedLeftSupply
