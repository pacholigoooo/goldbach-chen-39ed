import Chen39FiveNormalizedBox

/-! From the directional moments to the weighted costs in the positive Chen decomposition. -/
namespace Chen39FiveNormalizedCosts

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open Chen39FiveNormalized Chen39FiveNormalizedRoots Chen39FiveNormalizedMask Chen39FiveNormalizedBox
open Chen39FiveNormalizedDebit Chen39FiveNormalizedGap
open scoped Classical BigOperators Topology

open private Chen39FiveNormalizedGap.both_branches_roots from Chen39FiveNormalizedGap

def physicalWheel (N s : ℕ) (A : Finset ℕ) : Prop :=
  ∀ v ∈ A, v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v

noncomputable def oldTerm (s Y : ℕ) (A : Finset ℕ) (right : Bool) (d g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ A, (d (endpoint s right v)*exactMask right Y (endpoint s right v))*
    (g (endpoint s (!right) v)*exactMask (!right) Y (endpoint s (!right) v))

noncomputable def gapTerm (s Y H b : ℕ) (A : Finset ℕ) (right : Bool) (e g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ A, (|e (endpoint s right v)| * (upperMask right Y H b (endpoint s right v)-exactMask right Y (endpoint s right v)))*
    (g (endpoint s (!right) v)*exactMask (!right) Y (endpoint s (!right) v))

private theorem physical_pos {N s : ℕ} {A : Finset ℕ} (hA : physicalWheel N s A) {v : ℕ} (hv : v ∈ A)
    (right : Bool) : 0 < endpoint s right v := by
  cases right
  · exact (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA v hv).1).1
  · exact (Nat.zero_le N).trans_lt (mem_Ioc.mp (hA v hv).2.1).1

private theorem old_sum_eq {N s Y : ℕ} {A : Finset ℕ} (hA : physicalWheel N s A)
    (right : Bool) (d g : ℕ → ℝ) :
    oldTerm s Y A right d g = ∑ v ∈ A.filter (fun v => branchClean right Y (endpoint s right v) ∧
      branchClean (!right) Y (endpoint s (!right) v)), d (endpoint s right v)*g (endpoint s (!right) v) := by
  rw [oldTerm,sum_filter]
  apply sum_congr rfl
  intro v hv
  rw [exactMask_eq right (physical_pos hA hv right),exactMask_eq (!right) (physical_pos hA hv (!right))]
  by_cases hR : branchClean right Y (endpoint s right v) <;>
    by_cases hL : branchClean (!right) Y (endpoint s (!right) v) <;> simp [*]

private theorem gap_sum_eq {N s Y H b : ℕ} {A : Finset ℕ} (hA : physicalWheel N s A)
    (right : Bool) (e g : ℕ → ℝ) :
    gapTerm s Y H b A right e g = ∑ v ∈ A.filter (fun v => branchClean (!right) Y (endpoint s (!right) v)),
      (|e (endpoint s right v)| * (upperMask right Y H b (endpoint s right v)-exactMask right Y (endpoint s right v)))*
        g (endpoint s (!right) v) := by
  rw [gapTerm,sum_filter]
  apply sum_congr rfl
  intro v hv
  rw [exactMask_eq (!right) (physical_pos hA hv (!right))]
  by_cases h : branchClean (!right) Y (endpoint s (!right) v) <;> simp [h]

theorem old_cost_on_masks :
    ∃ (C₁ : ℝ) (D : ℕ), 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s Q b W K Y : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (right : Bool) (g : ℕ → ℝ),
        let B := 3*N
        let w := smallCut B Q
        let z := roughCut B η
        let L := Real.log (B : ℝ)
        RankedBlock N Q b W K η τ c₀ C δ →
        0 ≤ C → 0 ≤ δ → 2 ≤ Y → Y ≤ w → D+3 ≤ b → s % 6 = 4 → physicalWheel N s A →
        0 < ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) →
        0 ≤ M → (∀ n, g n ≤ M) →
        oldTerm s Y A right (canonicalDebit N Q b η C δ) g ≤
          M*((16*C^3*L)*(C₁*(B : ℝ)*density (roots s) w*((δ+18/(2 : ℝ)^Q)/ζ^D)) +
            L*((B/z : ℕ) : ℝ)) := by
  obtain ⟨C₁,D,hC,hOld⟩ := weighted_canonical_old_debit
  refine ⟨C₁,D,hC,?_⟩
  filter_upwards [hOld] with N hOld'
  intro s Q b W K Y η τ c₀ C δ ζ M A right g B w z L hb hC hδ hY hYw hD hs hA hζ hζ₁ hLog hM hg
  rw [old_sum_eq hA]
  refine hOld' s Q b W K Y η τ c₀ C δ ζ M _ right (fun v => g (endpoint s (!right) v))
    hb hC hδ hY hYw hD hs ?_ hζ hζ₁ hLog hM (fun v _ => hg _)
  intro v hv
  obtain ⟨hvA,hLeft,hRight⟩ := mem_filter.mp hv
  obtain ⟨hV,hU,hW⟩ := hA v hvA
  exact ⟨hV,hU,hW,Chen39FiveNormalizedGap.both_branches_roots
    (physical_pos hA hvA false) (physical_pos hA hvA true) hLeft hRight⟩

theorem gap_cost_on_masks :
    ∃ (C₂ : ℝ) (D : ℕ), 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s Q b W K Y H b' : ℕ) (η τ c₀ C δ ζ M : ℝ) (A : Finset ℕ) (right : Bool) (g : ℕ → ℝ),
        let B := 3*N
        let w := smallCut B Q
        let L := Real.log (B : ℝ)
        RankedBlock N Q b W K η τ c₀ C δ →
        0 ≤ c₀ → 0 ≤ C → δ ≤ 1 → 2 ≤ Y → Y ≤ w → D+1 ≤ 2*b' → s % 6 = 4 → physicalWheel N s A →
        0 < ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) →
        0 ≤ M → (∀ n, g n ≤ M) →
        gapTerm s Y H b' A right (canonicalU N Q b η τ) g ≤
          M*((8+149*C^3)*L)*(C₂*(B : ℝ)*density (roots s) w)*(2*(2/ζ)^D/(2 : ℝ)^(2*H)) := by
  obtain ⟨C₂,D,hC,hGap⟩ := relative_gap_charge 4
  refine ⟨C₂,D,hC,?_⟩
  filter_upwards [hGap] with N hGap'
  intro s Q b W K Y H b' η τ c₀ C δ ζ M A right g B w L hb hc₀ hC hδ hY hYw hD hs hA hζ hζ₁ hLog hM hg
  let a := endpoint s right
  let u := canonicalU N Q b η τ
  let E := (8+149*C^3)*L
  let S := A.filter (fun v => branchClean (!right) Y (endpoint s (!right) v))
  have hScalar : 0 ≤ modelScalar (3*N) Q η τ :=
    (mul_nonneg (mul_nonneg hc₀ (sq_nonneg _)) (Real.log_natCast_nonneg _)).trans hb.positive_model
  have hErr (v : ℕ) (hv : v ∈ S) : |u (a v)| ≤ E*divisorMoment 4 (a v) := by
    have hvA := (mem_filter.mp hv).1
    have hMem : a v ∈ Ioc N (2*N) := by
      cases right
      · exact (hA v hvA).1
      · exact (hA v hvA).2.1
    exact QuantRowsToJoint39RawBound.block_error_divisor_bound rfl (by have := hb.positive_scale; omega)
      (hY.trans hYw) hC hδ hScalar hb.core hMem
  have hE : 0 ≤ E := by dsimp [E,L]; positivity
  have h := hGap' s Y w H b' S right ζ hs hY hYw hb.small.cutoffB hD (by
    intro v hv
    obtain ⟨hvA,hClean⟩ := mem_filter.mp hv
    obtain ⟨hL,hR,hW⟩ := hA v hvA
    exact ⟨hL,hR,hW,hClean⟩) hζ hζ₁ hLog
  rw [gap_sum_eq hA]
  change (∑ v ∈ S, _ ) ≤ _
  calc
    _ ≤ ∑ v ∈ S, (M*E)*(divisorMoment 4 (a v)*
        (upperMask right Y H b' (a v)-exactMask right Y (a v))) := by
      apply sum_le_sum
      intro v hv
      have hU := exact_le_upper hY right H b' (a v)
      let G := upperMask right Y H b' (a v)-exactMask right Y (a v)
      change (|u (a v)| * G)*g (endpoint s (!right) v) ≤ (M*E)*(divisorMoment 4 (a v)*G)
      calc
        _ ≤ (|u (a v)| * G)*M := mul_le_mul_of_nonneg_left (hg _) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hU))
        _ ≤ ((E*divisorMoment 4 (a v))*G)*M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hErr v hv) (sub_nonneg.mpr hU)) hM
        _ = _ := by ring
    _ = (M*E)*∑ v ∈ S, divisorMoment 4 (a v)*(upperMask right Y H b' (a v)-exactMask right Y (a v)) := by
      rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg hM hE)).trans_eq (by dsimp only [E]; ring)

#print axioms old_cost_on_masks
#print axioms gap_cost_on_masks

end Chen39FiveNormalizedCosts
