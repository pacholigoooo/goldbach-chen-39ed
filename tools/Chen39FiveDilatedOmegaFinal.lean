import Chen39FiveDilatedOmegaRelative
import Chen39FiveDilatedSquarefree

/-! A logarithmic factor cap in the same original physical window. -/
namespace Chen39FiveDilatedOmegaFinal

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open Chen39FiveDilatedGeometry Chen39FiveDilatedOriginal Chen39FiveDilatedSquarefree Chen39FiveDilatedOmega
open Chen39FiveDilatedOmegaRelative (physical_rank_counts)
open Chen39FiveDilatedSquareTails (sevenProduct)
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedScale (long)
open Chen39FiveNormalized (restored)
open QuantRowsToJoint39Auxiliary (maskExponent savingExponent)
open QuantRowsToJoint39Omega (logFactorCap)
open scoped Classical Topology

noncomputable def originalBounded (X T : ℕ) (γ : ℝ) (K : ℕ) : Finset ℕ :=
  (squarefreeRight X T γ).filter (fun q => markedFactors (T-q) q < K)

private def allowed (K s v q : ℕ) : Prop :=
  Squarefree (sevenProduct s v) ∧ markedFactors (restored v) q < K

theorem original_member {X T q K : ℕ} {γ : ℝ} (hq : q ∈ originalBounded X T γ K) :
    q ∈ originalRight X T γ ∧ markedFactors (T-q) q < K :=
  ⟨(mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩

private theorem allowed_subset {X T K : ℕ} {γ : ℝ} :
    (originalRight X T γ).filter (fun q => allowed K (targetIndex T) ((T-q+2)/5) q) ⊆
      originalBounded X T γ K := by
  intro q hq
  obtain ⟨hq,hSq,hK⟩ := mem_filter.mp hq
  have hp := (member_coordinates hq).2.2.2.1
  change restored ((T-q+2)/5)=T-q at hp
  change markedFactors (restored ((T-q+2)/5)) q < K at hK
  rw [hp] at hK
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hSq⟩,hK⟩

set_option maxHeartbeats 800000 in
private theorem original_bridge {c γ ρ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hρ₁ : ρ ≤ 1) (K : ℕ)
    (hCount : ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
      ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
        let Y := powerFloor (3*N) γ
        c*(N : ℝ)/Real.log ((3*long N : ℕ) : ℝ)^7 ≤
          (((witnesses N S Y).filter (fun v => allowed K S v (rightValue (S-v)))).card : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
      ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
        (c/2560)*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ ((originalBounded X T (γ/2) K).card : ℝ) ∧
        ∀ q ∈ originalBounded X T (γ/2) K, Squarefree (rawProduct T q) := by
  have hOrig := original_count_of_normalized hc hγ hρ₁ (allowed K) hCount
  have hCut := ((tendsto_rpow_atTop (half_pos hγ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 5
  filter_upwards [hOrig,hCut] with X hOrig hCut
  obtain ⟨E,hE,hX⟩ := hOrig
  refine ⟨E,hE,?_⟩
  intro T hL hU hT hG
  have hLower := hX T hL hU hT hG
  have hSub := allowed_subset (X := X) (T := T) (γ := γ/2) (K := K)
  have hY : 5 ≤ powerFloor X (γ/2) := Nat.le_floor hCut
  refine ⟨hLower.trans (Nat.cast_le.mpr (card_le_card hSub)),?_⟩
  intro q hq
  exact member_squarefree hY (mem_filter.mp hq).1

/-- In the same actual representations, `p`, `q+6` and `q+8` together
have fewer than `K₀+(4D+12)(log₂ Q+1)` prime factors. The count and
exceptional-set estimates hold for every sufficiently large fixed rank. -/
theorem original_rank_log_count :
    ∃ (c₀ A : ℝ) (j D K₀ : ℕ), 0 < c₀ ∧ 0 < A ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q j/2
        let ρ := savingExponent (rankAlpha Q)/4
        let K := logFactorCap K₀ D Q
        let c := (c₀*rankAlpha Q^2)^2*A/53760/2560
        0 < γ ∧ 0 < ρ ∧
        ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
          ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
            let U := originalBounded X T γ K
            c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ (U.card : ℝ) ∧
            ∀ q ∈ U, Squarefree (rawProduct T q) := by
  obtain ⟨c₀,A,j,D,K₀,hc₀,hA,hQ⟩ := physical_rank_counts
  refine ⟨c₀,A,j,D,K₀,hc₀,hA,?_⟩
  filter_upwards [hQ] with Q hQ
  obtain ⟨hQ₁,hγ,hρ,hρ₁,hN⟩ := hQ
  let γ := maskExponent (rankAlpha Q) Q j
  let ρ := savingExponent (rankAlpha Q)/4
  let K := logFactorCap K₀ D Q
  let c := (c₀*rankAlpha Q^2)^2*A/53760
  have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨half_pos hγ,hρ,original_bridge hc hγ hρ₁ K ?_⟩
  filter_upwards [hN] with N hN
  obtain ⟨E,hE,hN⟩ := hN
  refine ⟨E,hE,?_⟩
  intro S hL hU hS hG Y
  apply (hN S hL hU hS hG).2.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨hv,hP⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,hP⟩

#print axioms original_member
#print axioms original_rank_log_count

end Chen39FiveDilatedOmegaFinal
