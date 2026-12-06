import Chen39FiveDilatedPrimeGap
import Chen39FiveDilatedOmegaFinal

/-! A left prime-factor interval in the same genuine original pair. -/
namespace Chen39FiveDilatedPrimeGapFinal

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open Chen39FiveDilatedGeometry Chen39FiveDilatedScale Chen39FiveDilatedOriginal
open Chen39FiveDilatedSquarefree Chen39FiveDilatedOmega Chen39FiveDilatedOmegaFinal Chen39FiveDilatedPrimeGap
open Chen39FiveDilatedPrimeBand (hitsLeft)
open Chen39FiveDilatedSquareTails (sevenProduct)
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedMoment (roots)
open Chen39FiveNormalized (restored)
open QuantRowsToJoint39Auxiliary (maskExponent savingExponent)
open QuantRowsToJoint39Omega (logFactorCap)
open scoped Classical Topology

open private Chen39FiveDilatedOmegaRelative.rank_alpha_small from Chen39FiveDilatedOmegaRelative

private def desired (K : ℕ) (δ : ℝ) (S v q : ℕ) : Prop :=
  Squarefree (sevenProduct S v) ∧ markedFactors (restored v) q < K ∧ separated (5*S-1) (restored v) δ

private theorem gamma_small {Q j : ℕ} (hα : rankAlpha Q ≤ 1) :
    maskExponent (rankAlpha Q) Q j ≤ 1/33024 := by
  have hD : 0 < (2 : ℝ)^40*((Q : ℝ)+(j : ℝ)+1) := by positivity
  unfold maskExponent
  apply (div_le_iff₀ hD).mpr
  have hLower : (2 : ℝ)^40 ≤ (2 : ℝ)^40*((Q : ℝ)+(j : ℝ)+1) :=
    le_mul_of_one_le_right (by positivity) (by
      have hN : 0 ≤ (Q : ℝ)+(j : ℝ) := by positivity
      linarith only [hN])
  have hNum : (1 : ℝ) ≤ (1/33024)*2^40 := by norm_num
  linarith only [hα,hNum,mul_le_mul_of_nonneg_left hLower (by norm_num : (0 : ℝ) ≤ 1/33024)]

set_option maxHeartbeats 1800000 in
theorem normal_gap_counts :
    ∃ (c₀ A₀ : ℝ) (j D K₀ : ℕ), 0 < c₀ ∧ 0 < A₀ ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q j
        let ρ := savingExponent (rankAlpha Q)/4
        let K := logFactorCap K₀ D Q
        let P := (c₀*rankAlpha Q^2)^2
        1 ≤ Q ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/(4*(K : ℝ)) ∧
        ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
          ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
            let Y := powerFloor (3*N) γ
            let B := 3*long N
            let U := (witnesses N S Y).filter (fun v => desired K δ S v (rightValue (S-v)))
            (P*A₀/107520)*(N : ℝ)/Real.log (B : ℝ)^7 ≤ (U.card : ℝ) := by
  obtain ⟨c₀,A₀,j,D,K₀,hc₀,hA₀,hRanks⟩ := Chen39FiveDilatedOmegaRelative.physical_rank_counts
  refine ⟨c₀,A₀,j,D,K₀,hc₀,hA₀,?_⟩
  filter_upwards [hRanks,eventually_ge_atTop (128 : ℕ)] with Q hRanks hQ
  obtain ⟨hQ₁,hγ,hρ,hρ₁,hRank⟩ := hRanks
  let γ := maskExponent (rankAlpha Q) Q j
  let ζ := γ/8
  let K := logFactorCap K₀ D Q
  let P := (c₀*rankAlpha Q^2)^2
  have hα := Chen39FiveDilatedOmegaRelative.rank_alpha_small hQ
  have hγ' : γ ≤ 1/33024 := gamma_small hα.2.1
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hζ₁ : ζ ≤ 1 := by dsimp only [ζ]; linarith only [hγ']
  have hK : 2 ≤ K := by
    have hJ := Nat.mul_le_mul_left (4*D+12) (Nat.succ_le_succ (Nat.zero_le (Nat.log 2 Q)))
    simp only [Nat.succ_eq_add_one] at hJ
    unfold K logFactorCap
    omega
  have hCost : 0 < P/107520 := div_pos (pow_pos (mul_pos hc₀ (pow_pos hα.1 2)) 2) (by norm_num)
  obtain ⟨δ,hδ,hδK,hDebit⟩ := eventual_centered_loss hCost hγ hγ' hζ hζ₁ hK
  have hMask := simultaneous_masks hα.1 hα.2.1 Q j
  have hGrow := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 5
  refine ⟨hQ₁,hγ,hρ,hρ₁,δ,hδ,hδK,?_⟩
  filter_upwards [hRank,hMask,hDebit,hGrow,eventually_ge_atTop (2 : ℕ)] with N hRank hMask hDebit hGrow hN
  obtain ⟨E,hE,hCount⟩ := hRank
  refine ⟨E,hE,?_⟩
  intro S hLo hHi hS hGood Y B U
  let w := smallCut B Q
  let T := 5*S-1
  let A := (witnesses N S Y).filter (fun v => Squarefree (sevenProduct S v) ∧
    markedFactors (restored v) (rightValue (S-v)) < K)
  let V := density (roots S) w
  let P' := centeredBands T K δ
  let G := A.filter (fun v => ¬ ∃ r ∈ P',r ∣ restored v)
  obtain ⟨_,hYL,hYR,_,_,hLog,_⟩ := hMask
  have hw : w ≤ B := by
    apply Nat.floor_le_of_le
    change (B : ℝ)^(2*rankAlpha Q) ≤ B
    exact (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (by dsimp only [B,long]; omega)) (hα.2.2.trans (by norm_num))).trans_eq (Real.rpow_one _)
  have hBad := hDebit S w A hLo hHi (hYL.trans hYR) hw hLog (filter_subset ..)
  have hPartition : ((hitsLeft A P').card : ℝ)+(G.card : ℝ)=(A.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun v => ∃ r ∈ P',r∣restored v)
  obtain ⟨hRel,hAbs⟩ := hCount S hLo hHi hS hGood
  have hHalf : (A.card : ℝ)/2 ≤ (G.card : ℝ) := by
    change ((hitsLeft A P').card : ℝ) ≤ (P/107520)*(N : ℝ)*V at hBad
    change (P/53760)*(N : ℝ)*V ≤ (A.card : ℝ) at hRel
    linarith only [hRel,hBad,hPartition]
  have hGrow' : (4 : ℝ) < (T : ℝ)^δ := (by norm_num : (4 : ℝ) < 5).trans_le
    (hGrow.trans (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by dsimp only [T]; omega)) hδ.le))
  have hSub : G ⊆ U := by
    intro v hv
    obtain ⟨hv,hNo⟩ := mem_filter.mp hv
    obtain ⟨hW,hSq,hCap⟩ := mem_filter.mp hv
    have hv₀ := (mem_Ioc.mp (mem_filter.mp hW).1).1
    have hPos : 0 < restored v := by unfold restored; omega
    have hT : T ≤ 4*restored v := by dsimp only [T,restored]; omega
    have hT₀ : 1 ≤ T := by dsimp only [T]; omega
    have hK' : (restored v).primeFactorsList.length ≤ K := by unfold markedFactors at hCap; omega
    exact mem_filter.mpr ⟨hW,hSq,hCap,separation_of_no_band hT₀
      hPos.ne' hT hK hK' hδ hδK hGrow' hNo⟩
  calc
    _ = ((P*A₀/53760)*(N : ℝ)/Real.log (B : ℝ)^7)/2 := by ring
    _ ≤ (A.card : ℝ)/2 := div_le_div_of_nonneg_right hAbs (by norm_num)
    _ ≤ (G.card : ℝ) := hHalf
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hSub)

noncomputable def originalSeparated (X T : ℕ) (γ : ℝ) (K : ℕ) (δ : ℝ) : Finset ℕ :=
  (originalBounded X T γ K).filter (fun q => separated T (T-q) δ)

private theorem transport_subset {X T K : ℕ} {γ δ : ℝ} (hT : T%30=4) :
    (originalRight X T γ).filter (fun q => desired K δ (targetIndex T) ((T-q+2)/5) q) ⊆
      originalSeparated X T γ K δ := by
  intro q hq
  obtain ⟨hq,hSq,hCap,hSep⟩ := mem_filter.mp hq
  have hp := (member_coordinates hq).2.2.2.1
  change restored ((T-q+2)/5)=T-q at hp
  have he : 5*targetIndex T-1=T := by unfold targetIndex; omega
  change markedFactors (restored ((T-q+2)/5)) q < K at hCap
  change separated (5*targetIndex T-1) (restored ((T-q+2)/5)) δ at hSep
  rw [hp] at hCap
  rw [hp,he] at hSep
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hSq⟩,hCap⟩,hSep⟩

set_option maxHeartbeats 900000 in
private theorem original_gap_bridge {c γ ρ δ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hρ₁ : ρ ≤ 1) (K : ℕ)
    (hCount : ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
      ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
        let Y := powerFloor (3*N) γ
        c*(N : ℝ)/Real.log ((3*long N : ℕ) : ℝ)^7 ≤
          (((witnesses N S Y).filter (fun v => desired K δ S v (rightValue (S-v)))).card : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
      ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
        (c/2560)*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ ((originalSeparated X T (γ/2) K δ).card : ℝ) ∧
        ∀ q ∈ originalSeparated X T (γ/2) K δ, Squarefree (rawProduct T q) := by
  have hOrig := original_count_of_normalized hc hγ hρ₁ (desired K δ) hCount
  have hCut := ((tendsto_rpow_atTop (half_pos hγ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 5
  filter_upwards [hOrig,hCut] with X hOrig hCut
  obtain ⟨E,hE,hX⟩ := hOrig
  refine ⟨E,hE,?_⟩
  intro T hL hU hT hG
  have hLower := hX T hL hU hT hG
  have hSub := transport_subset (X := X) (γ := γ/2) (K := K) (δ := δ) hT
  have hY : 5 ≤ powerFloor X (γ/2) := Nat.le_floor hCut
  refine ⟨hLower.trans (Nat.cast_le.mpr (card_le_card hSub)),?_⟩
  intro q hq
  exact member_squarefree hY (mem_filter.mp (mem_filter.mp hq).1).1

/-- Simultaneously for every actual left factor count above one, there is
a prime divisor beyond the balanced exponent by a fixed positive amount. -/
theorem original_gap_counts :
    ∃ (c₀ A₀ : ℝ) (j D K₀ : ℕ), 0 < c₀ ∧ 0 < A₀ ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q j/2
        let ρ := savingExponent (rankAlpha Q)/4
        let K := logFactorCap K₀ D Q
        let c := (c₀*rankAlpha Q^2)^2*A₀/107520/2560
        0 < γ ∧ 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/(4*(K : ℝ)) ∧
        ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
          ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
            let U := originalSeparated X T γ K δ
            c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ (U.card : ℝ) ∧
            ∀ q ∈ U, Squarefree (rawProduct T q) := by
  obtain ⟨c₀,A₀,j,D,K₀,hc₀,hA₀,hRank⟩ := normal_gap_counts
  refine ⟨c₀,A₀,j,D,K₀,hc₀,hA₀,?_⟩
  filter_upwards [hRank] with Q hRank
  obtain ⟨hQ,hγ,hρ,hρ₁,δ,hδ,hδK,hCount⟩ := hRank
  have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hc : 0 < (c₀*rankAlpha Q^2)^2*A₀/107520 := by positivity
  exact ⟨half_pos hγ,hρ,δ,hδ,hδK,original_gap_bridge hc hγ hρ₁ _ hCount⟩

theorem original_member_gap {X T K q : ℕ} {γ δ : ℝ} (hq : q ∈ originalSeparated X T γ K δ) :
    q ∈ originalRight X T γ ∧ markedFactors (T-q) q < K ∧ separated T (T-q) δ := by
  obtain ⟨hq,hSep⟩ := mem_filter.mp hq
  obtain ⟨hBase,hCap⟩ := original_member hq
  exact ⟨hBase,hCap,hSep⟩

#print axioms normal_gap_counts
#print axioms original_gap_counts
#print axioms original_member_gap

end Chen39FiveDilatedPrimeGapFinal
