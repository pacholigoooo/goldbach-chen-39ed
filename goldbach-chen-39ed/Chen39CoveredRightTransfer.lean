import Chen39FourRowCover
import Chen39OneDimensionalTransfer

/-! Right-end Fourier certificates on four compatible classes, selectable anew
on every physical block. -/

namespace Chen39CoveredRightTransfer

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open ChenAllResidueRows QuantRowsToJoint39WideWheel Chen39FourRowCover Chen39OneDimensionalTransfer
open scoped Classical Topology
noncomputable section

open private QuantRowsToJoint39WideWheel.jointRight_mono
  QuantRowsToJoint39WideWheel.jointRight_anchor_mono from QuantRowsToJoint39WideCount

def rowRight (X : ℕ) (γ : ℝ) (r : ℕ) :=
  let w := powerFloor X γ
  (leftSet X γ).filter fun q => q%6=5 ∧ (q+8)%25 ≠ 0 ∧ Clean w (q+6) ∧
    Clean w (stripFive (q+8)) ∧ wideWheel q ∧ q%1050=r

theorem row_iff {X n q r : ℕ} {γ : ℝ} : q ∈ wideFixedPowerRight X n γ r ↔
    q ∈ rowRight X γ r ∧ n-q ∈ leftSet X γ := by
  simp only [wideFixedPowerRight,wideJointRight,rowRight,leftSet,mem_filter]
  tauto

def Certifies (X : ℕ) (γ : ℝ) (r : ℕ) (u : ℕ → ℝ) (M : ℝ) : Prop :=
  (∀ q, q ∉ Ioc (scale X) (2*scale X) → u q = 0) ∧
  (∀ q ∈ Ioc (scale X) (2*scale X), ¬IsTrueRight q → indicator (rowRight X γ r) q ≤ u q) ∧
  FourierBound (Ioc (scale X) (2*scale X)) u M

private theorem on_failure {X n r : ℕ} {γ M : ℝ} {u : ℕ → ℝ} (h : Certifies X γ r u M)
    (hf : ¬HasRepresentation n) :
    ((wideFixedPowerRight X n γ r).card:ℝ) ≤ pairValue n u (indicator (leftSet X γ)) := by
  let A := wideFixedPowerRight X n γ r
  have hsub : A ⊆ range (n+1) := by
    intro q hq
    have hh := (mem_Ioc.mp (mem_filter.mp (row_iff.mp hq).2).1).1
    exact mem_range.mpr (by omega)
  have hntrue {q : ℕ} (hq : q ≤ n) (hp : n-q ∈ leftSet X γ) : ¬IsTrueRight q := by
    intro hq'
    apply hf
    refine ⟨n-q,mem_range.mpr (by omega),(mem_filter.mp hp).2.1,?_⟩
    rwa [show n-(n-q)=q by omega]
  calc
    (A.card:ℝ) = ∑ _q ∈ A, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ A, u q * indicator (leftSet X γ) (n-q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hr,hp⟩ := row_iff.mp hq
      have hn := Nat.lt_succ_iff.mp (mem_range.mp (hsub hq))
      have h' := h.2.1 q (mem_filter.mp (mem_filter.mp hr).1).1 (hntrue hn hp)
      simpa [indicator,hp,hr] using h'
    _ ≤ _ := by
      unfold pairValue
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro q hq _
      by_cases hp : n-q ∈ leftSet X γ
      · by_cases hqI : q ∈ Ioc (scale X) (2*scale X)
        · have h' := h.2.1 q hqI (hntrue (Nat.lt_succ_iff.mp (mem_range.mp hq)) hp)
          have h₀ : 0 ≤ indicator (rowRight X γ r) q := by
            dsimp [indicator]
            split <;> norm_num
          simpa [indicator,hp] using h₀.trans h'
        · simp [h.1 q hqI]
      · simp [indicator,hp]

def CoveredSaving (γ : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℕ in atTop,
    ∃ (S : Finset ℕ) (u : ℕ → ℕ → ℝ), Covers S ∧ S.card ≤ 4 ∧
      ∀ r ∈ S, Certifies X γ r (u r) ((X:ℝ)^(1-σ))

private theorem row_mono {X n r : ℕ} {γ γ₀ : ℝ} (hX : 1 ≤ X) (hγ : γ ≤ γ₀) :
    wideFixedPowerRight X n γ₀ r ⊆ wideFixedPowerRight X n γ r := by
  have hw : powerFloor X γ ≤ powerFloor X γ₀ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hγ)
  exact (QuantRowsToJoint39WideWheel.jointRight_anchor_mono hw).trans
    (QuantRowsToJoint39WideWheel.jointRight_mono hw)

/-- The four right progressions and their weights can depend on X, provided
they meet each target class. Their errors are paid only once per block. -/
theorem frozen_of_covered :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → CoveredSaving γ → FrozenRightBound := by
  obtain ⟨c,γ₀,ρ,hc,hg,hρ,hCount⟩ := fixed_power_on_every_compatible_row
  refine ⟨γ₀,hg,?_⟩
  rintro γ _ hγ ⟨σ,hσ,hOne⟩
  let δ := min (min ρ σ) (1/2)
  have hd : 0 < δ := lt_min (lt_min hρ hσ) (by norm_num)
  have hd' : δ < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hdρ : δ ≤ ρ := (min_le_left ..).trans (min_le_left ..)
  have hdσ : δ ≤ σ := (min_le_left ..).trans (min_le_right ..)
  refine ⟨δ,1050^2+4,hd,hd',by positivity,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hCount,hOne,eventually_error_power hc hσ,eventually_ge_atTop (120:ℕ)]
    with X hCount hOne hErr hX
  obtain ⟨E,hE,hRows⟩ := hCount
  obtain ⟨S,u,hCover,hCard,hC⟩ := hOne
  let H := c*(X:ℝ)/(1+Real.log X)^6
  let B := fun r : ℕ => largeError X γ H (u r)
  let Bad := (Icc (X+X/2+1) (2*X)).filter (fun n => n%6=4 ∧ ¬HasRepresentation n)
  have hSub : Bad ⊆ E ∪ S.biUnion B := by
    intro n hn
    obtain ⟨hi,h6,hf⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
    by_cases he : n ∈ E
    · exact mem_union_left _ he
    · obtain ⟨r,hr,hrow⟩ := hCover n h6
      refine mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr
        ⟨mem_range.mpr (by unfold scale; omega),?_⟩⟩)
      have hrref := hRows n (by omega) hhi he r hrow
      exact ((hrref.trans (Nat.cast_le.mpr (card_le_card (row_mono (by omega) hγ)))).trans
        (on_failure (hC r hr) hf)).trans (le_abs_self _)
  have hU : ((S.biUnion B).card:ℝ) ≤ 4*(X:ℝ)^(1-σ) := calc
    _ ≤ ∑ r ∈ S, ((B r).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=S) (t:=B)
    _ ≤ ∑ _r ∈ S, (X:ℝ)^(1-σ) := sum_le_sum (fun r hr => hErr (hC r hr).1 (hC r hr).2.2)
    _ = (S.card:ℝ)*(X:ℝ)^(1-σ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
  have hBound : (Bad.card:ℝ) ≤ (E.card:ℝ) + ((S.biUnion B).card:ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_union_le E (S.biUnion B))
  have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hρ' := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hdρ 1)
  have hσ' := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hdσ 1)
  exact hBound.trans ((add_le_add (hE.trans (mul_le_mul_of_nonneg_left hρ' (by positivity)))
    (hU.trans (mul_le_mul_of_nonneg_left hσ' (by positivity)))).trans_eq (by ring))

#print axioms row_iff
#print axioms frozen_of_covered

end
end Chen39CoveredRightTransfer
