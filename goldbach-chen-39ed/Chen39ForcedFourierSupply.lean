import Chen39RightFourierSupply
import QuantRowsToJoint39ForcedFiveSupply

/-! A fully populated residue forces polynomially many genuine endpoints
if the right-end Fourier certificate can be constructed. -/

namespace Chen39ForcedFourierSupply

open Finset Filter Chen39RightFourierSupply Chen39OneDimensionalTransfer
open ChenSquareSample ChenSquareSample.ChenMinor
open scoped Classical Topology
noncomputable section

open private ChenPrescribedProgressions.log_power_le
  from Conjectures.Goldbach.ChenPrescribedProgressions

private theorem card_candidates_le (X d a : ℕ) (γ : ℝ) :
    ((candidates X d a γ).card:ℝ) ≤ X := by
  have h : candidates X d a γ ⊆ Ioc (scale X) (2*scale X) :=
    (filter_subset ..).trans (filter_subset ..)
  have h' := card_le_card h
  rw [Nat.card_Ioc] at h'
  exact Nat.cast_le.mpr (by unfold scale at h'; omega)

/-- The scale estimates are uniform in the progression, which may vary with X. -/
theorem row_power_cost {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hhalf : σ ≤ 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ {γ : ℝ} {d a : ℕ} {u : ℕ → ℝ}, 0 < d → a < d →
    c*(X:ℝ)/(1+Real.log X)^4 ≤ ((candidates X d a γ).card:ℝ) →
    MajorizesOffTrue X γ u → FourierBound (Ioc (scale X) (2*scale X)) u ((X:ℝ)^(1-σ)) →
    (c/4)^2*(X:ℝ)^(2*σ)/(1+Real.log X)^8 ≤ ((endpoints X d a).card:ℝ) := by
  have hR := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ChenPrescribedProgressions.log_power_le 4 hσ (show 0<c/32 by positivity),
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1, eventually_ge_atTop (2:ℕ)]
    with X hLog hL hX
  intro γ d a u hd ha hA hmajor hFourier
  let L := Real.log (X:ℝ)
  let M := (X:ℝ)^(1-σ)
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hL' : 1 ≤ L := hL
  have hD : 0 < 1+L := by linarith only [hL']
  have hM : 0 < M := Real.rpow_pos_of_pos hx _
  have hPow : M * (X:ℝ)^σ = X := by
    dsimp [M]
    rw [← Real.rpow_add hx, sub_add_cancel,Real.rpow_one]
  have hDen : (1+L)^4 ≤ c/2*(X:ℝ)^σ := calc
    _ ≤ (2*L)^4 := pow_le_pow_left₀ hD.le (by linarith only [hL']) 4
    _ ≤ 2^4*(c/32*(X:ℝ)^σ) := by rw [mul_pow]; gcongr
    _ = _ := by ring
  have hlow : 2*M ≤ ((candidates X d a γ).card:ℝ) := by
    refine le_trans ((le_div_iff₀ (pow_pos hD 4)).mpr ?_) hA
    calc
      _ ≤ 2*M*(c/2*(X:ℝ)^σ) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = c*(M*(X:ℝ)^σ) := by ring
      _ = c*X := by rw [hPow]
  have hu : Real.sqrt ((candidates X d a γ).card:ℝ) ≤ M :=
    (Real.sqrt_le_sqrt (card_candidates_le X d a γ)).trans (by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hhalf]))
  have hC := square_supply hd ha hM hmajor hFourier hlow hu
  have hroot : c/4*(X:ℝ)^σ/(1+L)^4 ≤ ((candidates X d a γ).card:ℝ)/(4*M) := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans (le_of_eq ?_) hA
    calc
      _ = c*(M*(X:ℝ)^σ)/(1+L)^4 := by ring
      _ = c*X/(1+L)^4 := by rw [hPow]
  calc
    _ = (c/4*(X:ℝ)^σ/(1+L)^4)^2 := by
      change (c/4)^2*(X:ℝ)^(2*σ)/(1+L)^8 = _
      rw [show 2*σ=σ*2 by ring,Real.rpow_mul hx.le]
      norm_num only [Real.rpow_ofNat]
      field_simp [hD.ne']
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hroot 2).trans hC

private theorem projected_candidate {X q : ℕ} {γ₀ γ : ℝ} (hX : 1 ≤ X) (hγ : γ ≤ γ₀)
    (hq : q ∈ Chen39RightProjection.projections X γ₀) : q ∈ rightSet X γ := by
  obtain ⟨n,_,hq,_⟩ := Chen39RightProjection.mem_projections hq
  exact (mem_fixed_iff.mp (reference_mono hX hγ hq)).1

/-- Fixed residue 647 can be tested independently of the target.  The second and
third residue together come from the disjoint physical row 106 modulo 210. -/
theorem forced_populations :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ γ : ℝ, γ ≤ γ₀ →
      ∀ᶠ X : ℕ in atTop,
        let H := c*(X:ℝ)/(1+Real.log X)^4
        H ≤ ((candidates X 1050 647 γ).card:ℝ) ∧
        (H/2 ≤ ((candidates X 1050 347 γ).card:ℝ) ∨ H/2 ≤ ((candidates X 1050 947 γ).card:ℝ)) := by
  obtain ⟨γ₀,c,hg,hc,hRows⟩ := QuantRowsToJoint39ForcedFiveSupply.right_reference_supply_two_slots
  refine ⟨γ₀,c,hg,hc,?_⟩
  intro γ hγ
  filter_upwards [hRows,eventually_ge_atTop (1:ℕ)] with X hRows hX
  let P := Chen39RightProjection.projections X γ₀
  let H := c*(X:ℝ)/(1+Real.log X)^4
  have one {a q : ℕ} (hp : q ∈ P) (hm : q%1050=a) : q ∈ candidates X 1050 a γ := by
    have hr := projected_candidate hX hγ hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1,hm⟩,hr⟩
  have h1 : P.filter (fun q => q%1050=647) ⊆ candidates X 1050 647 γ :=
    fun q h => one (mem_filter.mp h).1 (mem_filter.mp h).2
  have h2 : P.filter (fun q => q%1050=347 ∨ q%1050=947) ⊆
      candidates X 1050 347 γ ∪ candidates X 1050 947 γ := by
    intro q h
    rcases (mem_filter.mp h).2 with hq|hq
    · exact mem_union_left _ (one (mem_filter.mp h).1 hq)
    · exact mem_union_right _ (one (mem_filter.mp h).1 hq)
  have hsum : H ≤ ((candidates X 1050 347 γ).card:ℝ) + ((candidates X 1050 947 γ).card:ℝ) := by
    refine hRows.2.trans ?_
    exact_mod_cast (card_le_card h2).trans (card_union_le _ _)
  exact ⟨hRows.1.trans (Nat.cast_le.mpr (card_le_card h1)), le_or_gt (H/2)
    ((candidates X 1050 347 γ).card:ℝ) |>.imp_right (fun h => by linarith only [hsum,h])⟩

/-- Any power-saving certificate must supply polynomially many actual pairs in
both of the disjoint forced-five pools in every sufficiently large block. -/
theorem true_supply_of_certificate :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, γ ≤ γ₀ → OneDimensionalSaving γ →
    ∃ σ k : ℝ, 0 < σ ∧ 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      let H := k*(X:ℝ)^(2*σ)/(1+Real.log X)^8
      H ≤ ((endpoints X 1050 647).card:ℝ) ∧
      (H ≤ ((endpoints X 1050 347).card:ℝ) ∨ H ≤ ((endpoints X 1050 947).card:ℝ)) := by
  obtain ⟨γ₀,c,hg,hc,hPop⟩ := forced_populations
  refine ⟨γ₀,hg,?_⟩
  rintro γ hγ ⟨s,hs,hOne⟩
  let σ := min s (1/2:ℝ)
  have hσ : 0 < σ := lt_min hs (by norm_num)
  have hh : σ ≤ 1/2 := min_le_right ..
  refine ⟨σ,((c/2)/4)^2,hσ,by positivity,?_⟩
  filter_upwards [hPop γ hγ,hOne,row_power_cost (c := c/2) (by positivity) hσ hh,
    eventually_ge_atTop (1:ℕ)] with X hPop hOne hCost hX
  obtain ⟨u,_,hm,hF⟩ := hOne
  have hF' : FourierBound (Ioc (scale X) (2*scale X)) u ((X:ℝ)^(1-σ)) := fun t => (hF t).trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (sub_le_sub_left (min_le_left ..) 1))
  let H := c*(X:ℝ)/(1+Real.log X)^4
  have hh2 : c/2*(X:ℝ)/(1+Real.log X)^4 = H/2 := by dsimp [H]; ring
  have hn : 0 ≤ H := by dsimp [H]; positivity
  have h647 : c/2*(X:ℝ)/(1+Real.log X)^4 ≤ ((candidates X 1050 647 γ).card:ℝ) := by
    rw [hh2]
    exact (by linarith only [hn] : H/2 ≤ H).trans hPop.1
  refine ⟨hCost (by decide) (by decide) h647 hm hF',?_⟩
  rcases hPop.2 with h|h
  · exact Or.inl (hCost (by decide) (by decide) (hh2 ▸ h) hm hF')
  · exact Or.inr (hCost (by decide) (by decide) (hh2 ▸ h) hm hF')

#print axioms row_power_cost
#print axioms forced_populations
#print axioms true_supply_of_certificate

end
end Chen39ForcedFourierSupply
