import Chen39SparseAPTransfer

/-!
# The unconditional budget for the sparse progression test

The physical six-root main term and the original pointwise debit are
compared at the same cutoff and on the same residue row. The conclusion
sets the size of the only target subsets on which right arithmetic data
are needed.
-/

namespace Chen39SparseAPModel

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary Chen39LeftUpperAP Chen39SparseAPTransfer
open scoped Classical Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def compatible (T a c : ℕ) : Prop :=
  ∀ q ≤ T, q % 1050 = c → (T - q) % 1050 = a ∧ rightWheel q ∧
    ChenSquareSample.BrunCut.Clean 7 q ∧ ChenSquareSample.BrunCut.Clean 7 (q + 2) ∧
    ChenSquareSample.BrunCut.Clean 7 (T - q) ∧ ChenSquareSample.BrunCut.Clean 7 (T - q + 2)

noncomputable def targetRow (N a c : ℕ) : Finset ℕ :=
  (range (4 * N + 1)).filter fun T =>
    5 * N ≤ 2 * T ∧ 2 * T ≤ 7 * N ∧ T % 6 = 4 ∧ compatible T a c

noncomputable def testSize (N : ℕ) (κ : ℝ) : ℕ := ⌊(N : ℝ) ^ (1 - κ / 2)⌋₊ + 1

theorem eventually_energy_small {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log ((3 * N : ℕ) : ℝ)
      let t := c * (N : ℝ) / L^4
      0 < t ∧ 0 < testSize N κ ∧
        ((N : ℝ) ^ (1 - κ))^2 * ((N : ℝ) * L^2) < (testSize N κ : ℝ) * t^2 := by
  have hLog := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    (ChenPrescribedProgressions.log_power_le 10 hκ
      (show 0 < c^2 / (3 : ℝ)^κ by positivity))
  filter_upwards [hLog, eventually_ge_atTop (3 : ℕ)] with N hLog hN L t
  have hN₁ : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have ht : 0 < t := by dsimp only [t]; positivity
  refine ⟨ht, by unfold testSize; omega, ?_⟩
  have hPow : L ^ 10 ≤ c^2 * (N : ℝ)^κ := calc
    _ ≤ c^2 / (3 : ℝ)^κ * (((3 * N : ℕ) : ℝ) ^ κ) := hLog
    _ = _ := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hNpos.le]
      field_simp [show (3 : ℝ)^κ ≠ 0 by positivity]
  have hQ : ((N : ℝ)^(1 - κ))^2 * ((N : ℝ) * L^2) / t^2 ≤ (N : ℝ)^(1 - κ) := calc
    _ = (L^10 / c^2) * (N : ℝ)^(1 - 2 * κ) := by
      dsimp only [t]
      rw [← Real.rpow_mul_natCast hNpos.le,
        show (1 - κ) * (2 : ℕ) = (1 - 2 * κ) + 1 by push_cast; ring,
        Real.rpow_add hNpos, Real.rpow_one]
      field_simp [hL.ne', hc.ne', hNpos.ne']
    _ ≤ (N : ℝ)^κ * (N : ℝ)^(1 - 2 * κ) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sq_pos_of_pos hc)).mpr (hPow.trans_eq (by ring))) (by positivity)
    _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hSize : (N : ℝ)^(1 - κ) < (testSize N κ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hN₁ (show 1 - κ ≤ 1 - κ / 2 by linarith only [hκ])).trans_lt (by
      unfold testSize
      push_cast
      exact Nat.lt_floor_add_one _)
  exact (div_lt_iff₀ (sq_pos_of_pos ht)).mp (hQ.trans_lt hSize)

/-- All inputs to the sparse AP criterion except the signed right
    discrepancy are supplied by the actual canonical block. The fixed
    coefficient `θ` is chosen before the block rank. -/
theorem eventual_ap_model_and_budget {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Q b W K b' : ℕ) (η τ c₀ C δ c₁ : ℝ),
      0 < c₁ ∧ 0 ≤ C ∧ 0 ≤ δ ∧ 0 < savingExponent (rankAlpha Q) ∧
      ∀ᶠ N : ℕ in atTop,
        let B := 3 * N
        let w := smallCut B Q
        let Y := powerFloor B (maskExponent (rankAlpha Q) Q b')
        let L := Real.log (B : ℝ)
        let t := c₁ * (N : ℝ) / L^4
        let H := testSize N (savingExponent (rankAlpha Q))
        let m₀ := modelScalar B Q η τ
        let Ref := fun q => canonicalGenuine N Q q * exactSelector Y q
        let Model := fun q => canonicalModel N Q η τ q * exactSelector Y q
        RankedBlock N Q b W K η τ c₀ C δ ∧ 0 < t ∧ 0 < H ∧
        ((N : ℝ) ^ (1 - savingExponent (rankAlpha Q)))^2 * ((N : ℝ) * L^2) < (H : ℝ) * t^2 ∧
        ∀ a < 1050, ∀ c < 1050, ∀ T ∈ targetRow N a c,
          2 * t + 2 * lineDebit N T 1050 a c (canonicalDebit N Q b η C δ) Ref ≤
            θ * m₀ * apTest (rowLine N T 1050 a c) w b Q T Model := by
  obtain ⟨C₁, C₂, D₁, D₂, hC₁, hC₂, hFinite⟩ := canonical_finite_debit_budget
  obtain ⟨η, τ, c₀, Cw, c, A₁, s, K, _, _, _, _, hc₀, hCw, hc, hA₁, hRank⟩ :=
    ranked_physical_blocks
  obtain ⟨A₀, hA₀, hDensity⟩ := eventually_density_log
  let b := D₁ + 3
  let b' := D₂ + 1
  have hCost := eventually_rank_debit_cost hC₁ hC₂ hCw hc hc₀ hA₁
    (show 0 < θ / 403200 by positivity) s b' D₁ D₂
  obtain ⟨Q, hRankQ, hCostQ⟩ := ((hRank b).and hCost).exists
  obtain ⟨_, hα, hαmin, hC, hδ, hδ₁, W, hBlock⟩ := hRankQ
  let C := A₁ * (Q : ℝ)^s
  let δ := rankError Cw c Q
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let κ := savingExponent (rankAlpha Q)
  have hκ : 0 < κ := by unfold κ savingExponent; positivity
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hαmin]
  let γ := maskExponent (rankAlpha Q) Q b'
  let ζ := γ / 4
  let S := c₀ * rankAlpha Q ^ 2
  let P := S^2
  let c₁ := θ * P * A₀ / 67200
  let ε := θ * P / (403200 * (1 + 5 * C^3))
  have hS : 0 < S := by unfold S; positivity
  have hc₁ : 0 < c₁ := by unfold c₁ P; positivity
  have hε : 0 < ε := by unfold ε P; positivity
  have hAux := ranked_block_auxiliary_fourier hα hα₁ Q b'
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_six hε)
  refine ⟨Q, b, W, K, b', η, τ, c₀, C, δ, c₁, hc₁, hC₀, hδ, hκ, ?_⟩
  filter_upwards [hBlock, hAux, hFinite, hTC, hDensity, eventually_six_rounding,
    eventually_energy_small hκ hc₁, eventually_ge_atTop (20000 : ℕ)] with
    N hBlock hAux hFinite hTC hD hRound hEnergy hN B w Y L t H m₀ Ref Model
  obtain ⟨ht, hH, hEnergy⟩ := hEnergy
  refine ⟨hBlock, ht, hH, hEnergy, ?_⟩
  intro a _ cRow hcRow T hT
  obtain ⟨_, hLo, hHi, _, hRows⟩ := mem_filter.mp hT
  have hRows' := hRows
  change compatible T a cRow at hRows
  let A := rowLine N T 1050 a cRow
  let V := density (rightRoots T) w
  let z := roughCut B η
  have hA : physicalLine N T A := by
    intro q hq
    obtain ⟨hqT, hqI, hpI, hqR, _⟩ := mem_rowLine.mp hq
    exact ⟨hqT, hqI, hpI, (hRows q hqT hqR).2.1⟩
  obtain ⟨hY, hYw, hζ, hζ₁, hLog, _⟩ := hAux
  have hw : 2 ≤ w := hY.trans hYw
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hDv : A₀ / L^6 ≤ V := hD T w hwB
  have hV : 0 ≤ V := (by positivity : 0 ≤ A₀ / L^6).trans hDv
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B]; omega))
  have hz : (B : ℝ)^(1 / 16 : ℝ) ≤ z := hBlock.sieve.z_min
  have hmPos : S * L ≤ m₀ := hBlock.positive_model
  have hm₀ : 0 ≤ m₀ := (mul_nonneg hS.le hL.le).trans hmPos
  have hm (q : ℕ) : 0 ≤ canonicalModel N Q η τ q :=
    mul_nonneg hm₀ (rough_weight_bounds ..).1
  have hModOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : Model q = 0 := by
    change (m₀ * roughWeight (2 * N) w q) * exactSelector Y q = 0
    rw [rough_on_block, onBlock, ite_eq_right hq, mul_zero, zero_mul]
  have hModNonneg (q : ℕ) : 0 ≤ Model q := mul_nonneg (hm q) (selector_unit_interval Y q).1
  have hRd : sixRounding w ≤ (N : ℝ) / 16800 * V := hRound T w hw hBlock.small.cutoffB
  have hMain : P * (N : ℝ) * L^2 * V / 16800 ≤
      m₀ * apTest A w b Q T Model := calc
    _ = (S * L)^2 * ((N : ℝ) / 16800 * V) := by unfold P; ring
    _ ≤ m₀^2 * ((N : ℝ) / 16800 * V) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hS.le hL.le) hmPos 2) (by positivity)
    _ ≤ rowPair T 1050 a cRow (canonicalModel N Q η τ) Model := by
      apply le_trans _ (row_model_six hN hLo hHi hw hYw hm₀ hcRow hRows')
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m₀)
      change (N : ℝ) / 16800 * V ≤ (N : ℝ) / 8400 * V - sixRounding w
      linarith only [hRd]
    _ ≤ _ := model_row_le_ap hw hm₀ hModOut hModNonneg
  have hBlocks := hFinite T Q b W K Y Q b' η τ c₀ C δ ζ A hBlock hA hc₀.le hC₀ hδ hδ₁
    hY hYw le_rfl (by dsimp only [b']; omega) hζ hζ₁ hLog
  have hRank : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤
      θ * P / 403200 := by
    change originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ _ at hCostQ
    exact hCostQ.trans_eq (by dsimp only [P, S]; ring)
  have hSquare : (1 + 5 * C^3) * L^2 * ((B / z : ℕ) : ℝ) ≤
      (θ * P / 403200) * (B : ℝ) * L^2 * V := calc
    _ ≤ (1 + 5 * C^3) * L^2 * (ε * (B : ℝ) * V) :=
      mul_le_mul_of_nonneg_left (hTC T w z hwB hz) (by positivity)
    _ = _ := by
      unfold ε
      have hne : (1 + 5 * C ^ 3) ≠ 0 := by positivity
      field_simp [hne]
  have hvNonneg (q : ℕ) : 0 ≤ canonicalDebit N Q b η C δ q := canonical_debit_nonneg hC₀ hδ
  have hRight : 0 ≤ rightDebit N Q b T Y η τ C δ A := by
    apply sum_nonneg
    intro q _
    exact mul_nonneg (mul_nonneg (hm (T - q)) (hvNonneg q)) (selector_unit_interval Y q).1
  have hUpper : 0 ≤ upperDebit N Q b T Y Q b' η τ A := by
    apply sum_nonneg
    intro q _
    exact mul_nonneg (mul_nonneg (hm (T - q)) (abs_nonneg _)) (sub_nonneg.mpr (selector_bounds hY Q b' q).2)
  have hCost : lineDebit N T 1050 a cRow (canonicalDebit N Q b η C δ) Ref ≤
      θ * P * (N : ℝ) * L^2 * V / 67200 := calc
    _ = leftDebit N Q b T Y η C δ A := by
      unfold lineDebit leftDebit
      apply sum_congr rfl
      intro q _
      simp only [Ref, mul_assoc]
    _ ≤ jointDebit N Q b T Y Q b' η τ C δ A := by
      unfold jointDebit
      exact le_add_of_nonneg_right hRight |>.trans (le_add_of_nonneg_right hUpper)
    _ ≤ 2 * ((θ * P / 403200) * (B : ℝ) * L^2 * V) := by
      apply hBlocks.trans
      rw [two_mul]
      exact add_le_add (by gcongr) hSquare
    _ = _ := by dsimp only [B]; push_cast; ring
  have htV : t ≤ θ * P * (N : ℝ) * L^2 * V / 67200 := calc
    _ = θ * P * (N : ℝ) * L^2 * (A₀ / L^6) / 67200 := by
      dsimp only [t, c₁]
      field_simp [hL.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDv (by positivity)) (by norm_num)
  have hθM := mul_le_mul_of_nonneg_left hMain hθ.le
  linarith only [hθM, hCost, htV]

#print axioms eventually_energy_small
#print axioms eventual_ap_model_and_budget

end Chen39SparseAPModel
