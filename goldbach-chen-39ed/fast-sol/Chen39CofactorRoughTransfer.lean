import Chen39CofactorChenCore
import Chen39CofactorRankDebit
import Chen39CofactorLeftModel
import Chen39CofactorDensityScale

/-! A fixed right cofactor family and a count on the original common density
suffice for the one-sided Chen conclusion in the hard 39ed window. -/

namespace Chen39CofactorRoughTransfer

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open Chen39CofactorPrimeSieve Chen39CofactorChenCore Chen39CofactorRankDebit
open Chen39SparseAPModel Chen39SparseAPTransfer
open scoped Classical Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

noncomputable def roughRow (S : Finset ℕ) (X T w : ℕ) : Finset ℕ :=
  ((rowLine (scale X) T 1 0 0).filter (fun q => Clean w (T - q) ∧ Clean w (T - q + 2))).filter
    (fun q => q ∈ S)

noncomputable def chenRow (S : Finset ℕ) (X T w : ℕ) : Finset ℕ :=
  (roughRow S X T w).filter (fun q => IsChen (T - q))

theorem mem_rough_row {S : Finset ℕ} {X T w q : ℕ} :
    q ∈ roughRow S X T w ↔ q ∈ S ∧ q ≤ T ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
      T - q ∈ Ioc (scale X) (2 * scale X) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) := by
  simp only [roughRow, mem_filter, mem_rowLine, Nat.mod_one, and_true]
  tauto

def CommonDensitySupply (S : ℕ → Finset ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ Q : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ T ∈ hardTargets X,
    let w := smallCut (3 * scale X) Q
    a * rankAlpha Q ^ 6 * (X : ℝ) * density (rightRoots T) w ≤ ((roughRow (S X) X T w).card : ℝ)

private theorem scale_tends : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2 * n)] with X hX
  unfold scale
  omega

private theorem model_eq_card {S : Finset ℕ} {X T Q : ℕ} (η τ : ℝ)
    (hS : S ⊆ Ioc (scale X) (2 * scale X)) :
    let N := scale X
    let B := 3 * N
    let w := smallCut B Q
    rowPair T 1 0 0 (canonicalModel N Q η τ) (rightWeight N S) =
      (modelScalar B Q η τ * Real.log (B : ℝ)) * ((roughRow S X T w).card : ℝ) := by
  intro N B w
  rw [Chen39CofactorLeftModel.row_model_eq_clean_mass η τ (right_weight_out hS)]
  simp_rw [rightWeight]
  rw [← sum_filter]
  change modelScalar B Q η τ * (∑ _q ∈ roughRow S X T w, Real.log (B : ℝ)) = _
  rw [sum_const, nsmul_eq_mul]
  ring

private theorem genuine_le_card {S : Finset ℕ} {X T Q : ℕ}
    (hS : S ⊆ Ioc (scale X) (2 * scale X)) :
    let N := scale X
    let B := 3 * N
    let w := smallCut B Q
    rowPair T 1 0 0 (canonicalGenuine N Q) (rightWeight N S) ≤
      Real.log (B : ℝ)^2 * ((chenRow S X T w).card : ℝ) := by
  intro N B w
  let L := Real.log (B : ℝ)
  let ν := canonicalGenuine N Q
  let A := (rowLine N T 1 0 0).filter (fun q => q ∈ S ∧ ν (T - q) ≠ 0)
  have hOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : ν p = 0 := ite_eq_right hp
  rw [rowPair_eq_sum_line hOut (right_weight_out hS)]
  have hSub : A ⊆ chenRow S X T w := by
    intro q hq
    obtain ⟨hrow, hqS, hν⟩ := mem_filter.mp hq
    obtain ⟨hqT, hqI, hpI, _, _⟩ := mem_rowLine.mp hrow
    obtain ⟨_, _, hpC, hp₀, hp₂⟩ := canonical_genuine_support hν
    exact mem_filter.mpr ⟨mem_rough_row.mpr ⟨hqS, hqT, hqI, hpI, hp₀, hp₂⟩, hpC⟩
  calc
    _ = ∑ q ∈ A, ν (T - q) * rightWeight N S q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hNot
      by_cases hqS : q ∈ S
      · have hZero : ν (T - q) = 0 := by
          by_contra h
          exact hNot (mem_filter.mpr ⟨hq, hqS, h⟩)
        rw [hZero, zero_mul]
      · rw [rightWeight, ite_eq_right hqS, mul_zero]
    _ ≤ ∑ _q ∈ A, L ^ 2 := by
      apply sum_le_sum
      intro q _
      rw [pow_two]
      exact mul_le_mul (canonical_genuine_bounds N Q (T - q)).2 (right_weight_bounds N S q).2
        (right_weight_bounds N S q).1 (Real.log_natCast_nonneg B)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (sq_nonneg L)
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using h

set_option maxRecDepth 8192 in
/-- The joint count is the only analytic lower input. The right support can
carry any extra restrictions that persist in its actual distinct witnesses. -/
theorem chens_of_common_density_supply {κ : ℝ} (hκ : 0 < κ) {S : ℕ → Finset ℕ}
    (hRight : ∀ᶠ X : ℕ in atTop, S X ⊆ Ioc (scale X) (2 * scale X) ∧
      ∀ q ∈ S X, RightClean (powerFloor X κ) q)
    (hSupply : CommonDensitySupply S) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ powerFloor X κ ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) * density (rightRoots T) w ≤ ((chenRow (S X) X T w).card : ℝ) := by
  obtain ⟨aR, haR, hSupply⟩ := hSupply
  obtain ⟨C₁, D, hC₁, hFinite⟩ := eventually_debit_against_rough_right
  obtain ⟨A₀, hA₀, hDen⟩ := eventually_density_log
  obtain ⟨η, τ, c₀, Cw, c, A, s, K, _, _, _, _, hc₀, _, hc, hA, hRank⟩ :=
    ranked_physical_blocks
  let b := D + 3
  let r := aR * c₀
  have hr : 0 < r := by dsimp [r]; positivity
  have hRankCost := eventually_rank_left_cost (Cw := Cw) hA hc hC₁
    (show 0 < r / 12 by positivity) s D 8
  obtain ⟨Q, hRankQ, hRankCostQ, hCut, hSupplyQ⟩ :=
    ((hRank b).and (hRankCost.and ((eventually_small_cut_exponent hκ).and hSupply))).exists
  let α := rankAlpha Q
  let σ := savingExponent α
  let ρ := σ / 2
  let C := A * (Q : ℝ)^s
  let δ := rankError Cw c Q
  let P := r * α^8
  let cT := P * A₀ / 4
  obtain ⟨_, hα, hαsmall, hC, hδ, _, W, hBlocks⟩ := hRankQ
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hαsmall; linarith only [hαsmall]
  have hσ : 0 < σ := by unfold σ savingExponent; positivity
  have hρ : 0 < ρ := half_pos hσ
  have hρ' : ρ < 1 := by unfold ρ σ savingExponent; linarith only [hα₁]
  have hP : 0 < P := by dsimp [P]; positivity
  have hcT : 0 < cT := by dsimp [cT]; positivity
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    (eventually_square_density_six (show 0 < P / 12 by positivity))
  refine ⟨Q, P / 8, ρ, hα, by positivity, hρ, hρ', ?_⟩
  filter_upwards [hRight, hSupplyQ, scale_tends.eventually hBlocks, scale_tends.eventually hFinite,
    scale_tends.eventually hTC, scale_tends.eventually hDen,
    scale_tends.eventually (eventually_energy_small hσ hcT), eventually_ge_atTop (480 : ℕ)] with
    X hRight hSupplyX hBlock hFinite hTC hDen hThresh hX w
  let N := scale X
  let B := 3 * N
  let L := Real.log (B : ℝ)
  let z := roughCut B η
  let t := cT * (N : ℝ) / L^4
  let R := rightWeight N (S X)
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  let E := (range (4 * N + 1)).filter fun T => t ≤ |rowPair T 1 0 0 u R|
  have hB : X ≤ B := (Chen39CofactorDensityScale.original_scale_bounds (by omega : 4 ≤ X)).1
  have hB₁ : 1 < B := (show 1 < X by omega).trans_le hB
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr hB₁)
  have hwZ : w ≤ powerFloor X κ := old_cut_le_richert (by omega) hα.le hCut
  have hSmallCut : powerFloor X α ≤ w := by
    unfold w smallCut powerFloor
    apply Nat.floor_mono
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hB) hα.le).trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ B)) (by linarith only [hα]))
  have hNsmall : N ≤ X := by dsimp only [N, scale]; omega
  have hNlarge : (X : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show X ≤ 2 * N by dsimp only [N, scale]; omega)
  obtain ⟨hS, hClean⟩ := hRight
  obtain ⟨ht, _, hEnergySmall⟩ := hThresh
  have hEnergy := canonical_row_error_energy (c := 0) hBlock (show 0 < (1 : ℕ) by decide)
    (show 0 < (1 : ℕ) by decide) hL.le (right_weight_out hS)
    (fun q _ => (abs_of_nonneg (right_weight_bounds N (S X) q).1).trans_le (right_weight_bounds N (S X) q).2)
  have hE : (E.card : ℝ) < (testSize N σ : ℝ) :=
    (Chen39SignedFourier.card_abs_le_of_l2 ht hEnergy).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos ht)).mpr hEnergySmall)
  have hEN : E.card ≤ ⌊(N : ℝ)^(1 - ρ)⌋₊ := by
    have h : E.card < testSize N σ := Nat.cast_lt.mp hE
    exact Nat.lt_succ_iff.mp h
  have hEbound : (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) :=
    (Nat.cast_le.mpr hEN).trans ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNsmall) (sub_nonneg.mpr hρ'.le)))
  refine ⟨hSmallCut, hwZ, E, hEbound, ?_⟩
  intro T hT hGood
  let V := density (rightRoots T) w
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B, N]; omega)
  have hV : A₀ / L^6 ≤ V := hDen T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₀ / L^6).trans hV
  have hCard : aR * α^6 * (X : ℝ) * V ≤ ((roughRow (S X) X T w).card : ℝ) := hSupplyX T hT
  have hm₀ : (c₀ * α^2) * L ≤ modelScalar B Q η τ := hBlock.positive_model
  have hmPos : 0 ≤ modelScalar B Q η τ :=
    (mul_nonneg (mul_nonneg hc₀.le (sq_nonneg α)) hL.le).trans hm₀
  have hMain : P * (N : ℝ) * L^2 * V ≤ rowPair T 1 0 0 m R := calc
    _ ≤ P * (X : ℝ) * L^2 * V := by gcongr
    _ = (((c₀ * α^2) * L) * L) * (aR * α^6 * (X : ℝ) * V) := by dsimp only [P, r]; ring
    _ ≤ (modelScalar B Q η τ * L) * ((roughRow (S X) X T w).card : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hm₀ hL.le) hCard (by positivity) (mul_nonneg hmPos hL.le)
    _ = _ := (model_eq_card η τ hS).symm
  have hRank' : (16 * C^3) * C₁ * ((δ + 18 / (2 : ℝ)^Q) / α^D) ≤ P / 12 :=
    hRankCostQ.trans_eq (by dsimp only [P]; ring)
  have hSpace := hFinite T Q b W K η τ c₀ C δ (S X) hBlock (zero_le_one.trans hC) hδ
    le_rfl hα hα₁ hS (fun q hq ℓ hℓ h7 => hClean q hq ℓ
      (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hℓ).1.trans hwZ, Nat.prime_of_mem_primesLE hℓ⟩) h7)
  have hSquare := hTC T w z hwB hBlock.sieve.z_min
  have hDebit : rowPair T 1 0 0 v R ≤ P / 2 * (N : ℝ) * L^2 * V := calc
    _ ≤ ((P / 12) * (B : ℝ) * L^2 * V) + L^2 * ((P / 12) * (B : ℝ) * V) := by
      apply hSpace.trans
      exact add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hSquare (sq_nonneg L))
    _ = _ := by dsimp only [B, N]; push_cast; ring
  have hTsize : t ≤ (P / 4) * (N : ℝ) * L^2 * V := calc
    _ = (P / 4) * (N : ℝ) * L^2 * (A₀ / L^6) := by
      dsimp only [t, cT]
      field_simp [hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hHi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1).2
  have hTrange : T ∈ range (4 * N + 1) := mem_range.mpr (by dsimp only [N, scale]; omega)
  have hSmallErr : -t ≤ rowPair T 1 0 0 u R :=
    (abs_lt.mp (lt_of_not_ge (fun h => hGood (mem_filter.mpr ⟨hTrange, h⟩)))).1.le
  have hTrue : (P / 4) * (N : ℝ) * L^2 * V ≤ rowPair T 1 0 0 ν R := by
    have h := genuine_lower_cofactor (T := T) (S := S X) hBlock
    linarith only [h, hMain, hDebit, hTsize, hSmallErr]
  have hUpper := genuine_le_card (T := T) (Q := Q) hS
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hL)
  calc
    _ ≤ (P / 8) * (2 * (N : ℝ)) * V * L^2 := by gcongr
    _ = (P / 4) * (N : ℝ) * L^2 * V := by ring
    _ ≤ _ := hTrue.trans (hUpper.trans_eq (mul_comm ..))

/-- Right supply in the cofactor variable. The cutoff includes the prime
seven, and the true cofactor lies above the cutoff. -/
noncomputable def fixedPrimeCofactors (X Z : ℕ) : Finset ℕ :=
  (cofactorWindow X).filter fun u =>
    Z < u ∧ u.Prime ∧ u % 30 = 11 ∧
      Clean Z (rightOf u) ∧ Clean Z (rightOf u + 2) ∧ Clean Z (rightOf u + 6)

noncomputable def fixedPrimeRight (X Z : ℕ) : Finset ℕ :=
  (fixedPrimeCofactors X Z).image rightOf

noncomputable def roughPrimeCofactors (X T Z : ℕ) : Finset ℕ :=
  (fixedPrimeCofactors X Z).filter fun u =>
    Clean Z (T - rightOf u) ∧ Clean Z (T - rightOf u + 2)

theorem mem_rough_prime_cofactors {X T Z u : ℕ} :
    u ∈ roughPrimeCofactors X T Z ↔
      u ∈ cofactorWindow X ∧ Z < u ∧ u.Prime ∧ u % 30 = 11 ∧
        Clean Z (rightOf u) ∧ Clean Z (rightOf u + 2) ∧ Clean Z (rightOf u + 6) ∧
        Clean Z (T - rightOf u) ∧ Clean Z (T - rightOf u + 2) := by
  simp only [roughPrimeCofactors, fixedPrimeCofactors, mem_filter]
  tauto

theorem rough_cofactor_card_le_row {X T Z w : ℕ} (hX : 480 ≤ X)
    (hT : T ∈ hardTargets X) (hwZ : w ≤ Z) :
    (roughPrimeCofactors X T Z).card ≤ (roughRow (fixedPrimeRight X Z) X T w).card := by
  let A := roughPrimeCofactors X T Z
  have hWin := (mem_filter.mp hT).1
  have hU (u : ℕ) (hu : u ∈ A) : u ∈ cofactorWindow X :=
    (mem_filter.mp (mem_filter.mp hu).1).1
  have hInj : Set.InjOn rightOf (↑A : Set ℕ) := by
    intro u hu v hv he
    have hUeq := (cofactor_physical hX hWin (hU u hu)).2.2.2.1
    have hVeq := (cofactor_physical hX hWin (hU v hv)).2.2.2.1
    change rightOf u = rightOf v at he
    change rightOf u + 8 = 5 * u at hUeq
    change rightOf v + 8 = 5 * v at hVeq
    omega
  rw [← card_image_of_injOn hInj]
  apply card_le_card
  intro q hq
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
  obtain ⟨hqT, hqI, hpI, _, _⟩ := cofactor_physical hX hWin (hU u hu)
  obtain ⟨hS, hp₀, hp₂⟩ := mem_filter.mp hu
  exact mem_rough_row.mpr ⟨mem_image.mpr ⟨u, hS, rfl⟩, hqT, hqI, hpI,
    clean_mono hwZ hp₀, clean_mono hwZ hp₂⟩

theorem fixed_prime_right_support {X Z q : ℕ} (hX : 480 ≤ X) (hq : q ∈ fixedPrimeRight X Z) :
    q ∈ Ioc (scale X) (2 * scale X) ∧ Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ u.Prime ∧ u % 30 = 11 ∧ q + 8 = 5 * u := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
  obtain ⟨hU, hZ, hPrime, hMod, hQ, hQ₂, hQ₆⟩ := mem_filter.mp hu
  obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hU
  have hU₀ : 8 ≤ 5 * u := by
    have := Nat.div_le_div_right (c := 6) hX
    omega
  refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hQ, hQ₂, hQ₆, u, hU, hZ, hPrime, hMod, Nat.sub_add_cancel hU₀⟩ <;>
    dsimp only [scale, rightOf] <;> omega

private theorem fixed_prime_right_clean {X Z q : ℕ} (hX : 480 ≤ X) (hq : q ∈ fixedPrimeRight X Z) :
    RightClean Z q := by
  obtain ⟨_, hQ, hQ₂, hQ₆, u, _, huZ, hPrime, _, hEq⟩ := fixed_prime_right_support hX hq
  intro ℓ hℓ hSeven
  obtain ⟨hLe, hPrimeℓ⟩ := Nat.mem_primesLE.mp hℓ
  refine ⟨hQ ℓ hℓ, hQ₂ ℓ hℓ, hQ₆ ℓ hℓ, ?_⟩
  rw [hEq, hPrimeℓ.dvd_mul, not_or]
  exact ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
    fun h => (huZ.not_ge (((Nat.dvd_prime hPrime).mp h).resolve_left hPrimeℓ.ne_one ▸ hLe))⟩

/-- A count at the fixed physical cutoff suffices, with no rank-dependent
count as an additional input. -/
def FixedCutPrimeSupply (κ : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop, ∀ T ∈ hardTargets X,
    let Z := powerFloor X κ
    a * (X : ℝ) * density (rightRoots T) Z ≤ ((roughPrimeCofactors X T Z).card : ℝ)

theorem common_density_supply_of_fixed_cut {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : FixedCutPrimeSupply κ) :
    CommonDensitySupply (fun X => fixedPrimeRight X (powerFloor X κ)) := by
  obtain ⟨a, ha, hMass⟩ := h
  obtain ⟨c, hc, hCompare⟩ := Chen39CofactorDensityScale.eventually_original_commonDensity_lower hκ₁
  refine ⟨a * c, by positivity, ?_⟩
  filter_upwards [eventually_small_cut_exponent hκ, eventually_ge_atTop (1 : ℕ)] with Q hQcut hQ
  have hQpos : 0 < Q := by omega
  have hα : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hCut : 2 * rankAlpha Q < κ := by linarith only [hQcut, hα]
  filter_upwards [hCompare Q hQpos hCut, hMass, eventually_ge_atTop (480 : ℕ)] with
    X hComp hMass hX T hT w
  let Z := powerFloor X κ
  obtain ⟨hwZ, hV⟩ := hComp T
  calc
    _ = (a * (X : ℝ)) * (c * rankAlpha Q ^ 6 * density (rightRoots T) w) := by ring
    _ ≤ (a * (X : ℝ)) * density (rightRoots T) Z := mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ _ := (hMass T hT).trans (Nat.cast_le.mpr (rough_cofactor_card_le_row hX hT hwZ))

theorem prime_cofactor_chens_of_fixed_cut_supply {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : FixedCutPrimeSupply κ) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) * density (rightRoots T) w ≤ ((chenRow (fixedPrimeRight X Z) X T w).card : ℝ) := by
  apply chens_of_common_density_supply hκ _ (common_density_supply_of_fixed_cut hκ hκ₁ h)
  filter_upwards [eventually_ge_atTop (480 : ℕ)] with X hX
  exact ⟨fun _ hq => (fixed_prime_right_support hX hq).1, fun _ hq => fixed_prime_right_clean hX hq⟩

/-- A fixed cutoff supply gives an explicit six-logarithm count on each
good target of the original hard window. -/
theorem prime_cofactor_chens_log_six_of_fixed_cut_supply {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (h : FixedCutPrimeSupply κ) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ)^(1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ)^6 ≤ ((chenRow (fixedPrimeRight X Z) X T w).card : ℝ) := by
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hResult⟩ := prime_cofactor_chens_of_fixed_cut_supply hκ hκ₁ h
  obtain ⟨A, hA, hDen⟩ := eventually_density_log
  refine ⟨Q, c * A / 64, ρ, hα, by positivity, hρ, hρ₁, ?_⟩
  filter_upwards [hResult, scale_tends.eventually hDen, eventually_ge_atTop (4 : ℕ)] with
    X hResult hDen hX w Z
  obtain ⟨hLeft, hwZ, E, hE, hCounts⟩ := hResult
  refine ⟨hLeft, hwZ, E, hE, ?_⟩
  intro T hT hGood
  let B := 3 * scale X
  let L := Real.log (B : ℝ)
  let Lx := Real.log (X : ℝ)
  have ⟨hXle, hBle⟩ := Chen39CofactorDensityScale.original_scale_bounds hX
  have hZle : Z ≤ X := by
    unfold Z powerFloor
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) hκ₁).trans_eq
      (Real.rpow_one _)
  have hV : A / L^6 ≤ density (rightRoots T) w := hDen T w (hwZ.trans (hZle.trans hXle))
  have hB₁ : 1 < B := (show 1 < X by omega).trans_le hXle
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr hB₁)
  have hPower : (B : ℝ) ≤ (X : ℝ)^2 := by
    calc
      _ ≤ 2 * (X : ℝ) := by exact_mod_cast hBle
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ X by omega)) (Nat.cast_nonneg X)
  have hScale : L ≤ 2 * Lx := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hB₁)) hPower
    rw [Real.log_pow] at h
    simpa only [L, Lx, Nat.cast_ofNat] using h
  have hDiv : A / (2 * Lx)^6 ≤ A / L^6 :=
    div_le_div_of_nonneg_left hA.le (pow_pos hL 6) (pow_le_pow_left₀ hL.le hScale 6)
  calc
    _ = (c * (X : ℝ)) * (A / (2 * Lx)^6) := by dsimp only [Lx]; rw [mul_pow]; ring
    _ ≤ (c * (X : ℝ)) * (A / L^6) := mul_le_mul_of_nonneg_left hDiv (by positivity)
    _ ≤ (c * (X : ℝ)) * density (rightRoots T) w := mul_le_mul_of_nonneg_left hV (by positivity)
    _ ≤ _ := hCounts T hT hGood

/-- The same right index counted in the lower bound has the prime cofactor,
and its reflected left endpoint is a genuine Chen prime. -/
theorem mem_prime_cofactor_chen_row {X T Z w q : ℕ} (hX : 480 ≤ X)
    (hq : q ∈ chenRow (fixedPrimeRight X Z) X T w) :
    q ≤ T ∧ q ∈ Ioc (scale X) (2 * scale X) ∧ T - q ∈ Ioc (scale X) (2 * scale X) ∧
      IsChen (T - q) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) ∧
      Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
      ∃ u ∈ cofactorWindow X, Z < u ∧ u.Prime ∧ u % 30 = 11 ∧ q + 8 = 5 * u := by
  obtain ⟨hRough, hChen⟩ := mem_filter.mp hq
  obtain ⟨hS, hqT, hqI, hpI, hp₀, hp₂⟩ := mem_rough_row.mp hRough
  obtain ⟨_, hq₀, hq₂, hq₆, hu⟩ := fixed_prime_right_support hX hS
  exact ⟨hqT, hqI, hpI, hChen, hp₀, hp₂, hq₀, hq₂, hq₆, hu⟩

#print axioms chens_of_common_density_supply
#print axioms mem_rough_prime_cofactors
#print axioms rough_cofactor_card_le_row
#print axioms common_density_supply_of_fixed_cut
#print axioms prime_cofactor_chens_of_fixed_cut_supply
#print axioms prime_cofactor_chens_log_six_of_fixed_cut_supply
#print axioms mem_prime_cofactor_chen_row

end Chen39CofactorRoughTransfer
