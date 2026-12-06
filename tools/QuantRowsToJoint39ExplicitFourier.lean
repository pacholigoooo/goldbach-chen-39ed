import QuantRowsToJoint39Auxiliary
import Lean.Meta.Tactic.Delta

/-!
# The explicit Fourier saving of the canonical Chen block

The imported proofs introduce explicit numerical witnesses under existential
statements. We retain their proof fields at those witnesses. The elaborator
expands only the listed source proofs and the kernel checks every resulting
declaration. No analytic estimate is assumed.

The source is `Conjectures/Cuts/Taskbce67d4a088a33fc40a0cd0d.lean` at
`de423746b17cfa099340988b7f9f45a04039cdf6` in the pinned Goldbach checkout.
-/

namespace QuantRowsToJoint39ExplicitFourier

open Lean Elab Command Meta
open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel ChenSquareSample.SieveFourier ChenSquareSample.ChenSieve
open QuantRowsToJoint39Auxiliary
open scoped Topology Classical

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private def witnessSources : List Name := [
  `ChenSquareSample.SieveFourier.remove_presieved_logprime,
  `ChenSquareSample.SieveFourier.remove_presieved_switch,
  `ChenSquareSample.ChenSieve.remove_presieved_rosser,
  `ChenSquareSample.ChenSieve.remove_switched_rosser,
  `ChenSquareSample.ChenMinor.prime_row_fourier,
  `ChenSquareSample.ChenMinor.switch_row_fourier,
  `ChenSquareSample.ChenMinor.fourier_rows,
  `ChenSquareSample.WindowModel.two_box_residual,
  `ChenSquareSample.ChenMinor.residual_boxes,
  `ChenSquareSample.ChenMinor.block_fourier]

private partial def existentialConstructor (e : Expr) : MetaM Expr := do
  let e ← whnf e
  if e.isAppOfArity ``Exists.intro 4 then
    return e
  -- A separate existential can specify a scale threshold before the
  -- final saving is introduced. Its actual value need not be transparent.
  let a := e.getAppArgs
  let (major, branch) ←
    if e.isAppOfArity ``Exists.rec 5 then pure (a[4]!, a[3]!)
    else if e.isAppOfArity ``Exists.casesOn 5 then pure (a[3]!, a[4]!)
    else throwError "source proof no longer introduces an explicit witness: {e.getAppFn}"
  let value ← mkAppM ``Classical.choose #[major]
  let proof ← mkAppM ``Classical.choose_spec #[major]
  existentialConstructor (mkAppN branch #[value, proof])

private def exposeWitness (name source : Name) : MetaM Unit := do
  let info ← getConstInfo source
  let some body := info.value? (allowOpaque := true)
    | throwError "source proof unavailable: {source}"
  let body ← deltaExpand body witnessSources.contains (allowOpaque := true)
  lambdaTelescope body fun xs body => do
    let constructor ← existentialConstructor body
    let args := constructor.getAppArgs
    let type ← mkForallFVars xs (args[1]!.beta #[args[2]!])
    let value ← mkLambdaFVars xs args[3]!
    addDecl (.thmDecl {name, levelParams := info.levelParams, type, value})

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd liftTermElabM do
  exposeWitness `QuantRowsToJoint39ExplicitFourier.source_prime_presieve
    `ChenSquareSample.SieveFourier.remove_presieved_logprime
  exposeWitness `QuantRowsToJoint39ExplicitFourier.source_switch_presieve
    `ChenSquareSample.SieveFourier.remove_presieved_switch
  exposeWitness `QuantRowsToJoint39ExplicitFourier.source_two_box
    `ChenSquareSample.WindowModel.two_box_residual
  exposeWitness `QuantRowsToJoint39ExplicitFourier.source_fourier_rows
    `ChenSquareSample.ChenMinor.fourier_rows
  exposeWitness `QuantRowsToJoint39ExplicitFourier.source_block_fourier
    `ChenSquareSample.ChenMinor.block_fourier

#print axioms source_prime_presieve
#print axioms source_switch_presieve
#print axioms source_two_box
#print axioms source_fourier_rows
#print axioms source_block_fourier

noncomputable def canonicalU (N Q b : ℕ) (η τ : ℝ) : ℕ → ℝ :=
  onBlock N (fun n => blockRaw (3 * N) Q b η τ n - blockCore (3 * N) Q b η τ n)

noncomputable def canonicalModel (N Q : ℕ) (η τ : ℝ) (n : ℕ) : ℝ :=
  modelScalar (3 * N) Q η τ * roughWeight (2 * N) (smallCut (3 * N) Q) n

noncomputable def canonicalGenuine (N Q : ℕ) : ℕ → ℝ :=
  onBlock N (genuine (3 * N) (smallCut (3 * N) Q))

noncomputable def canonicalDebit (N Q b : ℕ) (η C δ : ℝ) : ℕ → ℝ :=
  onBlock N (debit (3 * N) (roughCut (3 * N) η) (smallCut (3 * N) Q) b Q C δ)

structure RankedBlock (N Q b W K : ℕ) (η τ c₀ C δ : ℝ) : Prop where
  positive_scale : 1 ≤ N
  small : SmallBounds N (3 * N) Q b W
  levels : LevelBounds (3 * N) η τ
  sieve : SieveBounds N (3 * N) Q K η τ
  core : CoreBounds N (3 * N) Q b η τ C δ
  positive_model : c₀ * rankAlpha Q ^ 2 * Real.log ((3 * N : ℕ) : ℝ) ≤ modelScalar (3 * N) Q η τ
  fourier : FourierBound (Ioc N (2 * N)) (canonicalU N Q b η τ)
    ((N : ℝ) ^ (1 - savingExponent (rankAlpha Q)))

/-- Fix the original analytical parameters first. After fixing a bottom
    rank, all sufficiently large horizontal ranks work, with a scale
    threshold that may depend on the rank. Both estimates use the same
    canonical block. -/
theorem ranked_physical_blocks :
    ∃ (η τ c₀ Cw c A : ℝ) (s K : ℕ),
      0 < η ∧ η ≤ 1 / 1024 ∧ 0 < τ ∧ τ ≤ 1 / 64 ∧
      0 < c₀ ∧ 1 ≤ Cw ∧ 0 < c ∧ 1 ≤ A ∧
      ∀ b : ℕ, ∀ᶠ Q : ℕ in atTop,
        let C := A * (Q : ℝ)^s
        let δ := rankError Cw c Q
        1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2 * rankAlpha Q < 1 / 262144 ∧
          1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
          ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, τ, c₀, Cw, c, A, s, K, hη, hη', hτ, hτ', hc₀, hCw, hc, hA, ?_⟩
  intro b
  have hRank := choose_rank hc hCw hc₀ (show (0 : ℝ) < 1 by norm_num) hA hj b s 0
  filter_upwards [hRank, source_exponents_at_large_rank hη hτ hκ] with Q hRank hExp
  intro C δ
  obtain ⟨hQ, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', _⟩ := hRank
  let α := rankAlpha Q
  let ℓ := rankExtent b Q
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  let k := min κ (min (ρ / 8388608 / 4) (ρ / 8388608 / 4))
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hQ hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left .. 
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (Q : ℝ)^s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hQ)))
  have hnum := fourier_scales (q := Q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ
    (le_refl σ) hℓ.le hℓη hℓτ
  have hRows := source_fourier_rows (q := Q) (b := b) (η := η) (τ := τ)
    hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hk : 0 < k := hRows.1
  have hk' : k < 1 := hRows.2.1
  have hγ : 0 < arcExponent Q := div_pos hθ (by norm_num)
  have hγ' : arcExponent Q ≤ 1 / 128 := by
    unfold arcExponent
    unfold GoldbachPintzScales.loss at hθloss
    linarith only [hθloss]
  have hα₂ : rankAlpha Q ≤ 1 / 32 := by linarith only [hα']
  have hFourier := (source_block_fourier (q := Q) (b := b) (η := η) (τ := τ)
    hk hk' hC hγ hγ' hα hα₂).2.2
  have hEx : min k (min (arcExponent Q / 2097152) (α / 16)) / 4 = savingExponent α := by
    have h₁ : ρ / 8388608 / 4 = ρ / (2 : ℝ)^25 := by rw [div_div]; norm_num
    have h₂ : arcExponent Q / 2097152 = arcExponent Q / (2 : ℝ)^21 := by norm_num
    simpa only [k, h₁, h₂] using hExp
  refine ⟨hQ, hα, hα', hC, hδ, hδ', W, ?_⟩
  filter_upwards [small_bounds hQ hθ₁ hα' hℓγ W,
    ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := Q) hη hη' hτ hτ' hα' K, hnum, hcore, hRows.2.2, hFourier,
    eventually_ge_atTop (5 : ℕ)] with N sm sc sb₀ fs₀ physical rows fft hN
  let B := 3 * N
  have hB : 1 < B := by dsimp only [B]; omega
  have sb : SieveBounds N B Q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hQ hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B Q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  change FourierBound (Ioc N (2 * N)) (fun n => blockRaw B Q b η τ n - blockCore B Q b η τ n)
    ((N : ℝ) ^ (1 - min k (min (arcExponent Q / 2097152) (α / 16)) / 4)) at hf
  rw [hEx] at hf
  exact ⟨by omega, sm, sc, sb, co, hpositive hB hα sm sc sb,
    hf.congr (fun _ hn => (ite_eq_left hn).symm)⟩

theorem canonical_lower {N Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (h : RankedBlock N Q b W K η τ c₀ C δ) (n : ℕ) :
    canonicalModel N Q η τ n + canonicalU N Q b η τ n - canonicalDebit N Q b η C δ n ≤
      canonicalGenuine N Q n := by
  let B := 3 * N
  let w := smallCut B Q
  let y := middleCut B τ
  exact lower_on_block N B (roughCut B η) w b Q C δ (canonicalMean B Q η τ)
    ((switchSieve B η).mean true w) (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·))
    (primeProduct w.primesLE) _ _ h.core.lower h.core.approx n

theorem canonical_genuine_support {N Q n : ℕ} (h : canonicalGenuine N Q n ≠ 0) :
    n ∈ Ioc N (2 * N) ∧ 3 < n ∧ IsChen n ∧
      Clean (smallCut (3 * N) Q) n ∧ Clean (smallCut (3 * N) Q) (n + 2) := by
  have hn : n ∈ Ioc N (2 * N) := by
    by_contra hh
    exact h (ite_eq_right hh)
  exact ⟨hn, genuine_support (by simpa only [canonicalGenuine, onBlock, ite_eq_left hn] using h)⟩

theorem canonical_genuine_bounds (N Q n : ℕ) :
    0 ≤ canonicalGenuine N Q n ∧ canonicalGenuine N Q n ≤ Real.log ((3 * N : ℕ) : ℝ) := by
  by_cases hn : n ∈ Ioc N (2 * N)
  · simpa only [canonicalGenuine, onBlock, ite_eq_left hn] using
      genuine_bounds (Real.log_natCast_nonneg (3 * N)) (smallCut (3 * N) Q) n
  · simp only [canonicalGenuine, onBlock, ite_eq_right hn, le_refl, true_and]
    exact Real.log_natCast_nonneg _

/-- The auxiliary mask and its floor fit the explicit saving at the same
    horizontal rank. Its frequency bound holds for the actual block error. -/
theorem ranked_block_auxiliary_fourier {Q : ℕ} (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (H b' : ℕ) :
    let γ := maskExponent (rankAlpha Q) H b'
    let κ := savingExponent (rankAlpha Q)
    ∀ᶠ N : ℕ in atTop,
      let B := 3 * N
      let Y := powerFloor B γ
      2 ≤ Y ∧ Y ≤ smallCut B Q ∧ 0 < γ / 4 ∧ γ / 4 ≤ 1 ∧
        (γ / 4) * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) ∧
        ∀ (b W K : ℕ) (η τ c₀ C δ : ℝ), RankedBlock N Q b W K η τ c₀ C δ →
          FourierBound (Ioc N (2 * N))
            (fun q => canonicalU N Q b η τ q * QuantRowsToJoint39Auxiliary.upper Y H b' q)
            ((N : ℝ) ^ (1 - κ / 2)) := by
  intro γ κ
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hγa : γ ≤ rankAlpha Q := by
    unfold γ maskExponent
    exact div_le_self hα.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) b']))
  have hγ₁ : γ / 4 ≤ 1 := by linarith only [hγa, hα₁]
  have hPower := power_cutoff_log_scale hγ (show γ ≤ 2 * rankAlpha Q by linarith only [hγa, hα])
  have hMask := fourier_upper_power hγ.le H b' (mask_exponent_slack hα H b')
  filter_upwards [hPower, hMask] with N hPower hMask
  intro B Y
  obtain ⟨hY, hYw, hYpow, hYlog⟩ := hPower
  refine ⟨hY, hYw, by positivity, hγ₁, hYlog, ?_⟩
  intro b W K η τ c₀ C δ hb
  exact hMask Y hY hYpow (Ioc N (2 * N)) (canonicalU N Q b η τ) hb.fourier

#print axioms ranked_physical_blocks
#print axioms canonical_lower
#print axioms canonical_genuine_support
#print axioms ranked_block_auxiliary_fourier

end QuantRowsToJoint39ExplicitFourier
