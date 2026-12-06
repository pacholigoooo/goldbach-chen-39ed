import QuantRowsToJoint39WideDebit
import QuantRowsToJoint39Final

/-! Fixed-power rough witnesses on every compatible physical row. The
unchanged Fourier exception set already takes a union over all left and
right residue pairs. The original six-root main term and debit constants
therefore work simultaneously on each row of the enlarged wheel. -/

namespace QuantRowsToJoint39WideWheel

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open scoped Classical BigOperators Topology

open private ChenSixRoughWindow.wheelRoots_local ChenSixRoughWindow.wheel_avoids_raw from
  ChenSixRoughWindow
open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff
  QuantRowsToJoint39FourMoment.prime_dvd_1050_iff from QuantRowsToJoint39FourMoment
open private ChenSquareSample.RoughModel.primes_eq
  ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private QuantRowsToJoint39Assembly.model_clean QuantRowsToJoint39Assembly.mask_part_nonzero
  QuantRowsToJoint39Assembly.local_debit_eq from QuantRowsToJoint39Assembly
open private ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions
open private QuantRowsToJoint39Final.debit_eq from QuantRowsToJoint39Final


theorem row_model_wide_six {N T w Y a b : ℕ} {m₀ : ℝ}
    (hN : 20000 ≤ N) (hTlo : 5 * N ≤ 2 * T) (hThi : 2 * T ≤ 7 * N)
    (hw : 2 ≤ w) (hY : Y ≤ w) (hm₀ : 0 ≤ m₀) (hb : b < 1050)
    (hRow : ∀ q ≤ T, q % 1050 = b → (T - q) % 1050 = a ∧ wideWheel q ∧
      Clean 7 q ∧ Clean 7 (q + 2) ∧ Clean 7 (T - q) ∧ Clean 7 (T - q + 2)) :
    let m := fun q => m₀ * roughWeight (2 * N) w q
    m₀ ^ 2 * ((N : ℝ) / 8400 * density (rightRoots T) w - sixRounding w) ≤
      rowPair T 1050 a b m (fun q => m q * exactSelector Y q) := by
  dsimp only
  let m := fun q => m₀ * roughWeight (2 * N) w q
  let L := max (N + 1) (T - 2 * N)
  let H := min (2 * N) (T - (N + 1))
  let lo := L / 1050 + 1
  let hi := H / 1050 - 1
  let A := sifted (ChenSixRoughWindow.wheelRoots T b) w lo hi
  let addr (i : ℕ) := 1050 * i + b
  have hInt : lo ≤ hi ∧ N ≤ 4200 * (hi - lo + 1) := by
    dsimp only [lo, hi, L, H]
    omega
  have hV : 0 ≤ density (rightRoots T) w :=
    QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hGeom (i : ℕ) (hiA : i ∈ A) :
      addr i ≤ T ∧ addr i ∈ Ioc N (2 * N) ∧ T - addr i ∈ Ioc N (2 * N) := by
    have hh := mem_Icc.mp (mem_filter.mp hiA).1
    dsimp only [addr, lo, hi, L, H] at hh ⊢
    simp only [mem_Ioc]
    omega
  have hLocal (i : ℕ) (hiA : i ∈ A) (p : ℕ) (hp : p ∈ w.primesLE) (h7 : 7 < p) :
      ¬ p ∣ addr i ∧ ¬ p ∣ addr i + 2 ∧ ¬ p ∣ addr i + 6 ∧ ¬ p ∣ addr i + 8 ∧
        ¬ p ∣ T - addr i ∧ ¬ p ∣ T - addr i + 2 := by
    have hp' : p ∈ FareyBrun.primes w := by rwa [ChenSquareSample.RoughModel.primes_eq]
    have hPrime := Nat.prime_of_mem_primesLE hp
    have hNo : ¬ p ∣ 1050 :=
      fun hd => (not_le_of_gt h7) ((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hPrime).mp hd)
    exact (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff (hGeom i hiA).1).mp
      (ChenSixRoughWindow.wheel_avoids_raw hPrime hNo ((mem_filter.mp hiA).2 p hp'))
  let g (q : ℕ) := ChenPrescribedProgressions.mask 1050 b (fun x => m x * exactSelector Y x) q *
    ChenPrescribedProgressions.mask 1050 a m (T - q)
  have hg (q : ℕ) : 0 ≤ g q := by
    dsimp only [g, ChenPrescribedProgressions.mask]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg hm₀ (rough_weight_bounds ..).1) (selector_unit_interval Y q).1)
        (mul_nonneg hm₀ (rough_weight_bounds ..).1)
    · simp
    · simp
    · simp
  have hS (i : ℕ) (hiA : i ∈ A) : g (addr i) = m₀ ^ 2 := by
    let q := addr i
    obtain ⟨hqT, hqI, hpI⟩ := hGeom i hiA
    have hMod : Nat.mod q 1050 = b := by
      change (1050 * i + b) % 1050 = b
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    obtain ⟨hLeft, _, hq₀, hq₂, hp₀, hp₂⟩ := hRow q hqT hMod
    change Nat.mod (T - q) 1050 = a at hLeft
    have filter_small {p : ℕ} (hp : p ∈ w.primesLE) (h7 : p ≤ 7) : p ∈ (7 : ℕ).primesLE :=
      Nat.mem_primesLE.mpr ⟨h7, Nat.prime_of_mem_primesLE hp⟩
    have hQ : Clean w q ∧ Clean w (q + 2) := by
      constructor <;> intro p hp <;> by_cases h7 : 7 < p
      · exact (hLocal i hiA p hp h7).1
      · exact hq₀ p (filter_small hp (by omega))
      · exact (hLocal i hiA p hp h7).2.1
      · exact hq₂ p (filter_small hp (by omega))
    have hP : Clean w (T - q) ∧ Clean w (T - q + 2) := by
      constructor <;> intro p hp <;> by_cases h7 : 7 < p
      · exact (hLocal i hiA p hp h7).2.2.2.2.1
      · exact hp₀ p (filter_small hp (by omega))
      · exact (hLocal i hiA p hp h7).2.2.2.2.2
      · exact hp₂ p (filter_small hp (by omega))
    have hClean : RightClean Y q := by
      intro p hp h7
      have hpw := Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hY, Nat.prime_of_mem_primesLE hp⟩
      obtain ⟨h₀, h₂, h₆, h₈, _, _⟩ := hLocal i hiA p hpw h7
      exact ⟨h₀, h₂, h₆, h₈⟩
    change g q = _
    dsimp only [g, ChenPrescribedProgressions.mask, m]
    rw [ite_eq_left hMod, ite_eq_left hLeft, QuantRowsToJoint39Assembly.model_clean hqI hQ, QuantRowsToJoint39Assembly.model_clean hpI hP,
      exactSelector, ite_eq_left hClean, mul_one, pow_two]
  have hImage : A.image addr ⊆ range (T + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (by have := (hGeom j hj).1; omega)
  have hInj : Function.Injective addr := by intro i j hij; dsimp [addr] at hij; omega
  have hCount := ChenSixRoughWindow.interval_lower_six (ChenSixRoughWindow.wheelRoots T b)
    hw hInt.1 (ChenSixRoughWindow.wheelRoots_local T b)
  rw [ChenSquareSample.RoughModel.primes_eq] at hCount
  change ((hi - lo + 1 : ℕ) : ℝ) * density (ChenSixRoughWindow.wheelRoots T b) w / 2 -
    sixRounding w ≤ (A.card : ℝ) at hCount
  rw [wheel_density_eq_right_density] at hCount
  have hLen : (N : ℝ) ≤ 4200 * ((hi - lo + 1 : ℕ) : ℝ) := by exact_mod_cast hInt.2
  have hCount' : (N : ℝ) / 8400 * density (rightRoots T) w - sixRounding w ≤ (A.card : ℝ) := by
    nlinarith only [hCount, mul_le_mul_of_nonneg_right hLen hV]
  change _ ≤ rowPair T 1050 a b m (fun q => m q * exactSelector Y q)
  rw [rowPair_swap]
  change _ ≤ ∑ q ∈ range (T + 1), g q
  calc
    _ ≤ m₀ ^ 2 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hCount' (sq_nonneg _)
    _ = ∑ q ∈ A.image addr, g q := by
      rw [sum_image (fun _ _ _ _ h => hInj h), sum_congr rfl hS]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hImage (fun q _ _ => hg q)

noncomputable def wideJointRight (N T w Y r : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter fun q =>
    T - q ∈ Ioc N (2 * N) ∧ IsChen q ∧ IsChen (T - q) ∧
    Clean w q ∧ Clean w (q + 2) ∧ Clean w (T - q) ∧ Clean w (T - q + 2) ∧
    q % 6 = 5 ∧ (q + 8) % 25 ≠ 0 ∧
    Clean Y (q + 6) ∧ Clean Y (ChenAllResidueRows.stripFive (q + 8)) ∧ wideWheel q ∧ q % 1050 = r

private theorem selected_subset_joint {N Q T a b Y : ℕ}
    (hWheel : ∀ q ≤ T, q % 1050 = b → wideWheel q) :
    selectedRight T 1050 a b (canonicalGenuine N Q) (exactSelector Y) ⊆
      wideJointRight N T (smallCut (3 * N) Q) Y b := by
  intro q hq
  obtain ⟨hqT, hb, _, hνq, hνp, hf⟩ := mem_selectedRight.mp hq
  obtain ⟨hqI, _, hChenq, hq₀, hq₂⟩ := canonical_genuine_support hνq
  obtain ⟨hpI, _, hChenp, hp₀, hp₂⟩ := canonical_genuine_support hνp
  have hW := hWheel q hqT hb
  have hY := rightClean_strip_five.mp (QuantRowsToJoint39Assembly.mask_part_nonzero hf)
  have hBoth (p : ℕ) (hp : p ∈ Y.primesLE) :
      ¬ p ∣ q + 6 ∧ ¬ p ∣ ChenAllResidueRows.stripFive (q + 8) := by
    by_cases h7 : 7 < p
    · exact (hY p hp h7).2.2
    · exact (clean_right_at_small_prime
        (Nat.prime_of_mem_primesLE hp) (by omega) hW).2.2
  refine mem_filter.mpr ⟨hqI, hpI, hChenq, hChenp, hq₀, hq₂, hp₀, hp₂, wide_mod_six hW,
    wide_avoids_twenty_five hW,
    fun p hp => (hBoth p hp).1, fun p hp => (hBoth p hp).2, hW, hb⟩

theorem eventual_wide_block_counts {Q b H b' W K : ℕ} {η τ c₀ C δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (hBlock : ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ)
    (hDebit : ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (A : Finset ℕ),
      (∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧ wideWheel q) →
      let B := 3 * N
      let w := smallCut B Q
      let γ := maskExponent (rankAlpha Q) H b'
      let Y := powerFloor B γ
      let ν := canonicalGenuine N Q
      let m := canonicalModel N Q η τ
      let u := canonicalU N Q b η τ
      let v := canonicalDebit N Q b η C δ
      totalDebit T A ν m u v (exactSelector Y) (QuantRowsToJoint39Auxiliary.upper Y H b') ≤
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (B : ℝ) * Real.log (B : ℝ) ^ 2 *
          density (rightRoots T) w / 100800) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (N : ℝ) ^ (1 - savingExponent (rankAlpha Q) / 2) ∧
      ∀ T : ℕ, 5 * N ≤ 2 * T → 2 * T ≤ 7 * N → T ∉ E → ∀ r, compatibleRow T r →
        c * (N : ℝ) / Real.log ((3 * N : ℕ) : ℝ) ^ 6 ≤
          ((wideJointRight N T (smallCut (3 * N) Q)
            (powerFloor (3 * N) (maskExponent (rankAlpha Q) H b')) r).card : ℝ) := by
  obtain ⟨A₀, hA₀, hDensity⟩ := eventually_density_log
  let κ := savingExponent (rankAlpha Q)
  let s := c₀ * rankAlpha Q ^ 2
  let c := s ^ 2 * A₀ / 100800
  have hs : 0 < s := by dsimp only [s]; positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hκ : 0 < κ := by dsimp only [κ, savingExponent]; positivity
  have hPower := eventually_power_exceptions hκ hc (show 0 ≤ 5 * C ^ 3 by positivity)
  have hFour := ranked_block_auxiliary_fourier hα hα₁ H b'
  refine ⟨c, hc, ?_⟩
  filter_upwards [hBlock, hDebit, hDensity, eventually_six_rounding, hPower, hFour,
    eventually_ge_atTop (20000 : ℕ)] with N hBlock hDebit hDensity hRound hPower hFour hN
  let B := 3 * N
  let w := smallCut B Q
  let Y := powerFloor B (maskExponent (rankAlpha Q) H b')
  let ν := canonicalGenuine N Q
  let m := canonicalModel N Q η τ
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  let f := exactSelector Y
  let U := QuantRowsToJoint39Auxiliary.upper Y H b'
  let L := Real.log (B : ℝ)
  let t := c * (N : ℝ) / L ^ 4
  let m₀ := modelScalar B Q η τ
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B]; omega))
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hm₀ : s * L ≤ m₀ := hBlock.positive_model
  have hm₀' : 0 ≤ m₀ := (mul_nonneg hs.le hL.le).trans hm₀
  have hmCap : m₀ ≤ (5 * C ^ 3) * L := by
    dsimp only [m₀, L, B]
    linarith only [hBlock.core.scalar, hL]
  have hνOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : ν q = 0 := by
    exact ite_eq_right hq
  have hmOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : m q = 0 := by
    change m₀ * roughWeight (2 * N) w q = 0
    rw [rough_on_block, onBlock, ite_eq_right hq, mul_zero]
  have huOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : u q = 0 := by
    exact ite_eq_right hq
  have hvOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : v q = 0 := by
    exact ite_eq_right hq
  have hmRange (q : ℕ) : 0 ≤ m q ∧ m q ≤ (5 * C ^ 3) * L := by
    have hh := rough_weight_bounds (2 * N) w q
    exact ⟨mul_nonneg hm₀' hh.1, ((mul_le_mul_of_nonneg_left hh.2 hm₀').trans_eq
      (mul_one _)).trans hmCap⟩
  obtain ⟨hY, hYw, _, _, _, hFUpper⟩ := hFour
  refine ⟨exceptions N 1050 ν m u f U t, ?_, ?_⟩
  · exact hPower 1050 ν m u f U (by decide) hνOut hmOut huOut
      (fun q _ => (abs_of_nonneg (canonical_genuine_bounds N Q q).1).trans_le
        (canonical_genuine_bounds N Q q).2)
      (fun q _ => (abs_of_nonneg (hmRange q).1).trans_le (hmRange q).2)
      (fun q _ => (abs_of_nonneg (selector_unit_interval Y q).1).trans_le
        (selector_unit_interval Y q).2)
      hBlock.fourier (hFUpper b W K η τ c₀ C δ hBlock)
  intro T hTlo hThi hGood bRow hAllowed
  let a := leftSlot T bRow
  have ha : a < 1050 := Nat.mod_lt _ (by decide)
  have hbRow := hAllowed.1
  have hRow (q : ℕ) (hq : q ≤ T) (hres : q % 1050 = bRow) :=
    row_data hAllowed hq hres
  let V := density (rightRoots T) w
  let M := rowPair T 1050 a bRow m (fun q => m q * f q)
  let E := totalDebit T (rowLine N T 1050 a bRow) ν m u v f U
  have hV : A₀ / L ^ 6 ≤ V := hDensity T w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A₀ / L ^ 6).trans hV
  have hRound' : sixRounding w ≤ (N : ℝ) / 16800 * V :=
    hRound T w hw hBlock.small.cutoffB
  have hMain : s ^ 2 * ((N : ℝ) / 16800 * L ^ 2 * V) ≤ M := calc
    _ = (s * L) ^ 2 * ((N : ℝ) / 16800 * V) := by ring
    _ ≤ m₀ ^ 2 * ((N : ℝ) / 16800 * V) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hs.le hL.le) hm₀ 2) (by positivity)
    _ ≤ _ := by
      apply le_trans _ (row_model_wide_six hN hTlo hThi hw hYw hm₀' hbRow hRow)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg m₀)
      change (N : ℝ) / 16800 * V ≤ (N : ℝ) / 8400 * V - sixRounding w
      linarith only [hRound']
  have hCost : E ≤ s ^ 2 * (N : ℝ) * L ^ 2 * V / 33600 := by
    have hh := hDebit T (rowLine N T 1050 a bRow) (by
      intro q hq
      obtain ⟨hqT, hqI, hpI, hqR, _⟩ := mem_rowLine.mp hq
      exact ⟨hqT, hqI, hpI, (hRow q hqT hqR).2.1⟩)
    change E ≤ s ^ 2 * (B : ℝ) * L ^ 2 * V / 100800 at hh
    apply hh.trans_eq
    dsimp only [B]
    push_cast
    ring
  have hMargin : 3 * t ≤ M - E := calc
    _ = s ^ 2 * (N : ℝ) * L ^ 2 * (A₀ / L ^ 6) / 33600 := by
      dsimp only [t, c]
      field_simp [hL.ne']
      ring
    _ ≤ s ^ 2 * (N : ℝ) * L ^ 2 * V / 33600 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) (by norm_num)
    _ ≤ _ := by linarith only [hMain, hCost]
  have hCostEq := QuantRowsToJoint39Assembly.local_debit_eq (T := T) (d := 1050) (a := a) (b := bRow) (f := f) (U := U)
    hνOut hmOut huOut hvOut
  have hJ := count_of_margin ha hbRow (by omega) hGood
    (canonical_genuine_bounds N Q) (fun q => (hmRange q).1)
    (selector_unit_interval Y) (fun q => (selector_bounds hY H b' q).2)
    (canonical_lower hBlock) (by
      dsimp only [M, E] at hMargin
      rw [← hCostEq] at hMargin
      linarith only [hMargin])
  have hS := card_le_card (selected_subset_joint (N := N) (Q := Q) (Y := Y)
    (a := a) (fun q hq hRow' => (hRow q hq hRow').2.1))
  have hJ' : t / L ^ 2 ≤ ((wideJointRight N T w Y bRow).card : ℝ) :=
    ((div_le_iff₀ (sq_pos_of_pos hL)).mpr hJ).trans (Nat.cast_le.mpr hS)
  apply le_trans _ hJ'
  dsimp only [t, L]
  rw [div_div, ← pow_add]

private theorem jointRight_mono {N T w Y Y' r : ℕ} (hY : Y ≤ Y') :
    wideJointRight N T w Y' r ⊆ wideJointRight N T w Y r := by
  intro q hq
  obtain ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25, hOne, hTwo, hWheel⟩ := mem_filter.mp hq
  have cut (p : ℕ) (hp : p ∈ Y.primesLE) : p ∈ Y'.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hY, Nat.prime_of_mem_primesLE hp⟩
  exact mem_filter.mpr ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25,
    fun p hp' => hOne p (cut p hp'), fun p hp' => hTwo p (cut p hp'), hWheel⟩

/-- Transport from the physical box to the original upper-half window.
The fixed power is now written in terms of the original scale X. -/
theorem transport_wide_to_original_window {c γ δ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hδ : δ ≤ 1)
    (w : ℕ → ℕ) (hBlock : ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (N : ℝ) ^ (1 - δ) ∧
      ∀ T : ℕ, 5 * N ≤ 2 * T → 2 * T ≤ 7 * N → T ∉ E → ∀ r, compatibleRow T r →
        c * (N : ℝ) / Real.log ((3 * N : ℕ) : ℝ) ^ 6 ≤
          ((wideJointRight N T (w N) (powerFloor (3 * N) γ) r).card : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - δ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T ∉ E → ∀ r, compatibleRow T r →
        (c / 128) * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤
          ((wideJointRight (3 * X / 5) T (w (3 * X / 5)) (powerFloor X γ) r).card : ℝ) := by
  have hScale : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with X hX
    omega
  filter_upwards [hScale.eventually hBlock, eventually_ge_atTop (40 : ℕ)] with X hX hBig
  let N := 3 * X / 5
  obtain ⟨E, hE, hEnough⟩ := hX
  have hNX : N ≤ X := by dsimp only [N]; omega
  have hTransfer : (N : ℝ) ^ (1 - δ) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNX) (sub_nonneg.mpr hδ)
  refine ⟨E, hE.trans (mul_le_mul_of_nonneg_left hTransfer (by positivity)), ?_⟩
  intro T hTlo hThi hNot r hr
  have hLower : 5 * N ≤ 2 * T := by dsimp only [N]; omega
  have hUpper : 2 * T ≤ 7 * N := by dsimp only [N]; omega
  have hHalf : X ≤ 2 * N := by dsimp only [N]; omega
  have hXC : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXb : X ≤ 3 * N := by omega
  have hUpperB : 3 * N ≤ 2 * X := by dsimp only [N]; omega
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let L' := 1 + Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hL' : 0 < L' := by
    dsimp only [L']
    linarith only [Real.log_natCast_nonneg X]
  have hLog : L ≤ 2 * L' := by
    have h2 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    have hTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    have hBig := Real.log_le_log (Nat.cast_pos.mpr (show 0 < 3 * N by omega))
      (show ((3 * N : ℕ) : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast hUpperB)
    rw [Real.log_mul (by norm_num) hXC.ne'] at hBig
    dsimp only [L, L']
    linarith only [hTwo, hBig]
  have hY : powerFloor X γ ≤ powerFloor (3 * N) γ := by
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXb) hγ
  have hCard := card_le_card (jointRight_mono (N := N) (T := T) (w := w N) (r := r) hY)
  have hCount := (hEnough T hLower hUpper hNot r hr).trans (Nat.cast_le.mpr hCard)
  apply le_trans _ hCount
  have hXR : (X : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hHalf
  calc
    _ = c * ((X : ℝ) / 2) / (2 * L') ^ 6 := by
      change (c / 128) * (X : ℝ) / L' ^ 6 = c * ((X : ℝ) / 2) / (2 * L') ^ 6
      rw [mul_pow]
      field_simp [hL'.ne']
      ring
    _ ≤ c * (N : ℝ) / (2 * L') ^ 6 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa only [mul_comm] using hXR)) hc.le)
      (by positivity)
    _ ≤ c * (N : ℝ) / L ^ 6 := div_le_div_of_nonneg_left (by positivity)
      (pow_pos hL 6) (pow_le_pow_left₀ hL.le hLog 6)

private theorem jointRight_anchor_mono {N T w w' Y r : ℕ} (hw : w ≤ w') :
    wideJointRight N T w' Y r ⊆ wideJointRight N T w Y r := by
  intro q hq
  obtain ⟨hqI, hpI, hCq, hCp, hq, hq₂, hp, hp₂, h6, h25, hOne, hTwo, hWheel⟩ := mem_filter.mp hq
  have cut (r : ℕ) (hr : r ∈ w.primesLE) : r ∈ w'.primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hr).1.trans hw, Nat.prime_of_mem_primesLE hr⟩
  exact mem_filter.mpr ⟨hqI, hpI, hCq, hCp, fun r hr => hq r (cut r hr),
    fun r hr => hq₂ r (cut r hr), fun r hr => hp r (cut r hr), fun r hr => hp₂ r (cut r hr),
    h6, h25, hOne, hTwo, hWheel⟩

/-- The right endpoint set uses a single physical cutoff for all six forms.
Two summands remain actual Chen numbers. -/
noncomputable def wideFixedPowerRight (X T : ℕ) (γ : ℝ) (r : ℕ) : Finset ℕ :=
  wideJointRight (3 * X / 5) T (powerFloor X γ) (powerFloor X γ) r

theorem wide_counts_of_debits {Q b H b' W K : ℕ} {η τ c₀ C δ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (hBlock : ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ)
    (hDebit : ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (A : Finset ℕ),
      (∀ q ∈ A, q ≤ T ∧ q ∈ Ioc N (2 * N) ∧ T - q ∈ Ioc N (2 * N) ∧
        wideWheel q) →
      let B := 3 * N
      let w := smallCut B Q
      let Y := powerFloor B (maskExponent (rankAlpha Q) H b')
      totalDebit T A (canonicalGenuine N Q) (canonicalModel N Q η τ) (canonicalU N Q b η τ)
          (canonicalDebit N Q b η C δ) (exactSelector Y) (QuantRowsToJoint39Auxiliary.upper Y H b') ≤
        (c₀ * rankAlpha Q ^ 2) ^ 2 * (B : ℝ) * Real.log (B : ℝ) ^ 2 *
          RoughModel.density (QuantRowsToJoint39FourMoment.rightRoots T) w / 100800) :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T ∉ E → ∀ r, compatibleRow T r →
        c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤ ((wideFixedPowerRight X T γ r).card : ℝ) := by
  obtain ⟨c, hc, hWeighted⟩ := eventual_wide_block_counts hc₀ hC hα hα₁ hBlock hDebit
  let γ := maskExponent (rankAlpha Q) H b'
  let ρ := savingExponent (rankAlpha Q) / 2
  have hγ : 0 < γ := by dsimp only [γ, maskExponent]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ, savingExponent]; positivity
  have hρ₁ : ρ ≤ 1 := by unfold ρ savingExponent; linarith only [hα₁]
  have hOriginal := transport_wide_to_original_window hc hγ.le hρ₁ (fun N => smallCut (3 * N) Q) hWeighted
  have hScale : Tendsto (fun X : ℕ => 3 * X / 5) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2 * k)] with X hX
    omega
  have hFit := hScale.eventually (ranked_block_auxiliary_fourier hα hα₁ H b')
  refine ⟨c / 128, γ, ρ, by positivity, hγ, hρ, ?_⟩
  filter_upwards [hOriginal, hFit, eventually_ge_atTop (40 : ℕ)] with X hOriginal hFit hBig
  obtain ⟨E, hE, hCount⟩ := hOriginal
  refine ⟨E, hE, ?_⟩
  intro T hLo hHi hNot r hr
  let N := 3 * X / 5
  have hXb : X ≤ 3 * N := by dsimp only [N]; omega
  have hY : powerFloor X γ ≤ smallCut (3 * N) Q := by
    apply le_trans _ hFit.2.1
    apply Nat.floor_le_floor
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXb) hγ.le
  exact (hCount T hLo hHi hNot r hr).trans
    (Nat.cast_le.mpr (card_le_card (jointRight_anchor_mono (N := N) (T := T) hY)))

theorem fixed_power_on_every_compatible_row :
    ∃ c γ ρ : ℝ, 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
      (E.card : ℝ) ≤ 1050 ^ 2 * (X : ℝ) ^ (1 - ρ) ∧
      ∀ T : ℕ, X + X / 2 < T → T ≤ 2 * X → T ∉ E → ∀ r, compatibleRow T r →
        c * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ 6 ≤ ((wideFixedPowerRight X T γ r).card : ℝ) := by
  obtain ⟨C₁, C₂, D₁, D₂, hC₁, hC₂, hFinite⟩ := canonical_finite_debit_wide
  obtain ⟨η, τ, c₀, Cw, c, A₀, s, K, _, _, _, _, hc₀, hCw, hc, hA₀, hRank⟩ :=
    ranked_physical_blocks
  let b := D₁ + 3
  let b' := D₂ + 1
  have hCost := eventually_rank_debit_cost hC₁ hC₂ hCw hc hc₀ hA₀
    (show (0 : ℝ) < 1 / 201600 by norm_num) s b' D₁ D₂
  obtain ⟨Q, hRankQ, hCostQ⟩ := ((hRank b).and hCost).exists
  let C := A₀ * (Q : ℝ) ^ s
  let δ := rankError Cw c Q
  have hRankQ' : 1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2 * rankAlpha Q < 1 / 262144 ∧
      1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := hRankQ
  obtain ⟨_, hα, hα', hC, hδ, hδ₁, W, hBlocks⟩ := hRankQ'
  have hα₁ : rankAlpha Q ≤ 1 := by linarith only [hα']
  have hC₀ := zero_le_one.trans hC
  let γ := maskExponent (rankAlpha Q) Q b'
  let ζ := γ / 4
  let P := (c₀ * rankAlpha Q ^ 2) ^ 2
  let ε := P / (201600 * (1 + 5 * C ^ 3))
  have hε : 0 < ε := by dsimp only [ε, P]; positivity
  have hTC := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (eventually_square_density_six hε)
  have hAux := ranked_block_auxiliary_fourier hα hα₁ Q b'
  apply wide_counts_of_debits (H := Q) (b' := b') hc₀ hC₀ hα hα₁ hBlocks
  filter_upwards [hFinite, hAux, hBlocks, hTC] with N hFinite hAux hBlock hTC
  intro T A hA B w Y
  change 2 ≤ Y ∧ Y ≤ w ∧ 0 < ζ ∧ ζ ≤ 1 ∧
    ζ * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) ∧ _ at hAux
  obtain ⟨hY, hYw, hζ, hζ₁, hLog, _⟩ := hAux
  let z := roughCut B η
  let L := Real.log (B : ℝ)
  let V := density (rightRoots T) w
  have hwB : w ≤ B := hBlock.small.before.trans (by dsimp only [B]; omega)
  have hB : (1 : ℝ) ≤ B := Nat.one_le_cast.mpr (by dsimp only [B]; have := hBlock.positive_scale; omega)
  have hz : (B : ℝ) ^ (1 / 16 : ℝ) ≤ z := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num)).trans
    hBlock.levels.rough_lo
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hFinite' := hFinite T Q b W K Y Q b' η τ c₀ C δ ζ A hBlock hA hc₀.le hC₀ hδ hδ₁
    hY hYw (le_refl _) (by dsimp only [b']; omega) hζ hζ₁ hLog
  have hRankCost : originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ P / 201600 := by
    change originalRankCost C C₁ δ ζ Q D₁ + auxiliaryRankCost C C₂ ζ Q D₂ ≤ _ at hCostQ
    exact hCostQ.trans_eq (by dsimp only [P]; ring)
  have hSquare : (1 + 5 * C ^ 3) * L ^ 2 * ((B / z : ℕ) : ℝ) ≤
      (P / 201600) * (B : ℝ) * L ^ 2 * V := calc
    _ ≤ (1 + 5 * C ^ 3) * L ^ 2 * (ε * (B : ℝ) * V) :=
      mul_le_mul_of_nonneg_left (hTC T w z hwB hz) (by positivity)
    _ = _ := by
      dsimp only [ε]
      have hNC : (1 + 5 * C ^ 3) ≠ 0 := by positivity
      field_simp [hNC]
  rw [QuantRowsToJoint39Final.debit_eq]
  calc
    _ ≤ _ := hFinite'
    _ ≤ ((P / 201600) * (B : ℝ) * L ^ 2 * V) + ((P / 201600) * (B : ℝ) * L ^ 2 * V) :=
      add_le_add (by gcongr) hSquare
    _ = _ := by ring

#print axioms row_model_wide_six
#print axioms fixed_power_on_every_compatible_row

end QuantRowsToJoint39WideWheel