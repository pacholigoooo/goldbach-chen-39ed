import Chen39BothEndDebits
import Chen39CofactorCommonDensity
import ChenPowerHighBandGeometry
import ChenPowerBandAudit

namespace Chen39HighCommonDensity

open Finset Filter ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open ChenHighBandBudget ChenPowerHighBandGeometry Chen39CofactorCommonDensity
open ChenModThreeSemiprime Chen39SmallCofactorEstimate
open scoped Classical

open private ChenHighBandAsymptotic.sqrt_bound from ChenHighBandAsymptotic
open private ChenSquareTailLittleO.eventually_log_pow_le_rpow from ChenSquareTailLittleO
open private Chen39BothEndDebits.lambda_two_eq Chen39BothEndDebits.lambda_two_eq_debit
  Chen39BothEndDebits.four_roots_avoided from Chen39BothEndDebits
open private ChenHighBandFinite.lambdaTwo_nonneg ChenHighBandFinite.sum_union_le_of_nonneg
  from ChenHighBandFinite

/-- The high-band finite majorant is small relative to the original Euler
product. Its uniform lower bound pays for both-label rounding. -/
theorem eventually_high_common_budget {α θ ε : ℝ} (_hθ : 0 ≤ θ)
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n w : ℕ, n ≤ 2 * X → 1 ≤ w → w ≤ X → (w : ℝ) ≤ (X : ℝ) ^ α →
      ∀ H : ℝ, 0 ≤ H → H ≤ 8 * θ + 16 / Real.log (X : ℝ) →
      let V := commonDensity n w
      let B := Real.log ((n + 8 : ℕ) : ℝ)
      40 * ((n : ℝ) * V * B ^ 4 * H +
        ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + (w : ℝ) ^ 4128) * B ^ 4) ≤
        (960 * θ + ε) * (X : ℝ) * V * Real.log (X : ℝ) ^ 4 := by
  obtain ⟨c, hc, hVlower⟩ := commonDensity_inverse_log_lower
  let a : ℝ := 1 / 2 - 4129 * α
  have ha : 0 < a := sub_pos.mpr hExp
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hPow := ChenSquareTailLittleO.eventually_log_pow_le_rpow hCast 6 ha
    (show 0 < ε * c / 480 by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hLog.eventually_ge_atTop 1,
    hLog.eventually_ge_atTop (3840 / ε), hPow, ChenPowerBandAudit.eventually_log_shift_pow_four_le]
    with X hX hLog₁ hLogε hPowX hNear n w hN hw₁ hwX hw H hH₀ hH V B
  let x : ℝ := X
  let ℓ := Real.log x
  let E := (w : ℝ) ^ 4128
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  change 1 ≤ ℓ at hLog₁
  change 3840 / ε ≤ ℓ at hLogε
  change ℓ ^ 6 ≤ (ε * c / 480) * x ^ a at hPowX
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLog₁
  have hV₀ : 0 ≤ V := (commonDensity_bounds n w).1
  have hV₁ : V ≤ 1 := (commonDensity_bounds n w).2
  have hV : c / ℓ ^ 6 ≤ V := hVlower X n w (by omega) hwX hLog₁
  have hB₀ : 0 ≤ B := Real.log_natCast_nonneg _
  have hB : B ^ 4 ≤ (3 / 2 : ℝ) * ℓ ^ 4 := hNear n hN
  have hErrLog : 16 / ℓ ≤ ε / 240 := by
    apply (div_le_iff₀ hℓ).mpr
    have hh := (div_le_iff₀ hε).mp hLogε
    linarith only [hh]
  have hH' : H ≤ 8 * θ + ε / 240 := by linarith only [hH, hErrLog]
  have hn : (n : ℝ) ≤ 2 * x := by
    change (n : ℝ) ≤ 2 * (X : ℝ)
    exact_mod_cast hN
  have hLead : 40 * ((n : ℝ) * V * B ^ 4 * H) ≤ (960 * θ + ε / 2) * x * V * ℓ ^ 4 := by
    calc
      _ ≤ 40 * ((2 * x) * V * ((3 / 2 : ℝ) * ℓ ^ 4) * (8 * θ + ε / 240)) := by gcongr
      _ = _ := by ring
  have hwE : (1 : ℝ) ≤ E := one_le_pow₀ (Nat.one_le_cast.mpr hw₁)
  have hComp : (w : ℝ) * (V + E) ≤ 2 * x ^ (4129 * α) := by
    calc
      _ ≤ (w : ℝ) * (2 * E) :=
        mul_le_mul_of_nonneg_left (by linarith only [hV₁, hwE]) (Nat.cast_nonneg _)
      _ = 2 * (w : ℝ) ^ 4129 := by dsimp only [E]; rw [show 4129 = 4128 + 1 by decide, pow_succ]; ring
      _ ≤ 2 * (x ^ α) ^ 4129 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw _) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, mul_comm α]
  have hNoise : 40 * (((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) ≤ ε / 2 * x * V * ℓ ^ 4 := by
    have hS : x ^ (1 / 2 : ℝ) * x ^ (4129 * α) * x ^ a = x := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hx,
        show 1 / 2 + 4129 * α + a = 1 by dsimp only [a]; ring, Real.rpow_one]
    have hPower : (x ^ (1 / 2 : ℝ) * x ^ (4129 * α)) * ℓ ^ 6 ≤ (ε * c / 480) * x := by
      refine (mul_le_mul_of_nonneg_left hPowX (by positivity)).trans_eq ?_
      calc
        _ = (ε * c / 480) * (x ^ (1 / 2 : ℝ) * x ^ (4129 * α) * x ^ a) := by ring
        _ = _ := by rw [hS]
    calc
      _ = 40 * (((n + 6).sqrt : ℝ) * ((w : ℝ) * (V + E)) * B ^ 4) := by ring
      _ ≤ 40 * ((2 * x ^ (1 / 2 : ℝ)) * (2 * x ^ (4129 * α)) * ((3 / 2 : ℝ) * ℓ ^ 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul (ChenHighBandAsymptotic.sqrt_bound (by omega) hN) hComp
            (by positivity) (by positivity)) hB (pow_nonneg hB₀ _) (by positivity)) (by norm_num)
      _ = (240 * ((x ^ (1 / 2 : ℝ) * x ^ (4129 * α)) * ℓ ^ 6)) / ℓ ^ 2 := by
        field_simp [hℓ.ne']
        ring
      _ ≤ (ε / 2) * c * x / ℓ ^ 2 := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by norm_num)) (by positivity)).trans_eq ?_
        ring
      _ = (ε / 2 * x * ℓ ^ 4) * (c / ℓ ^ 6) := by field_simp [hℓ.ne']
      _ ≤ _ := (mul_le_mul_of_nonneg_left hV (by positivity)).trans_eq (by ring)
  change 40 * ((n : ℝ) * V * B ^ 4 * H + ((n + 6).sqrt : ℝ) * (w : ℝ) * (V + E) * B ^ 4) ≤ _
  rw [mul_add]
  exact (add_le_add hLead hNoise).trans_eq (by change _ = (960 * θ + ε) * x * V * ℓ ^ 4; ring)

noncomputable def highCompositeWeight (S : Finset ℕ) (L : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧ L ≤ (q + 6).minFac),
    Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)

/-- The high debit on any subset of the original physical candidates. -/
theorem eventually_physical_highCompositeWeight_common_density {β α θ ε : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hξ : α ≤ min (β / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hθ : 0 < θ) (hθmax : θ ≤ 1 / 4) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        highCompositeWeight S (powerCut X θ) ≤
          (960 * θ + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  filter_upwards [eventually_high_common_budget hθ.le hExp hε,
    eventually_power_high_band_geometry hθ hθmax hα hExp, eventually_ge_atTop (120 : ℕ)]
    with X hBudget hGeom hX n hn z w S hSub
  let L := powerCut X θ
  let H := ∑ r ∈ primeBand L (n + 6) (fun _ => True), 1 / (r : ℝ)
  let T := S.filter fun q => L ≤ (q + 6).minFac
  let Z := S.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ L ≤ (q + 6).minFac
  let F := fun q => Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)
  let G := fun q => ChenForcedFiveLambdaTwo.lambdaTwo (q + 8) * semiprimeDebit (q + 6)
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hXN : X ≤ n := by omega
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hw₁ : 1 ≤ w := Nat.le_floor (Real.one_le_rpow hx₁ hα.le)
  have hw : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hPow := Real.rpow_le_rpow_of_exponent_le hx₁ (show α ≤ (1 : ℝ) by linarith)
  rw [Real.rpow_one] at hPow
  have hwX : w ≤ X := Nat.cast_le.mp (hw.trans hPow)
  have hData (q : ℕ) (hq : q ∈ S) : Chen39SmallCofactorCandidates.CandidateData X n q w :=
    Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ (hSub hq)
  obtain ⟨hwL, hH⟩ := hGeom n w hHi hw (fun _ => True)
  have hFin := four_anchors_high_band_le hwL hw₁ (by omega : w ≤ n + 8) S (fun _ => True)
    (fun _ => 1) (show (0 : ℝ) ≤ 1 by norm_num) (fun _ => ⟨by norm_num, le_rfl⟩)
    (fun q hq => ⟨(hData q hq).le_target, (hData q hq).shift_squarefree.2,
      fun p hp _ => Chen39BothEndDebits.four_roots_avoided (hData q hq) p hp⟩)
  have hNum := hBudget n w hHi hw₁ hwX hw H (by dsimp [H]; positivity) hH
  have hAct : (∑ q ∈ T, G q) ≤
      (960 * θ + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 := by
    have hMin := minFac_debit_le_balanced S L (fun _ => (1 : ℝ)) (fun _ => by norm_num)
    simpa only [one_mul] using hMin.trans
      (hFin.trans (by simpa only [one_mul, commonDensity, H, L] using hNum))
  have hTerm (q : ℕ) (hq : q ∈ Z) : F q = G q := by
    obtain ⟨hqS, hLen, _⟩ := mem_filter.mp hq
    have h := hData q hqS
    have hMod := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)
    rw [h.mod_six] at hMod
    have hq₃ : q % 3 = 2 := hMod.symm
    dsimp only [F, G]
    rw [Chen39BothEndDebits.lambda_two_eq_debit (by omega : (q + 6) % 3 = 2) h.shift_squarefree.1 hLen,
      ← Chen39BothEndDebits.lambda_two_eq, mul_comm]
  change (∑ q ∈ Z, F q) ≤ _
  rw [sum_congr rfl hTerm]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ =>
    mul_nonneg (ChenHighBandFinite.lambdaTwo_nonneg _) (semiprime_debit_nonneg _))).trans hAct
  intro q hq
  obtain ⟨hqS, _, hLo⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hqS, hLo⟩

/-- Both fixed-power debits use the same finite physical candidate set and
the same original six-root product. Only this composite portion is bounded. -/
theorem eventually_physical_fixed_power_ends_common_density {β α θ ε : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hξ : α ≤ min (β / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hθ : 0 < θ) (hθα : θ ≤ α) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      let Y := ⌊(X : ℝ) ^ θ⌋₊
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
            ((q + 6).minFac ≤ Y ∨ powerCut X θ ≤ (q + 6).minFac)),
          Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)) ≤
          (5056 * θ + ε) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  have hξ' : α ≤ (1 / 8192 : ℝ) := hξ.trans (min_le_right ..)
  have hθmax : θ ≤ (1 / 4 : ℝ) := by linarith only [hθα, hξ']
  filter_upwards [eventually_physical_highCompositeWeight_common_density hβ hα hξ hExp hθ hθmax (half_pos hε),
    eventually_smallCompositeWeight_common_density (half_pos hε), eventually_ge_atTop (120 : ℕ)]
    with X hHigh hLow hX n hn z w Y S hS
  let T := S.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ (q + 6).minFac ≤ Y
  let H := S.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ powerCut X θ ≤ (q + 6).minFac
  let F := fun q => Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)
  have hF (q : ℕ) : 0 ≤ F q := by
    dsimp only [F]
    rw [← Chen39BothEndDebits.lambda_two_eq, ← Chen39BothEndDebits.lambda_two_eq]
    exact mul_nonneg (ChenHighBandFinite.lambdaTwo_nonneg _) (ChenHighBandFinite.lambdaTwo_nonneg _)
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  have hSmall : (∑ q ∈ T, F q) ≤ (4096 * θ + ε / 2) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 :=
    hLow α θ hθ.le hθα hξ' n (by omega) hHi S (fun q hq =>
      candidateConditions_of_data (Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ (hS hq)))
  have hBig : (∑ q ∈ H, F q) ≤ (960 * θ + ε / 2) * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 :=
    hHigh n hn z S hS
  have hUnion : S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
      ((q + 6).minFac ≤ Y ∨ powerCut X θ ≤ (q + 6).minFac)) = T ∪ H := by
    ext q
    simp only [T, H, mem_filter, mem_union]
    tauto
  change (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
    ((q + 6).minFac ≤ Y ∨ powerCut X θ ≤ (q + 6).minFac)), F q) ≤ _
  rw [hUnion]
  exact (ChenHighBandFinite.sum_union_le_of_nonneg hF).trans ((add_le_add hSmall hBig).trans_eq (by ring))

/-- Any prescribed relative budget can be met with fixed positive powers at both ends. -/
theorem exists_physical_fixed_power_ends_epsilon {β α ε : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hξ : α ≤ min (β / 2) (1 / 8192))
    (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ α ∧
      ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, ∀ z : ℕ,
        let w := ⌊(X : ℝ) ^ α⌋₊
        let Y := ⌊(X : ℝ) ^ θ⌋₊
        ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
          (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
              ((q + 6).minFac ≤ Y ∨ powerCut X θ ≤ (q + 6).minFac)),
            Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)) ≤
            ε * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 4 := by
  let θ := min α (ε / 10112)
  have hθ : 0 < θ := lt_min hα (by positivity)
  have hθα : θ ≤ α := min_le_left ..
  refine ⟨θ, hθ, hθα, ?_⟩
  filter_upwards [eventually_physical_fixed_power_ends_common_density hβ hα hξ hExp hθ hθα (half_pos hε)]
    with X hEnds n hn z w Y S hS
  have hCoeff : 5056 * θ + ε / 2 ≤ ε := by
    linarith only [show θ ≤ ε / 10112 from min_le_right ..]
  exact (hEnds n hn z S hS).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Nat.cast_nonneg X))
      (commonDensity_bounds n w).1) (pow_nonneg (Real.log_natCast_nonneg _) _))

end Chen39HighCommonDensity
