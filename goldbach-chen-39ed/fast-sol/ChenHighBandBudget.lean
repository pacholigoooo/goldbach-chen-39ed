import ChenHighBandFinite
import ChenHighBandAsymptotic
import ChenSixDensityUpper39

namespace ChenHighBandBudget

open Finset Filter ChenSquareSample.RoughModel ChenBalancedSemiprimeDebit
open ChenForcedFiveLambdaTwo ChenModThreeSemiprime ChenHighBandAsymptotic ChenSquareTailLittleO
open QuantRowsToJoint39FourMoment (rightRoots rightRoots_local)
open scoped Classical

open private ChenHighBandFinite.lambdaTwo_nonneg from ChenHighBandFinite

private theorem log_four_lt_two : Real.log 4 < 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_lt_d9]

private theorem prime_labels_card_le (L B : ℕ) (keep : ℕ → Prop) : (primeBand L B keep).card ≤ B.sqrt := by
  have hSub : primeBand L B keep ⊆ Icc 1 B.sqrt := by
    intro p hp
    obtain ⟨hI, hP, _⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hP.one_lt.le, (mem_Icc.mp hI).2⟩
  calc
    _ ≤ (Icc 1 B.sqrt).card := card_le_card hSub
    _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private theorem finite_rhs_le {n w L : ℕ} (hw : 1 ≤ w) (hwB : w ≤ n + 8) (keep : ℕ → Prop)
    {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M) :
    let B := Real.log ((n + 8 : ℕ) : ℝ)
    let H := ∑ r ∈ primeBand L (n + 6) keep, 1 / (r : ℝ)
    let Q := ((n + 6).sqrt : ℝ)
    let E := (w : ℝ) ^ 4128
    (M * B ^ 2 * (Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2)) * (4 * (n : ℝ) * V * H + Q * (4 * V + E)) +
      (∑ r ∈ primeBand L (n + 6) keep, ∑ d ∈ w.primesLE,
        (M * Real.log (d : ℝ) * B ^ 3) * (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * V) + E)) ≤
      M * (40 * ((n : ℝ) * V * B ^ 4 * H + Q * (w : ℝ) * (V + E) * B ^ 4)) := by
  dsimp only
  let P := primeBand L (n + 6) keep
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let Q := ((n + 6).sqrt : ℝ)
  let E := (w : ℝ) ^ 4128
  let H := ∑ r ∈ P, 1 / (r : ℝ)
  let D := ∑ d ∈ w.primesLE, Real.log (d : ℝ) / (d : ℝ)
  let T := ∑ d ∈ w.primesLE, Real.log (d : ℝ)
  let N := (n : ℝ) * V * H
  let F := Q * (w : ℝ) * (V + E)
  have hB : 1 ≤ B := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    exact Real.exp_one_lt_three.le.trans (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hwReal : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr hw
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hD : D ≤ 4 * B := by
    have hWL := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) (Nat.cast_le.mpr hwB)
    calc
      _ ≤ Real.log 4 * (1 + Real.log (w : ℝ)) := ChenPrimeBandHarmonics.sum_log_div_primesLE_le w
      _ ≤ 2 * (1 + Real.log (w : ℝ)) :=
        mul_le_mul_of_nonneg_right log_four_lt_two.le (by linarith only [Real.log_natCast_nonneg w])
      _ ≤ _ := by linarith only [hWL, hB]
  have hT : T ≤ 2 * (w : ℝ) :=
    (ChenPrimeBandHarmonics.sum_log_primesLE_le w).trans
      (mul_le_mul_of_nonneg_right log_four_lt_two.le (Nat.cast_nonneg _))
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hP : (P.card : ℝ) ≤ Q := Nat.cast_le.mpr (prime_labels_card_le L (n + 6) keep)
  have hClean : (M * B ^ 2 * (Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2)) * (4 * N + Q * (4 * V + E)) ≤
      4 * M * B ^ 4 * (N + F) := by
    have hL6 := Real.log_le_log (by positivity : 0 < ((n + 6 : ℕ) : ℝ))
      (Nat.cast_le.mpr (show n + 6 ≤ n + 8 by omega))
    have h6' : Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2 ≤ B ^ 2 := by
      have hh := pow_le_pow_left₀ (Real.log_natCast_nonneg (n + 6)) hL6 2
      linarith only [hh, sq_nonneg B]
    have hTail : Q * (4 * V + E) ≤ 4 * F := by
      calc
        _ ≤ Q * (4 * (V + E)) := mul_le_mul_of_nonneg_left (by linarith) hQ
        _ ≤ (Q * (w : ℝ)) * (4 * (V + E)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hQ hwReal) (by positivity)
        _ = _ := by dsimp only [F]; ring
    calc
      _ ≤ (M * B ^ 2 * B ^ 2) * (4 * N + 4 * F) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h6' (by positivity)) (add_le_add le_rfl hTail)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hExpand (r d : ℕ) :
      (M * Real.log (d : ℝ) * B ^ 3) * (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * V) + E) =
      (M * B ^ 3 * ((44 / 5 : ℝ) * (n : ℝ) * V * (1 / (r : ℝ)))) * (Real.log (d : ℝ) / (d : ℝ)) +
        (M * B ^ 3 * ((44 / 5 : ℝ) * V + E)) * Real.log (d : ℝ) := by
    rw [Nat.cast_mul, div_mul_eq_div_div]
    ring
  have hDouble :
      (∑ r ∈ P, ∑ d ∈ w.primesLE,
        (M * Real.log (d : ℝ) * B ^ 3) * (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * V) + E)) =
      M * B ^ 3 * ((44 / 5 : ℝ) * N * D + (P.card : ℝ) * ((44 / 5 : ℝ) * V + E) * T) := by
    have hInner (r : ℕ) :
        (∑ d ∈ w.primesLE, (M * Real.log (d : ℝ) * B ^ 3) *
          (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * V) + E)) =
        (M * B ^ 3 * ((44 / 5 : ℝ) * (n : ℝ) * V * D)) * (1 / (r : ℝ)) +
          (M * B ^ 3 * ((44 / 5 : ℝ) * V + E)) * T := by
      simp_rw [hExpand]
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      change (M * B ^ 3 * ((44 / 5 : ℝ) * (n : ℝ) * V * (1 / (r : ℝ)))) * D + _ = _
      ring
    simp_rw [hInner]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    change _ * H + _ = _
    dsimp only [N]
    ring
  have hTag1 : (44 / 5 : ℝ) * N * D ≤ 36 * B * N := by
    calc
      _ ≤ (44 / 5 : ℝ) * N * (4 * B) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg hB₀ hN]
  have hTag2 : (P.card : ℝ) * ((44 / 5 : ℝ) * V + E) * T ≤ 18 * F := by
    have hV9 : (44 / 5 : ℝ) * V + E ≤ 9 * (V + E) := by linarith
    calc
      _ ≤ Q * (9 * (V + E)) * (2 * (w : ℝ)) :=
        mul_le_mul (mul_le_mul hP hV9 (by positivity) hQ) hT hT₀ (by positivity)
      _ = _ := by dsimp only [F]; ring
  have hTag : M * B ^ 3 * ((44 / 5 : ℝ) * N * D + (P.card : ℝ) * ((44 / 5 : ℝ) * V + E) * T) ≤
      36 * M * B ^ 4 * (N + F) := by
    have hExtra : 18 * F ≤ 36 * B * F := by nlinarith only [mul_nonneg (sub_nonneg.mpr hB) hF, hF]
    calc
      _ ≤ M * B ^ 3 * (36 * B * N + 36 * B * F) :=
        mul_le_mul_of_nonneg_left (add_le_add hTag1 (hTag2.trans hExtra)) (by positivity)
      _ = _ := by ring
  change (M * B ^ 2 * (Real.log ((n + 6 : ℕ) : ℝ) ^ 2 / 2)) *
      (4 * (n : ℝ) * V * H + Q * (4 * V + E)) +
      (∑ r ∈ P, ∑ d ∈ w.primesLE, (M * Real.log (d : ℝ) * B ^ 3) *
        (4 * ((n : ℝ) / ((r * d : ℕ) : ℝ) + 1) * ((11 / 5 : ℝ) * V) + E)) ≤ _
  rw [hDouble, show 4 * (n : ℝ) * V * H = 4 * N by dsimp [N]; ring]
  refine (add_le_add hClean hTag).trans_eq ?_
  dsimp only [N, F, B, E, Q, H, P]
  ring

private theorem right_density_in_unit_interval (n w : ℕ) :
    0 ≤ density (rightRoots n) w ∧ density (rightRoots n) w ≤ 1 := by
  have hn (p : ℕ) (hp : p ∈ w.primesLE) : 0 ≤ 1 - localMass (rightRoots n) p := by
    linarith only [(rightRoots_local n p (Nat.prime_of_mem_primesLE hp)).2]
  refine ⟨prod_nonneg hn, ?_⟩
  apply prod_le_one₀ hn
  intro p _
  unfold localMass
  exact sub_le_self _ (by positivity)

/-- Four clean anchors and squarefree right input suffice for the two
finite branches. Terms whose right-hand weight vanishes are immaterial. -/
theorem four_anchors_high_band_le {n w L : ℕ} (hwL : w < L) (hw : 1 ≤ w) (hwB : w ≤ n + 8)
    (S : Finset ℕ) (keep : ℕ → Prop) (A : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ q, 0 ≤ A q ∧ A q ≤ M)
    (hS : ∀ q ∈ S, q ≤ n ∧ Squarefree (q + 8) ∧
      ∀ p ∈ w.primesLE, 7 < p → (q : ZMod p) ∉ forbidden n p) :
    (∑ q ∈ balanced S (· + 6) L keep, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      M * (40 * ((n : ℝ) * density (rightRoots n) w * Real.log ((n + 8 : ℕ) : ℝ) ^ 4 *
          (∑ r ∈ primeBand L (n + 6) keep, 1 / (r : ℝ)) +
        ((n + 6).sqrt : ℝ) * (w : ℝ) *
          (density (rightRoots n) w + (w : ℝ) ^ 4128) * Real.log ((n + 8 : ℕ) : ℝ) ^ 4)) := by
  let S' := S.filter fun q => lambdaTwo (q + 8) ≠ 0
  let H := balanced S (· + 6) L keep
  let H' := balanced S' (· + 6) L keep
  have hSub : H' ⊆ H := by
    intro q hq
    obtain ⟨hM, hFactors⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hM).1, hFactors⟩
  have hZero (q : ℕ) (hq : q ∈ H) (hNot : q ∉ H') : lambdaTwo (q + 8) = 0 := by
    by_contra hNe
    obtain ⟨hS, hFactors⟩ := mem_filter.mp hq
    exact hNot (mem_filter.mpr ⟨mem_filter.mpr ⟨hS, hNe⟩, hFactors⟩)
  have hSum : (∑ q ∈ H, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) =
      ∑ q ∈ H', A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6) :=
    (sum_subset hSub (fun q h₁ h₂ => by simp [hZero q h₁ h₂])).symm
  have hSmall (p : ℕ) (hp : p ≤ 7) : rightRoots n p = ∅ := by
    simp [rightRoots, not_lt_of_ge hp]
  rw [hSum]
  refine (ChenHighBandFinite.weighted_high_band_le (n := n) hwL (rightRoots_local n) hSmall S' keep A
    (fun q => (hA q).1) (show 0 ≤ M * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 by positivity) hM ?_ ?_).trans ?_
  · intro q hq _
    obtain ⟨hqN, hSF, _⟩ := hS q (mem_filter.mp (hSub hq)).1
    exact mul_le_mul (hA q).2 (ChenHighBandFinite.squarefree_lambdaTwo_le_log_sq hSF
      (Nat.add_le_add_right hqN 8)) (ChenHighBandFinite.lambdaTwo_nonneg _) hM
  · intro q hq
    obtain ⟨hqS', r, v, hr, hv, hLo, hrv, _, hEq⟩ := mem_filter.mp hq
    obtain ⟨hqS, hNe⟩ := mem_filter.mp hqS'
    obtain ⟨hqN, hSF, hR⟩ := hS q hqS
    have hwr := hwL.trans_le hLo
    have hwv := hwr.trans hrv
    have hFive := ChenHighBandFinite.right_five_sifted_of_large_factors hqN hr hv hwr hwv hEq hR
    have hSize : w ^ 2 < q + 8 := by
      calc
        _ = w * w := pow_two _
        _ ≤ r * w := Nat.mul_le_mul_right _ hwr.le
        _ < r * v := Nat.mul_lt_mul_of_pos_left hwv hr.pos
        _ = q + 6 := hEq.symm
        _ ≤ q + 8 := by omega
    exact ChenHighBandFinite.high_band_cover_of_right_weight hFive hSize hSF hNe hM (hA q).2
  · exact finite_rhs_le hw hwB keep (right_density_in_unit_interval n w).1 hM

/-- The high debit fits the same moving subpower cutoff as the lower debit.
All candidate predicates and the weight are on the original right endpoint. -/
theorem high_band_uniform_little_o {α : ℝ} (hα : 0 < α) (hExp : 4129 * α < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n Y : ℕ, X ≤ n → n ≤ 2 * X → 1 ≤ Y →
      Real.log (Y : ℝ) ≤ Real.log (X : ℝ) / logLogFactor X ^ 7 →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ (S : Finset ℕ) (keep : ℕ → Prop) (A : ℕ → ℝ) (M : ℝ), 0 ≤ M →
        (∀ q, 0 ≤ A q ∧ A q ≤ M) →
        (∀ q ∈ S, q ≤ n ∧ Squarefree (q + 8) ∧
          ∀ p ∈ w.primesLE, 7 < p → (q : ZMod p) ∉ forbidden n p) →
        (∑ q ∈ balanced S (· + 6) (highCut X Y) keep, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
          M * (ε * (X : ℝ) / Real.log (X : ℝ) ^ 2) := by
  intro ε hε
  obtain ⟨C, hC, hDensity⟩ := ChenSixDensityUpper39.density_power_upper hα
  have hNumerical := high_budget_uniform_little_o hExp hC (by norm_num : (0 : ℝ) < 40) ε hε
  have hLL := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (210 : ℕ), hLL.eventually_ge_atTop 1, hNumerical]
    with X hX hLogLog hNum n Y hLo hHi hY hLogY w S keep A M hM hA hS
  let V := density (rightRoots n) w
  let H := ∑ r ∈ primeBand (highCut X Y) (n + 6) keep, 1 / (r : ℝ)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hw₀ : 1 ≤ w := Nat.le_floor (Real.one_le_rpow hx1 hα.le)
  have hwα : (w : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hPowX := Real.rpow_le_rpow_of_exponent_le hx1 (show α ≤ (1 : ℝ) by linarith)
  rw [Real.rpow_one] at hPowX
  have hwX : w ≤ X := Nat.cast_le.mp (hwα.trans hPowX)
  have hwB : w ≤ n + 8 := hwX.trans (by omega)
  have hV := right_density_in_unit_interval n w
  have hVd : V ≤ C * logLogFactor X ^ 6 / Real.log (X : ℝ) ^ 6 := by
    have hSame : density (ChenSixDensityUpper39.rootsExcept n 0 0) w = V := by
      unfold V density
      apply prod_congr rfl
      intro p hp
      have hp0 := (Nat.prime_of_mem_primesLE hp).ne_zero
      have hR : ChenSixDensityUpper39.rootsExcept n 0 0 p = rightRoots n p := by
        simp only [ChenSixDensityUpper39.rootsExcept, hp0, or_self, ite_false,
          ChenSixDensityUpper39.roots_eq_rightRoots]
      unfold localMass
      rw [hR]
    rw [← hSame]
    exact hDensity X n hX hLo hHi 0 0
  change 1 ≤ Real.log (Real.log (X : ℝ)) at hLogLog
  obtain ⟨hwL, hH⟩ := high_band_geometry (by linarith : α < 1 / 4) (by omega : 4 ≤ X) hHi hY hLogLog hLogY hwα keep
  have hControl := hNum n w hHi hw₀ hwα V H hV.1 hV.2 hVd (by dsimp [H]; positivity) hH
  exact (four_anchors_high_band_le hwL hw₀ hwB S keep A hM hA hS).trans
    (mul_le_mul_of_nonneg_left hControl hM)

/-- The actual least-factor filter can be fed to the high-band estimate on
the original candidate set. No choice of a different endpoint is needed. -/
theorem minFac_debit_le_balanced (S : Finset ℕ) (L : ℕ) (A : ℕ → ℝ) (hA : ∀ q, 0 ≤ A q) :
    (∑ q ∈ S.filter (fun q => L ≤ (q + 6).minFac), A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      ∑ q ∈ balanced S (· + 6) L (fun _ => True), A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6) := by
  let T := S.filter fun q => L ≤ (q + 6).minFac
  let T' := T.filter fun q => semiprimeDebit (q + 6) ≠ 0
  let F := fun q => A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)
  have hSum : (∑ q ∈ T, F q) = ∑ q ∈ T', F q := by
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hNot
    have hZ : semiprimeDebit (q + 6) = 0 := by
      by_contra hNZ
      exact hNot (mem_filter.mpr ⟨hq, hNZ⟩)
    simp [F, hZ]
  change (∑ q ∈ T, F q) ≤ ∑ q ∈ balanced S (· + 6) L (fun _ => True), F q
  rw [hSum]
  apply sum_le_sum_of_subset_of_nonneg _
    (fun q _ _ => mul_nonneg (mul_nonneg (hA q) (ChenHighBandFinite.lambdaTwo_nonneg _)) (semiprime_debit_nonneg _))
  intro q hq
  obtain ⟨hT, hNZ⟩ := mem_filter.mp hq
  obtain ⟨hS, hL⟩ := mem_filter.mp hT
  have hPair : (directedPrimePairs (q + 6)).Nonempty := by
    by_contra h
    exact hNZ (by simp [semiprimeDebit, not_nonempty_iff_eq_empty.mp h])
  obtain ⟨⟨a, b⟩, hPair⟩ := hPair
  obtain ⟨hP, ha, hb⟩ := mem_filter.mp hPair
  obtain ⟨hAB, ha₃, hb₃⟩ := mem_filter.mp hP
  have he : a * b = q + 6 := (Nat.mem_divisorsAntidiagonal.mp hAB).1
  have haL := hL.trans (Nat.minFac_le_of_dvd ha.two_le (he ▸ dvd_mul_right a b))
  have hbL := hL.trans (Nat.minFac_le_of_dvd hb.two_le (he ▸ dvd_mul_left b a))
  have hne : a ≠ b := by
    change a % 3 = 1 at ha₃
    change b % 3 = 2 at hb₃
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact mem_filter.mpr ⟨hS, a, b, ha, hb, haL, h, trivial, he.symm⟩
  · exact mem_filter.mpr ⟨hS, b, a, hb, ha, hbL, h, trivial, he.symm.trans (Nat.mul_comm a b)⟩

theorem high_minFac_uniform_little_o {α : ℝ} (hα : 0 < α) (hExp : 4129 * α < 1 / 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ n Y : ℕ, X ≤ n → n ≤ 2 * X → 1 ≤ Y →
      Real.log (Y : ℝ) ≤ Real.log (X : ℝ) / logLogFactor X ^ 7 →
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ (S : Finset ℕ) (A : ℕ → ℝ) (M : ℝ), 0 ≤ M →
        (∀ q, 0 ≤ A q ∧ A q ≤ M) →
        (∀ q ∈ S, q ≤ n ∧ Squarefree (q + 8) ∧
          ∀ p ∈ w.primesLE, 7 < p → (q : ZMod p) ∉ forbidden n p) →
        (∑ q ∈ S.filter (fun q => highCut X Y ≤ (q + 6).minFac),
          A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤ M * (ε * (X : ℝ) / Real.log (X : ℝ) ^ 2) := by
  intro ε hε
  filter_upwards [high_band_uniform_little_o hα hExp ε hε] with X hHigh n Y hLo hHi hY hLogY w S A M hM hA hS
  exact (minFac_debit_le_balanced S (highCut X Y) A (fun q => (hA q).1)).trans
    (hHigh n Y hLo hHi hY hLogY S (fun _ => True) A M hM hA hS)

end ChenHighBandBudget
