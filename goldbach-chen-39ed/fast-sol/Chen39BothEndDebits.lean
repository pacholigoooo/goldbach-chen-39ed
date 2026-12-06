import ChenHighBandBudget
import Chen39SmallCofactorEstimate

namespace Chen39BothEndDebits

open Finset Filter ArithmeticFunction ChenSquareSample.RoughModel
open ChenModThreeSemiprime ChenHighBandAsymptotic ChenSquareTailLittleO
open scoped Classical

open private ChenHighBandFinite.lambdaTwo_nonneg ChenHighBandFinite.sum_union_le_of_nonneg
  from ChenHighBandFinite

private theorem lambda_two_eq (t : ℕ) :
    ChenForcedFiveLambdaTwo.lambdaTwo t = Chen39SymmetricSquareSieve.lambdaTwo t := by
  unfold ChenForcedFiveLambdaTwo.lambdaTwo Chen39SymmetricSquareSieve.lambdaTwo
  rw [Nat.sum_divisorsAntidiagonal (fun a b => vonMangoldt a * vonMangoldt b)]

private theorem lambda_two_eq_debit {t : ℕ} (h3 : t % 3 = 2) (hSF : Squarefree t)
    (hLen : t.primeFactorsList.length = 2) :
    Chen39SymmetricSquareSieve.lambdaTwo t = semiprimeDebit t := by
  have hNot : ¬ t.Prime := by
    intro h
    simp only [Nat.primeFactorsList_prime h, List.length_cons, List.length_nil, Nat.zero_add] at hLen
    omega
  rw [← lambda_two_eq, lambdaTwo_eq_prime_add_semiprime h3 hSF]
  simp only [primeLogSquare, ite_eq_right hNot, zero_add, semiprimeDebit]

private theorem four_roots_avoided {X n q w : ℕ}
    (h : Chen39SmallCofactorCandidates.CandidateData X n q w) :
    ∀ p ∈ w.primesLE, (q : ZMod p) ∉ forbidden n p := by
  intro p hp hBad
  obtain ⟨hp₀, hp₂, hq₀, hq₂⟩ := h.anchor_clean
  simp only [forbidden, mem_insert, mem_singleton] at hBad
  rcases hBad with he | he | he | he
  · exact hq₀ p hp ((ZMod.natCast_eq_zero_iff q p).mp he)
  · exact hq₂ p hp ((ZMod.natCast_eq_zero_iff (q + 2) p).mp (by push_cast; linear_combination he))
  · exact hp₀ p hp ((ZMod.natCast_eq_zero_iff (n - q) p).mp (by
      rw [Nat.cast_sub h.le_target]; linear_combination -he))
  · exact hp₂ p hp ((ZMod.natCast_eq_zero_iff (n - q + 2) p).mp (by
      rw [Nat.cast_add, Nat.cast_sub h.le_target]; linear_combination -he))

/-- Both ends on exactly the physical candidates and exact right weights
used by the small-cofactor module. The bound is uniform in the target and in Y. -/
theorem eventually_physical_both_ends {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hξ : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z Y : ℕ, 0 < Y →
      Y ≤ ⌊(X : ℝ) ^ α⌋₊ → Real.log (Y : ℝ) ≤ Real.log (X : ℝ) / logLogFactor X ^ 7 →
      let S := ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β
      (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
          ((q + 6).minFac ≤ Y ∨ highCut X Y ≤ (q + 6).minFac)),
        Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)) ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  filter_upwards [Chen39SmallCofactorEstimate.eventually_physical_small_composites hβ hα hξ (half_pos hε),
    ChenHighBandBudget.high_minFac_uniform_little_o hα hExp (ε / 2) (half_pos hε),
    eventually_ge_atTop (120 : ℕ)] with X hLow hHigh hX n hNX hN z Y hY hYw hYlog
  let w := ⌊(X : ℝ) ^ α⌋₊
  let S := ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β
  let T := S.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ (q + 6).minFac ≤ Y
  let H := S.filter fun q => (q + 6).primeFactorsList.length = 2 ∧ highCut X Y ≤ (q + 6).minFac
  let F := fun q => Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)
  let G := fun q => ChenForcedFiveLambdaTwo.lambdaTwo (q + 8) * semiprimeDebit (q + 6)
  let cap := ε / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2
  have hData (q : ℕ) (hq : q ∈ S) : Chen39SmallCofactorCandidates.CandidateData X n q w :=
    Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ hq
  have hF (q : ℕ) : 0 ≤ F q := by
    dsimp only [F]
    rw [← lambda_two_eq, ← lambda_two_eq]
    exact mul_nonneg (ChenHighBandFinite.lambdaTwo_nonneg _) (ChenHighBandFinite.lambdaTwo_nonneg _)
  have hG (q : ℕ) : 0 ≤ G q :=
    mul_nonneg (ChenHighBandFinite.lambdaTwo_nonneg _) (semiprime_debit_nonneg _)
  have hTerm (q : ℕ) (hq : q ∈ H) : F q = G q := by
    obtain ⟨hqS, hLen, _⟩ := mem_filter.mp hq
    have h := hData q hqS
    have hMod := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)
    rw [h.mod_six] at hMod
    have hq₃ : q % 3 = 2 := hMod.symm
    dsimp only [F, G]
    rw [lambda_two_eq_debit (by omega : (q + 6) % 3 = 2) h.shift_squarefree.1 hLen, ← lambda_two_eq, mul_comm]
  have hLiteHi : (∑ q ∈ S.filter (fun q => highCut X Y ≤ (q + 6).minFac), G q) ≤ cap := by
    have h := hHigh n Y hNX hN hY hYlog S (fun _ => 1) 1 (by norm_num)
      (fun _ => ⟨by norm_num, le_rfl⟩) (fun q hq =>
        ⟨(hData q hq).le_target, (hData q hq).shift_squarefree.2,
          fun p hp _ => four_roots_avoided (hData q hq) p hp⟩)
    simpa only [one_mul] using h
  have hSmall : (∑ q ∈ T, F q) ≤ cap := hLow n hNX hN z Y hY hYw hYlog
  have hLarge : (∑ q ∈ H, F q) ≤ cap := by
    rw [sum_congr rfl hTerm]
    apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => hG q)) hLiteHi
    intro q hq
    obtain ⟨hqS, _, hCut⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqS, hCut⟩
  have hUnion : S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
      ((q + 6).minFac ≤ Y ∨ highCut X Y ≤ (q + 6).minFac)) = T ∪ H := by
    ext q
    simp only [T, H, mem_filter, mem_union]
    tauto
  change (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
    ((q + 6).minFac ≤ Y ∨ highCut X Y ≤ (q + 6).minFac)), F q) ≤
      ε * (X : ℝ) / Real.log (X : ℝ) ^ 2
  rw [hUnion]
  calc
    _ ≤ (∑ q ∈ T, F q) + ∑ q ∈ H, F q := ChenHighBandFinite.sum_union_le_of_nonneg hF
    _ ≤ cap + cap := add_le_add hSmall hLarge
    _ = _ := by dsimp only [cap]; ring

theorem eventually_physical_both_ends_log_cut {β α ε : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hξ : α ≤ min (β / 2) (1 / 8192)) (hExp : 4129 * α < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z Y : ℕ, 0 < Y →
      Real.log (Y : ℝ) ≤ Real.log (X : ℝ) / logLogFactor X ^ 7 →
      let S := ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β
      (∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧
          ((q + 6).minFac ≤ Y ∨ highCut X Y ≤ (q + 6).minFac)),
        Chen39SymmetricSquareSieve.lambdaTwo (q + 6) * Chen39SymmetricSquareSieve.lambdaTwo (q + 8)) ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by
  have hLL := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_physical_both_ends hβ hα hξ hExp hε, eventually_ge_atTop (2 : ℕ),
    hLL.eventually_ge_atTop (1 / α)] with X hEnds hX hLarge n hNX hHi z Y hY hCut
  let ℓ := Real.log (X : ℝ)
  let G := logLogFactor X
  change 1 / α ≤ Real.log ℓ at hLarge
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have hG₁ : 1 ≤ G := by dsimp [G, logLogFactor, ℓ]; linarith only [hLarge, one_div_pos.mpr hα]
  have hG : 1 / α ≤ G := by dsimp [G, logLogFactor, ℓ]; linarith only [hLarge]
  have hG7 : G ≤ G ^ 7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hG₁ (show (1 : ℕ) ≤ 7 by decide)
  have hSize : Real.log (Y : ℝ) ≤ α * ℓ := by
    calc
      _ ≤ ℓ / G ^ 7 := hCut
      _ ≤ ℓ / (1 / α) := div_le_div_of_nonneg_left hℓ (one_div_pos.mpr hα) (hG.trans hG7)
      _ = _ := by simp [div_eq_mul_inv, mul_comm]
  have hYw : Y ≤ ⌊(X : ℝ) ^ α⌋₊ := by
    apply Nat.le_floor
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr hY) (Real.rpow_pos_of_pos hx _)).mp
    rwa [Real.log_rpow hx]
  exact hEnds n hNX hHi z Y hY hYw hCut

end Chen39BothEndDebits
