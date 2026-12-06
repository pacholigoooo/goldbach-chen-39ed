import Chen39HardCentralScale

namespace Chen39TrimmedCentral

open Finset Filter ArithmeticFunction Chen39MiddleCofactor Chen39CofactorLowerTail Chen39SmallCofactorEstimate
open Chen39HardCentralScale Chen39HardPrimeWeight ChenNearRightProductSquarefree ChenHighBandAsymptotic
open scoped Classical

open private ChenSquareTailLittleO.eventually_log_pow_le_rpow from ChenSquareTailLittleO
open private Chen39BothEndDebits.lambda_two_eq from Chen39BothEndDebits

noncomputable def withoutFive (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => ¬ 5 ∣ q + 6

noncomputable def fiveMass (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => 5 ∣ q + 6), rightWeight q

noncomputable def centralWithoutFive (X z n : ℕ) (β : ℝ) : ℝ :=
  let S := withoutFive (productSquarefreeAnchored X z n β)
  let Y := subpowerCut X
  (∑ q ∈ S, rightWeight q) - middleWeight S Y (highCut X Y)

theorem minFac_six_eq_five {q : ℕ} (hMod : q % 6 = 5) (hFive : 5 ∣ q + 6) :
    (q + 6).minFac = 5 := by
  let r := (q + 6).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hDvd : r ∣ q + 6 := Nat.minFac_dvd _
  have hSmall : r ≤ 5 := Nat.minFac_le_of_dvd (by decide) hFive
  have hr₂ : 2 ≤ r := hr.two_le
  have hc : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hc with h | h | h | h
  · have hh := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hDvd)
    omega
  · have hh := Nat.dvd_iff_mod_eq_zero.mp (h ▸ hDvd)
    omega
  · have hFour : (4 : ℕ).Prime := h ▸ hr
    norm_num at hFour
  · exact h

theorem eventually_subpower_cut_ge_five : ∀ᶠ X : ℕ in atTop, 5 ≤ subpowerCut X := by
  let A := Real.log (5 : ℝ)
  have hA : 0 < A := Real.log_pos (by norm_num)
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLL := Real.tendsto_log_atTop.comp hLog
  have hGrowth := ChenSquareTailLittleO.eventually_log_pow_le_rpow hLog 7 (by norm_num : (0 : ℝ) < 1)
    (show 0 < (1 / A) / (2 : ℝ) ^ 7 by positivity)
  filter_upwards [hLL.eventually_ge_atTop 1, hGrowth] with X hLogLog hPow
  let L := Real.log (X : ℝ)
  let G := logLog X
  change 1 ≤ Real.log L at hLogLog
  change Real.log L ^ 7 ≤ (1 / A) / (2 : ℝ) ^ 7 * L ^ (1 : ℝ) at hPow
  rw [Real.rpow_one] at hPow
  have hG₀ : 0 < G := by dsimp only [G, logLog]; linarith only [hLogLog]
  have hG₂ : G ≤ 2 * Real.log L := by dsimp only [G, logLog]; linarith only [hLogLog]
  have hBound : G ^ 7 ≤ L / A := by
    calc
      _ ≤ (2 * Real.log L) ^ 7 := pow_le_pow_left₀ hG₀.le hG₂ _
      _ = (2 : ℝ) ^ 7 * Real.log L ^ 7 := mul_pow ..
      _ ≤ (2 : ℝ) ^ 7 * ((1 / A) / (2 : ℝ) ^ 7 * L) :=
        mul_le_mul_of_nonneg_left hPow (by norm_num)
      _ = _ := by ring
  have hCut : A ≤ L / G ^ 7 := by
    apply (le_div_iff₀ (pow_pos hG₀ _)).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hBound
  apply Nat.le_floor
  change (5 : ℝ) ≤ Real.exp (L / G ^ 7)
  simpa only [A, Real.exp_log (by norm_num : (0 : ℝ) < 5)] using (Real.exp_le_exp.mpr hCut)

private theorem middleWeight_withoutFive_eq (S : Finset ℕ) {Y U : ℕ} (hY : 5 ≤ Y)
    (hS : ∀ q ∈ S, q % 6 = 5) : middleWeight (withoutFive S) Y U = middleWeight S Y U := by
  unfold middleWeight
  apply sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [withoutFive, mem_filter]
  constructor
  · rintro ⟨⟨hq, _⟩, hLen, hLo, hHi⟩
    exact ⟨hq, hLen, hLo, hHi⟩
  · rintro ⟨hq, hLen, hLo, hHi⟩
    refine ⟨⟨hq, fun hFive => ?_⟩, hLen, hLo, hHi⟩
    rw [minFac_six_eq_five (hS q hq) hFive] at hLo
    exact (not_lt_of_ge hY) hLo

private theorem hardPrimeWeight_withoutFive_eq (S : Finset ℕ) :
    hardPrimeWeight (withoutFive S) = hardPrimeWeight S := by
  unfold hardPrimeWeight
  apply sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [withoutFive, mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hq, hPrime⟩
    exact ⟨⟨hq, fun hD => by rcases hPrime.eq_one_or_self_of_dvd 5 hD with h | h <;> omega⟩, hPrime⟩

/-- All terms with a factor five in the sixth form can be removed exactly.
The middle band is unchanged because each such term has least factor five. -/
theorem centralRemainder_eq_fiveMass_add_withoutFive {X z n : ℕ} {β α : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hξ : α ≤ min (β / 2) (1 / 8192)) (hY : 5 ≤ subpowerCut X) :
    centralRemainder X z n β = fiveMass (productSquarefreeAnchored X z n β) + centralWithoutFive X z n β := by
  let S := productSquarefreeAnchored X z n β
  let Y := subpowerCut X
  let U := highCut X Y
  have hMod (q : ℕ) (hq : q ∈ S) := (Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ hq).mod_six
  have hSplit :
      (∑ q ∈ S, rightWeight q) = fiveMass S + ∑ q ∈ withoutFive S, rightWeight q := by
    unfold fiveMass withoutFive
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    by_cases hf : 5 ∣ q + 6 <;> simp [hf]
  change (∑ q ∈ S, rightWeight q) - middleWeight S Y U =
    fiveMass S + ((∑ q ∈ withoutFive S, rightWeight q) - middleWeight (withoutFive S) Y U)
  rw [hSplit, middleWeight_withoutFive_eq S hY hMod, add_sub_assoc]

theorem centralWithoutFive_eq_prime_add_ends {X z n : ℕ} {β α : ℝ}
    (hX : 120 ≤ X) (hβ : 0 < β) (hξ : α ≤ min (β / 2) (1 / 8192)) :
    let S := productSquarefreeAnchored X z n β
    let Y := subpowerCut X
    centralWithoutFive X z n β = hardPrimeWeight S + endWeight (withoutFive S) Y (highCut X Y) := by
  intro S Y
  have hs (q : ℕ) (hq : q ∈ withoutFive S) :=
    (Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ (mem_filter.mp hq).1).shift_squarefree.1
  change (∑ q ∈ withoutFive S, rightWeight q) - middleWeight (withoutFive S) Y (highCut X Y) = _
  rw [mass_eq_prime_add_composite (withoutFive S) Y hs, split_composite, ← add_assoc,
    add_sub_cancel_right, hardPrimeWeight_withoutFive_eq]

def hardSuccesses (S : Finset ℕ) : Finset ℕ :=
  (S.filter (fun q => (q + 6).Prime)).filter (fun q => ((q + 8) / 5).Prime)

private theorem lambdaTwo_prime {t : ℕ} (ht : t.Prime) :
    Chen39SymmetricSquareSieve.lambdaTwo t = Real.log (t : ℝ) ^ 2 := by
  unfold Chen39SymmetricSquareSieve.lambdaTwo
  rw [ht.divisors, sum_insert (by simpa only [mem_singleton] using ht.ne_one.symm), sum_singleton,
    Nat.div_one, Nat.div_self ht.pos, vonMangoldt_apply_one, vonMangoldt_apply_prime ht]
  simp [pow_two]

/-- The retained prime weight on the hard targets is carried by the same
right summand and its two prime shifts after removal of the forced five. -/
theorem hardPrimeWeight_eq_log_cofactor {X n w : ℕ}
    (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Chen39SmallCofactorCandidates.CandidateData X n q w) :
    hardPrimeWeight S =
      ∑ q ∈ hardSuccesses S,
        2 * Real.log 5 * Real.log ((q + 6 : ℕ) : ℝ) ^ 2 * Real.log (((q + 8) / 5 : ℕ) : ℝ) := by
  unfold hardPrimeWeight hardSuccesses
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hqS, hPrime⟩ := mem_filter.mp hq
  have h := hS q hqS
  have hFiveMem : 5 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  have hNoFive : ¬ 5 ∣ q + 6 := by
    intro hDiv
    rcases hPrime.eq_one_or_self_of_dvd 5 hDiv with hh | hh <;> omega
  obtain ⟨hp, hp₂, hq₀, hq₂⟩ := h.anchor_clean
  have hFive : 5 ∣ q + 8 := ChenForcedFiveLambdaTwo.forced_five_of_clean_neighbours
    (Nat.sub_add_cancel h.le_target) hn (hp 5 hFiveMem) (hp₂ 5 hFiveMem)
    (hq₀ 5 hFiveMem) (hq₂ 5 hFiveMem) hNoFive
  have hq₂' : 2 < q := by have := h.mod_six; omega
  have hSF := h.shift_squarefree.2
  rw [lambdaTwo_prime hPrime, ← Chen39BothEndDebits.lambda_two_eq (q + 8),
    ChenForcedFiveLambdaTwo.lambdaTwo_right_of_forced_five hq₂' hFive hSF]
  by_cases hU : ((q + 8) / 5).Prime
  · rw [ite_eq_left hU, vonMangoldt_apply_prime hU]
    ring
  · have hSFU := hSF.squarefree_of_dvd (Nat.div_dvd_of_dvd hFive)
    have hZero : vonMangoldt ((q + 8) / 5) = 0 := by
      by_contra hNZ
      exact hU (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hSFU, vonMangoldt_ne_zero_iff.mp hNZ⟩)
    simp [hU, hZero]

#print axioms centralRemainder_eq_fiveMass_add_withoutFive
#print axioms centralWithoutFive_eq_prime_add_ends
#print axioms hardPrimeWeight_eq_log_cofactor

end Chen39TrimmedCentral
