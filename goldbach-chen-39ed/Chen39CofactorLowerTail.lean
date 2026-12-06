import Chen39SmallCofactorEstimate

/-! Removal of the subpower range of composite least factors in the
    true 39ed window. The remaining lower-tail statement is explicit. -/

namespace Chen39CofactorLowerTail

open ArithmeticFunction Finset Filter Sol39Chen
open Chen39SymmetricSquareSieve Chen39SmallCofactorEstimate ChenNearRightProductSquarefree
open scoped Classical Topology
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.lambdaTwo_support from Chen39SymmetricSquareSieve
noncomputable section

def subpowerCut (X : ℕ) : ℕ := ⌊Real.exp (Real.log X / logLog X ^ 7)⌋₊

theorem eventually_subpower_cut {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ X : ℕ in atTop, 0 < subpowerCut X ∧ subpowerCut X ≤ ⌊(X : ℝ) ^ ξ⌋₊ ∧
      Real.log (subpowerCut X) ≤ Real.log X / logLog X ^ 7 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hll.eventually_ge_atTop (1 / ξ), hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with X hF hT hX
  let T := Real.log (X : ℝ)
  let F := logLog X
  change 1 ≤ T at hT
  change 1 / ξ ≤ Real.log T at hF
  have hx : (0 : ℝ) < X := zero_lt_one.trans_le (Nat.one_le_cast.mpr hX)
  have hf : 1 ≤ F := le_add_of_nonneg_right (Real.log_nonneg hT)
  have hfpos := zero_lt_one.trans_le hf
  have hF' : 1 / ξ ≤ F := hF.trans (le_add_of_nonneg_left zero_le_one)
  have h1 := (div_le_iff₀ hξ).mp (hF'.trans (le_self_pow₀ hf (by decide : 7 ≠ 0)))
  have hcut : T / F ^ 7 ≤ T * ξ := by
    apply (div_le_iff₀ (pow_pos hfpos _)).mpr
    calc
      T = T * 1 := (mul_one T).symm
      _ ≤ T * (F ^ 7 * ξ) := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hT)
      _ = _ := by ring
  have he := (Real.one_le_exp_iff.mpr (div_nonneg (zero_le_one.trans hT) (pow_nonneg hfpos.le 7)))
  have hy : 0 < subpowerCut X := Nat.le_floor (by exact_mod_cast he)
  refine ⟨hy, Nat.floor_le_floor ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr hcut).trans_eq (Real.rpow_def_of_pos hx _).symm
  · exact (Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.floor_le (Real.exp_pos _).le)).trans_eq
      (Real.log_exp _)

def rightWeight (q : ℕ) : ℝ := lambdaTwo (q + 6) * lambdaTwo (q + 8)

def largeCompositeWeight (S : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).primeFactorsList.length = 2 ∧ Y < (q + 6).minFac),
    rightWeight q

theorem failure_mass_eq {n Y : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q ≤ n ∧ ChenPrime (n - q) ∧ ChenPrime q ∧
      Squarefree (q + 6) ∧ Squarefree (q + 8)) (hfail : ¬HasRepresentation n) :
    ∑ q ∈ S, rightWeight q = smallCompositeWeight S Y + largeCompositeWeight S Y := by
  unfold smallCompositeWeight largeCompositeWeight
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hqn, hp, hc, hs, hs'⟩ := hS q hq
  by_cases htwo : (q + 6).primeFactorsList.length = 2
  · by_cases hle : (q + 6).minFac ≤ Y
    · simp only [htwo, hle, not_lt.mpr hle, and_self, and_false, ite_true, ite_false, add_zero]
      rfl
    · simp only [htwo, hle, lt_of_not_ge hle, and_self, and_false, ite_true, ite_false, zero_add]
  · have hz : rightWeight q = 0 := by
      by_contra hn
      have hpos : 0 < rightWeight q :=
        lt_of_le_of_ne (mul_nonneg (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)
          (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _)) (Ne.symm hn)
      have h6 := Chen39SymmetricSquareSieve.lambdaTwo_support hs
        (pos_of_mul_pos_left hpos (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _))
      have h8 := Chen39SymmetricSquareSieve.lambdaTwo_support hs'
        (pos_of_mul_pos_right hpos (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _))
      have hlen : 0 < (q + 6).primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr (by omega)
      have hprime : (q + 6).Prime := cardFactors_eq_one_iff_prime.mp
        (show (q + 6).primeFactorsList.length = 1 by omega)
      exact hfail ⟨n - q, mem_range.mpr (by omega), hp, by
        rw [show n - (n - q) = q by omega]
        exact ⟨hc, hprime, h8⟩⟩
    simp only [htwo, false_and, ite_false, add_zero, hz]

def remainingMass (X z n : ℕ) (β : ℝ) : ℝ :=
  let S := productSquarefreeAnchored X z n β
  (∑ q ∈ S, rightWeight q) - largeCompositeWeight S (subpowerCut X)

/-- On any failed target, the normalized remaining mass tends uniformly to zero. -/
theorem failure_remaining_small {β ξ ε : ℝ} (hβ : 0 < β) (hξ : 0 < ξ)
    (hξ' : ξ ≤ min (β / 2) (1 / 8192)) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z, ¬HasRepresentation n →
      remainingMass X z n β ≤ ε * X / Real.log X ^ 2 := by
  filter_upwards [eventually_physical_small_composites hβ hξ hξ' hε,
    eventually_subpower_cut hξ, eventually_ge_atTop (120 : ℕ)] with X h hY hX
  intro n hn hn' z hf
  have hm := h n hn hn' z (subpowerCut X) hY.1 hY.2.1 hY.2.2
  let S := productSquarefreeAnchored X z n β
  change (∑ q ∈ S, rightWeight q) - largeCompositeWeight S (subpowerCut X) ≤ _
  rw [failure_mass_eq (Y := subpowerCut X) (hfail := hf) (hS := ?_), add_sub_cancel_right]
  · exact hm
  · intro q hq
    have hq' := Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ' hq
    exact ⟨hq'.le_target, hq'.genuine.1, hq'.genuine.2, hq'.shift_squarefree⟩

def lowRemaining (X z : ℕ) (β ε : ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n => remainingMass X z n β ≤ ε * X / Real.log X ^ 2

def RemainingLowerTail (z : ℕ → ℕ) (β ε : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((lowRemaining X (z X) β ε).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_remaining_lower_tail {β ξ ε : ℝ} {z : ℕ → ℕ}
    (hβ : 0 < β) (hξ : 0 < ξ) (hξ' : ξ ≤ min (β / 2) (1 / 8192)) (hε : 0 < ε)
    (h : RemainingLowerTail z β ε) : FrozenRightBound := by
  obtain ⟨δ, C, hd, hd', hC, T, hT⟩ := h
  obtain ⟨U, hU⟩ := eventually_atTop.mp (failure_remaining_small hβ hξ hξ' hε)
  refine ⟨δ, C, hd, hd', hC, max T U, fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := lowRemaining X (z X) β ε) ?_))
    (hT X ((le_max_left ..).trans hX))
  intro n hn
  obtain ⟨hw, hm, hfail⟩ := mem_filter.mp hn
  obtain ⟨hl, hh⟩ := mem_Icc.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hm⟩,
    hU X ((le_max_right ..).trans hX) n (by omega) hh _ hfail⟩

#print axioms eventually_subpower_cut
#print axioms failure_mass_eq
#print axioms failure_remaining_small
#print axioms frozen_of_remaining_lower_tail

end
end Chen39CofactorLowerTail
