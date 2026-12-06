import Chen39CofactorP3Mertens
import Chen39SwitchedPrimeBands

/-! Upper comparison of the ordinary forward and reverse sieve bands. -/

namespace Chen39SwitchDensityRatio

open Finset Filter Chen39CofactorP4Hybrid Chen39CofactorP3Mertens
open scoped Topology

noncomputable section

/-- The primes in the common lower band cancel exactly. -/
theorem bandDensity_ratio_le_exp_sum {w Z S : ℕ}
    (hZ : 2 < Z) (hw : w < Z) (hZS : Z ≤ S) :
    bandDensity w S / bandDensity w Z ≤
      Real.exp (-(∑ p ∈ intervalPrimes Z S, 1 / (p : ℝ))) := by
  have hRatio : bandDensity w S / bandDensity w Z =
      ∏ p ∈ intervalPrimes Z S, (1 - 1 / ((p : ℝ) - 1)) := by
    calc
      _ = (bandDensity w Z / bandDensity w S)⁻¹ := (inv_div ..).symm
      _ = _ := by
        rw [bandDensity_ratio_eq_inverse_interval hZ hw hZS, ← Finset.prod_inv_distrib]
        simp only [inv_inv]
  rw [hRatio, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp₂ : (2 : ℝ) < p := by
      exact_mod_cast hZ.trans_le (mem_intervalPrimes.mp hp).2.1
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith))
  · intro p hp
    have hp₂ : (2 : ℝ) < p := by
      exact_mod_cast hZ.trans_le (mem_intervalPrimes.mp hp).2.1
    have hrec : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    calc
      _ ≤ 1 - 1 / (p : ℝ) := sub_le_sub_left hrec _
      _ = -(1 / (p : ℝ)) + 1 := by ring
      _ ≤ _ := Real.add_one_le_exp _

/-- Either endpoint may be rounded in either direction. The hypotheses
also allow enlarging the reciprocal-prime interval `[Z,S)`. -/
theorem eventually_bandDensity_ratio_le {a c ε : ℝ}
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ w Z S : ℕ, 2 < Z → w < Z → Z ≤ S →
      Z ≤ ⌈(X : ℝ) ^ a⌉₊ → ⌊(X : ℝ) ^ c⌋₊ ≤ S →
      bandDensity w S / bandDensity w Z ≤ a / c + ε := by
  have hc : 0 < c := ha.trans hac
  let hi (X : ℕ) : ℕ := ⌊(X : ℝ) ^ c⌋₊
  have hHi : Tendsto hi atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hc).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hInv : Tendsto (fun X : ℕ => 1 / (hi X : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    change Tendsto ((fun x : ℝ => x⁻¹) ∘ ((fun n : ℕ => (n : ℝ)) ∘ hi)) atTop (𝓝 0)
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hHi)
  have hModel : Tendsto (fun X : ℕ => Real.exp
      (-((∑ p ∈ Chen39SwitchedPrimeBands.band X a c, 1 / (p : ℝ)) - 1 / (hi X : ℝ))))
      atTop (𝓝 (a / c)) := by
    have h := ((Chen39SwitchedPrimeBands.reciprocal_limit ha hac.le).sub hInv).neg.rexp
    rw [sub_zero, Real.exp_neg, Real.exp_log (div_pos hc ha), inv_div] at h
    exact h
  have hClose : ∀ᶠ X : ℕ in atTop, Real.exp
      (-((∑ p ∈ Chen39SwitchedPrimeBands.band X a c, 1 / (p : ℝ)) - 1 / (hi X : ℝ))) < a / c + ε :=
    hModel.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hClose] with X hX w Z S hZ hw hZS hZa hSc
  let P := Chen39SwitchedPrimeBands.band X a c
  have hSub : P.erase (hi X) ⊆ intervalPrimes Z S := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.mp hp
    obtain ⟨hpPrime, hpLo, hpHi⟩ := Chen39SwitchedPrimeBands.mem_band.mp hp
    exact mem_intervalPrimes.mpr ⟨hpPrime, hZa.trans (Nat.ceil_le.mpr hpLo.le),
      (lt_of_le_of_ne (Nat.le_floor hpHi) hne).trans_le hSc⟩
  have hTrim : (∑ p ∈ P, 1 / (p : ℝ)) - 1 / (hi X : ℝ) ≤
      ∑ p ∈ P.erase (hi X), 1 / (p : ℝ) := by
    by_cases hm : hi X ∈ P
    · linarith only [sum_erase_add P (fun p : ℕ => 1 / (p : ℝ)) hm]
    · rw [erase_eq_of_notMem hm]
      exact sub_le_self _ (by positivity)
  have hSum : (∑ p ∈ P, 1 / (p : ℝ)) - 1 / (hi X : ℝ) ≤
      ∑ p ∈ intervalPrimes Z S, 1 / (p : ℝ) :=
    hTrim.trans (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity))
  exact ((bandDensity_ratio_le_exp_sum hZ hw hZS).trans
    (Real.exp_le_exp.mpr (neg_le_neg hSum))).trans hX.le

theorem eventually_bandDensity_le_mul {a c ε : ℝ}
    (ha : 0 < a) (hac : a < c) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ w Z S : ℕ, 2 < Z → w < Z → Z ≤ S →
      Z ≤ ⌈(X : ℝ) ^ a⌉₊ → ⌊(X : ℝ) ^ c⌋₊ ≤ S →
      bandDensity w S ≤ (a / c + ε) * bandDensity w Z := by
  filter_upwards [eventually_bandDensity_ratio_le ha hac hε] with X hX w Z S hZ hw hZS hZa hSc
  exact (div_le_iff₀ (bandDensity_pos w Z)).mp (hX w Z S hZ hw hZS hZa hSc)

#print axioms bandDensity_ratio_le_exp_sum
#print axioms eventually_bandDensity_ratio_le
#print axioms eventually_bandDensity_le_mul

end
end Chen39SwitchDensityRatio
