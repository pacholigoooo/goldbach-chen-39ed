import Chen39DoubleParityMoment
import Chen39P11QuotientOmega

/-! The two parity projections on the actual forced-five rows, keeping
the fixed support required by the genuine Chen left transfer. -/

namespace Chen39HardParityRows

open Finset Filter Chen39CofactorChenCore Chen39DoubleParityMoment Chen39P11QuotientOmega
open Chen39TrueChenShiftTransfer ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment
open ChenAllResidueRows (stripFive)
open scoped Classical
noncomputable section

def exactRight (X Z : ℕ) : Finset ℕ :=
  (cappedP11Rights 47 127 X Z).filter (fun q => (q + 6).Prime ∧ (stripFive (q + 8)).Prime)

def profile (X n Z : ℕ) : RowMoments :=
  moments (roughFiber X n Z (cappedP11Rights 47 127 X Z))
    (fun _ => 1) (fun q => q + 6) (fun q => stripFive (q + 8))

theorem profile_mass_eq (X n Z : ℕ) :
    (profile X n Z).mass = ((roughFiber X n Z (cappedP11Rights 47 127 X Z)).card : ℝ) := by
  simp [profile, moments]

private theorem quotient_gt_one (q : ℕ) : 1 < stripFive (q + 8) := by
  unfold stripFive
  split <;> omega

theorem profile_identity (X n Z : ℕ) :
    let P := profile X n Z
    4 * P.primeMass = P.mass - P.firstSign - P.secondSign + P.mixedSign - 4 * P.oddDebit :=
  moment_identity _ _ _ _ (fun q _ => by omega) (fun q _ => quotient_gt_one q)

theorem profile_prime_mass_eq (X n Z : ℕ) :
    (profile X n Z).primeMass = ((roughFiber X n Z (exactRight X Z)).card : ℝ) := by
  rw [profile, prime_mass_eq_filter_card]
  congr 2
  ext q
  simp only [roughFiber, exactRight, mem_filter]
  tauto

def keptTargets (η Δ : ℝ) (targets : ℕ → Finset ℕ) (X : ℕ) : Finset ℕ :=
  (targets X).filter fun n =>
    let P := profile X n (powerFloor X η)
    Δ * P.mass / 8 ≤ P.primeMass

theorem missing_targets_card_le {η a b c d Δ m B : ℝ} (targets : ℕ → Finset ℕ) (X : ℕ)
    (hSlack : Δ = 1 - a - b - c - 4 * d) (hΔ : 0 < Δ) (hm : 0 < m)
    (hMass : ∀ n ∈ targets X, m ≤ (profile X n (powerFloor X η)).mass)
    (hMoment : (∑ n ∈ targets X, excessEnergy (profile X n (powerFloor X η)) a b c d) ≤ B) :
    (((targets X) \ keptTargets η Δ targets X).card : ℝ) ≤ 16 * B / (Δ * m) ^ 2 := by
  have hEq : (targets X) \ keptTargets η Δ targets X =
      (targets X).filter fun n =>
        (profile X n (powerFloor X η)).primeMass < Δ * (profile X n (powerFloor X η)).mass / 8 := by
    ext n
    simp only [keptTargets, Finset.mem_sdiff, mem_filter, not_and, not_le]
    tauto
  rw [hEq]
  exact exceptional_rows_le (targets X) (fun n => profile X n (powerFloor X η)) hSlack hΔ hm
    hMass (fun n _ => profile_identity X n _) hMoment

theorem exact_supply_on_kept_targets {η Δ : ℝ} {targets : ℕ → Finset ℕ} (hΔ : 0 < Δ)
    (hSupply : RelativeRoughSupply η targets (cappedP11Rights 47 127)) :
    RelativeRoughSupply η (keptTargets η Δ targets) exactRight := by
  obtain ⟨c, hc, hSupply⟩ := hSupply
  refine ⟨(Δ / 8) * c, by positivity, ?_⟩
  filter_upwards [hSupply] with X hX
  intro n hn Z
  obtain ⟨hnT, hMargin⟩ := mem_filter.mp hn
  calc
    _ = (Δ / 8) * (c * (X : ℝ) * density (rightRoots n) Z) := by ring
    _ ≤ (Δ / 8) * (profile X n Z).mass := by
      rw [profile_mass_eq]
      exact mul_le_mul_of_nonneg_left (hX n hnT) (by positivity)
    _ = Δ * (profile X n Z).mass / 8 := by ring
    _ ≤ (profile X n Z).primeMass := hMargin
    _ = _ := profile_prime_mass_eq X n Z

theorem exact_right_subset_shift (X Z : ℕ) : exactRight X Z ⊆ shiftRights 11 X Z :=
  (filter_subset ..).trans (capped_rights_subset ..)

/-- Once the relative mass is supplied, the existing left transfer returns
the same p for n and n+6, with all three required Chen endpoints. -/
theorem same_q_frozen_witness {X n Z w q : ℕ}
    (hq : q ∈ chenFiber X n w (exactRight X Z)) :
    let p := n - q
    p + q = n ∧ p + (q + 6) = n + 6 ∧ IsChen p ∧ IsChen q ∧ IsChen (q + 6) := by
  obtain ⟨hRight, _, _, _, _, _⟩ := mem_filter.mp hq
  obtain ⟨hBase, h6, hg⟩ := mem_filter.mp hRight
  have hMod : q % 150 = 47 := (mem_filter.mp hBase).2.1
  obtain ⟨hSum, _, _, hp, hqChen, _, _, _, hFive, _, _⟩ :=
    same_q_membership (chen_fiber_mono (exact_right_subset_shift X Z) hq)
  have h5 := hFive.mpr hMod
  let g := stripFive (q + 8)
  have hEq : q + 8 = 5 * g := by
    dsimp [g, stripFive]
    rw [ite_eq_left h5]
    omega
  have hLen : (q + 8).primeFactorsList.length = 2 := by
    rw [hEq]
    have hg' : g.Prime := hg
    have hL := (Nat.perm_primeFactorsList_mul (a := 5) (b := g) (by decide) hg'.ne_zero).length_eq
    simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
      Nat.primeFactorsList_prime hg', List.cons_append, List.nil_append, List.length_cons,
      List.length_nil] using hL
  exact ⟨hSum, by omega, hp, hqChen, h6, by simpa only [show q + 6 + 2 = q + 8 by omega] using hLen.le⟩

#print axioms profile_identity
#print axioms missing_targets_card_le
#print axioms exact_supply_on_kept_targets
#print axioms same_q_frozen_witness

end
end Chen39HardParityRows
