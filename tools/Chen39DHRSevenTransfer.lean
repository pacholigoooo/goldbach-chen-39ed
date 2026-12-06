import Chen39CofactorChenSquarefree
import Chen39CofactorCommonDensity

/-! The left Chen transfer requires roughness and squarefreeness on its
right support. It applies in particular to the support with seven total
prime factors in the two right shifts. -/

namespace Chen39DHRSevenTransfer

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open Chen39CofactorChenCore Chen39CofactorChenTransfer Chen39CofactorPrimeSieve
open ChenNearRightProductSquarefree
open scoped Classical Topology

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree

noncomputable section

/-- The right support is fixed before the target is chosen. Both right shifts
are sifted to the same high cutoff and share one prime-factor budget. -/
def combinedSevenRight (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun q =>
    Clean Z q ∧ Clean Z (q + 2) ∧ Clean Z (q + 6) ∧
    Squarefree (Chen39OneSidedSquarefree.rightProduct q) ∧
    (∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u) ∧
    Clean (powerFloor X (49 / 800)) (q + 2) ∧ Clean (powerFloor X (49 / 800)) (q + 6) ∧
    (q + 2).primeFactorsList.length + (q + 6).primeFactorsList.length ≤ 7 ∧
    (q + 2).primeFactorsList.length ≤ 5 ∧ (q + 6).primeFactorsList.length ≤ 5

/-- The numerical sieve establishes this input by bounding ordinary prime
distribution errors and evaluating the dimension-two sieve functions. -/
def SevenSupply (κ : ℝ) : Prop := RelativeRoughSupply κ hardTargets combinedSevenRight

theorem right_clean {X Z q w : ℕ} (hw : w ≤ Z) (hq : q ∈ combinedSevenRight X Z) :
    RightClean w q := by
  obtain ⟨_, h₀, h₂, h₆, _, ⟨u, _, huZ, _, hu, he⟩, _⟩ := mem_filter.mp hq
  intro r hr h7
  refine ⟨clean_mono hw h₀ r hr, clean_mono hw h₂ r hr, clean_mono hw h₆ r hr, ?_⟩
  intro hDiv
  rw [he] at hDiv
  have hPrime := Nat.prime_of_mem_primesLE hr
  rcases hPrime.dvd_mul.mp hDiv with hFive | hU
  · have h := Nat.le_of_dvd (by decide : 0 < 5) hFive
    omega
  · have hBound := (Nat.mem_primesLE.mp hr).1
    rcases (Nat.dvd_prime hu).mp hU with h | h
    · exact hPrime.ne_one h
    · omega

def squarefreeFiber (X T w : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (chenFiber X T w S).filter fun q => Squarefree (fullProduct T q)

def sevenWitnesses (X T Z w : ℕ) : Finset ℕ :=
  squarefreeFiber X T w (combinedSevenRight X Z)

set_option maxRecDepth 8192 in
/-- Transfer for any fixed clean, squarefree right support. The underlying
left result is `chen_fibers_of_relative_supply`. The loss estimate follows
the squarefree transfer of `Chen39CofactorP3HighSquarefree`. -/
theorem squarefree_transfer_for_targets {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {targets : ℕ → Finset ℕ} (hTargets : ∀ X, targets X ⊆ ChenPowerRows.window X)
    {F : ℕ → ℕ → Finset ℕ}
    (hBlock : ∀ X Z, F X Z ⊆ Ioc (scale X) (2 * scale X))
    (hClean : ∀ X Z w q, w ≤ Z → q ∈ F X Z → RightClean w q)
    (hSF : ∀ X Z q, q ∈ F X Z → Squarefree (Chen39OneSidedSquarefree.rightProduct q))
    (hSupply : RelativeRoughSupply κ targets F) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ targets X, T ∉ E →
            let G := squarefreeFiber X T w (F X Z)
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (F X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) := by
  obtain ⟨Q, c, ρ, hα, hc, hρ, hρ₁, hMain⟩ :=
    chen_fibers_of_relative_supply (targets := targets) (F := F) hκ hκ₁
      (fun X _ h => (mem_Icc.mp (mem_filter.mp (hTargets X h)).1).2)
      hBlock hClean hSupply
  obtain ⟨A, hA, hDens⟩ := eventually_density_log
  obtain ⟨v, hv, hInv⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  let α := rankAlpha Q
  have hQ : 1 ≤ Q := by
    by_contra! h
    have : Q = 0 := by omega
    norm_num [this, rankAlpha] at hα
  have hα₁ : α ≤ 1 := by
    unfold α rankAlpha
    exact (div_le_one (by positivity : 0 < (Q : ℝ)^3)).mpr
      (one_le_pow₀ (Nat.one_le_cast.mpr hQ))
  have hCut := ((tendsto_rpow_atTop hα).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  have hLog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  refine ⟨Q, c / 2, (c / 2) * v, ρ, hα, by positivity, by positivity, hρ, hρ₁, ?_⟩
  filter_upwards [hMain, Chen39CofactorChenTransfer.scale_tends.eventually hDens,
    Chen39CofactorChenSquarefree.eventually_absorb hα hA hc, hCut, hLog,
    eventually_ge_atTop (480 : ℕ)] with X hMain hDens hAbs hCut hLog hX w Z
  obtain ⟨hW₁, hW₂, E, hE, hLower⟩ := hMain
  refine ⟨hW₁, hW₂, E, hE, ?_⟩
  intro n hn hGood G
  let B := 3 * scale X
  let V := density (rightRoots n) w
  let S := chenFiber X n w (F X Z)
  have hX₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hZ : Z ≤ X := by
    unfold Z powerFloor
    simpa only [Nat.floor_natCast] using Nat.floor_mono
      ((Real.rpow_le_rpow_of_exponent_le hX₁ hκ₁).trans_eq (Real.rpow_one _))
  have hwB : w ≤ B := hW₂.trans (hZ.trans (by dsimp only [B, scale]; omega))
  have hTarget := mem_Icc.mp (mem_filter.mp (hTargets X hn)).1
  have hBad := Chen39OneSidedSquarefree.loss (by omega : 120 ≤ X) (by omega : 0 < n)
    hTarget.2 hα hα₁ hCut S (by
      intro q hq
      obtain ⟨hqF, hqN, _, hChen, hp₀, hp₂⟩ := mem_filter.mp hq
      exact ⟨hqN, hChen.1, clean_mono hW₁ hp₀, clean_mono hW₁ hp₂, hSF X Z q hqF⟩)
  have hSmall : ((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card : ℝ) ≤
      (c / 2) * (X : ℝ) * V := (hBad.trans hAbs).trans
        (mul_le_mul_of_nonneg_left (hDens n w hwB) (by positivity))
  have hPart : (G.card : ℝ) + ((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card : ℝ) =
      (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct n q))
  have hLarge : c * (X : ℝ) * V ≤ (S.card : ℝ) := hLower n hn hGood
  have hRel : (c / 2) * (X : ℝ) * V ≤ (G.card : ℝ) :=
    by linarith only [hSmall, hPart, hLarge]
  have hInv := hInv X n w (by omega) (hW₂.trans hZ) hLog
  have hAbs : (c / 2) * v * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ) := calc
    _ = ((c / 2) * (X : ℝ)) * (v / Real.log (X : ℝ)^6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hInv (by positivity)).trans hRel
  exact ⟨hRel, hAbs, by linarith only [hSmall, hPart, hLarge]⟩

theorem squarefree_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    {F : ℕ → ℕ → Finset ℕ}
    (hBlock : ∀ X Z, F X Z ⊆ Ioc (scale X) (2 * scale X))
    (hClean : ∀ X Z w q, w ≤ Z → q ∈ F X Z → RightClean w q)
    (hSF : ∀ X Z q, q ∈ F X Z → Squarefree (Chen39OneSidedSquarefree.rightProduct q))
    (hSupply : RelativeRoughSupply κ hardTargets F) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := squarefreeFiber X T w (F X Z)
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (F X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) :=
  squarefree_transfer_for_targets hκ hκ₁ (fun _ => filter_subset ..) hBlock hClean hSF hSupply

theorem squarefree_seven_transfer {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hSupply : SevenSupply κ) :
    ∃ (Q : ℕ) (c c₁ ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < c₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * scale X) Q
        let Z := powerFloor X κ
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            let G := sevenWitnesses X T Z w
            (c * (X : ℝ) * density (rightRoots T) w ≤ (G.card : ℝ)) ∧
            (c₁ * (X : ℝ) / Real.log (X : ℝ)^6 ≤ (G.card : ℝ)) ∧
            ((chenFiber X T w (combinedSevenRight X Z)).card : ℝ) / 2 ≤ (G.card : ℝ) :=
  squarefree_transfer hκ hκ₁
    (fun _ _ => filter_subset _ _) (fun _ _ _ _ => right_clean)
    (fun _ _ _ hq => (mem_filter.mp hq).2.2.2.2.1) hSupply

/-- All properties hold for the same two addends and the same true prime at
the fixed-five cofactor of the fourth right form. -/
theorem seven_witness_shape {X T Z w q : ℕ} (hq : q ∈ sevenWitnesses X T Z w) :
    let p := T - q
    p + q = T ∧ p ∈ Ioc (scale X) (2 * scale X) ∧ q ∈ Ioc (scale X) (2 * scale X) ∧
    IsChen p ∧ Clean w p ∧ Clean w (p + 2) ∧ q % 6 = 5 ∧
    (∃ u ∈ cofactorWindow X, Z < u ∧ u % 30 = 11 ∧ u.Prime ∧ q + 8 = 5 * u) ∧
    Squarefree (fullProduct T q) ∧
    Clean (powerFloor X (49 / 800)) (q + 2) ∧ Clean (powerFloor X (49 / 800)) (q + 6) ∧
    (q + 2).primeFactorsList.length + (q + 6).primeFactorsList.length ≤ 7 ∧
    (q + 2).primeFactorsList.length ≤ 5 ∧ (q + 6).primeFactorsList.length ≤ 5 := by
  obtain ⟨hqChen, hSF⟩ := mem_filter.mp hq
  obtain ⟨hqF, hqT, hp, hChen, hp₀, hp₂⟩ := mem_filter.mp hqChen
  obtain ⟨hqW, _, _, _, _, hCofactor, hHigh₂, hHigh₆, hBudget⟩ := mem_filter.mp hqF
  have hSix : q % 6 = 5 := by
    obtain ⟨u, _, _, hu, _, hqu⟩ := hCofactor
    omega
  exact ⟨Nat.sub_add_cancel hqT, hp, hqW, hChen, hp₀, hp₂, hSix, hCofactor, hSF,
    hHigh₂, hHigh₆, hBudget⟩

/-- The shared budget certifies one of these two pairs of caps in either
orientation. The assertion concerns each retained right witness. -/
theorem seven_witness_caps {X T Z w q : ℕ} (hq : q ∈ sevenWitnesses X T Z w) :
    let a := (q + 2).primeFactorsList.length
    let b := (q + 6).primeFactorsList.length
    (min a b ≤ 2 ∧ max a b ≤ 5) ∨ (min a b ≤ 3 ∧ max a b ≤ 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hTotal, hA, hB⟩ := seven_witness_shape hq
  dsimp only
  by_cases h : min (q + 2).primeFactorsList.length (q + 6).primeFactorsList.length ≤ 2
  · exact Or.inl ⟨h, max_le hA hB⟩
  · exact Or.inr ⟨by omega, by omega⟩

#print axioms squarefree_transfer
#print axioms squarefree_seven_transfer
#print axioms seven_witness_shape
#print axioms seven_witness_caps

end
end Chen39DHRSevenTransfer
