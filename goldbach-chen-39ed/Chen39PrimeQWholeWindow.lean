import Chen39DHRSevenTransfer
import Chen39TrueChenShiftTransfer
import Chen39PrimeQTwoCompanions

namespace Chen39PrimeQWholeWindow

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open ChenSquareSample.RoughModel QuantRowsToJoint39Assembly
open QuantRowsToJoint39FourMoment hiding rightWheel
open QuantRowsToJoint39Auxiliary (RightClean)
open Chen39CofactorChenCore Chen39DHRSevenTransfer ChenNearRightProductSquarefree
open Chen39TrueChenShiftTransfer (rightClass rightWheel right_wheel_spec)
open ChenAllResidueRows (stripFive)
open scoped Classical Topology
noncomputable section

/-- All large primes test the very same affine root on both five branches. -/
theorem divisor_strip {k r : ℕ} (hr : r.Prime) (hbig : 7<r) : r ∣ stripFive k ↔ r ∣ k := by
  by_cases h : 5 ∣ k
  · rw [stripFive,ite_eq_left h]
    have he : 5*(k/5)=k := Nat.mul_div_cancel' h
    constructor
    · exact fun hd => he ▸ (dvd_mul_of_dvd_right hd 5)
    · intro hd
      rw [← he] at hd
      rcases hr.dvd_mul.mp hd with h₅ | hq
      · have := Nat.le_of_dvd (by decide : 0<5) h₅
        omega
      · exact hq
  · simp [stripFive,h]

theorem wheel_and_shift_unit (n : ℕ) :
    (rightWheel n).Coprime 1050 ∧ (rightWheel n+6).Coprime 1050 := by
  dsimp [rightWheel]
  split <;> split <;> decide

theorem all_target_rows {n q : ℕ} (hn : n%6=4) (hqn : q≤n) (hq : q%1050=rightWheel n) :
    (q%150=47 ∨ q%150=11) ∧ q%6=5 ∧
    (n-q)%5≠0 ∧ (n-q+2)%5≠0 ∧ (n-q)%7≠0 ∧ (n-q+2)%7≠0 ∧
    (n-q)%6=5 ∧ (n-q+2)%6=1 ∧
    (5 ∣ q+8 ↔ n%5=1 ∨ n%5=4) ∧ ¬25∣q+8 := by
  obtain ⟨_,ha,_,_,_,_,hn₇,hn₂₇⟩ := right_wheel_spec n
  have hv : q%150=rightClass n := by
    rw [← Nat.mod_mod_of_dvd q (by decide : 150 ∣ 1050),hq,ha]
  have h7 : q%7=rightWheel n%7 := by rw [← Nat.mod_mod_of_dvd q (by decide : 7 ∣ 1050),hq]
  have hc : q%150=47 ∨ q%150=11 := by unfold rightClass at hv; split at hv <;> simp [hv]
  obtain ⟨h6,h5,h25⟩ := Chen39TrueChenShiftTransfer.row_five_arithmetic hc
  obtain ⟨hl5,hl2⟩ := Chen39TrueChenShiftTransfer.left_avoids_five hqn hv
  refine ⟨hc,h6,hl5,hl2,by omega,by omega,by omega,by omega,?_,h25⟩
  rw [h5,hv]
  unfold rightClass
  split <;> simp_all

structure RightData (K X Z q : ℕ) (α γ : ℝ) (extra : ℕ → ℕ → Prop) : Prop where
  window : q ∈ Chen39PrimeQTwoCompanions.primeWindow X
  wheel : q%150=47 ∨ q%150=11
  prime : q.Prime
  cleanQ : Clean Z q
  cleanV : Clean Z (q+2)
  cleanT : Clean Z (q+6)
  cleanU : Clean Z (stripFive (q+8))
  highT : Clean (powerFloor X α) (q+6)
  highV : Clean (powerFloor X γ) (q+2)
  highU : Clean (powerFloor X γ) (stripFive (q+8))
  squarefree : Squarefree (Chen39OneSidedSquarefree.rightProduct q)
  tFactors : (q+6).primeFactorsList.length≤2
  vFactors : (q+2).primeFactorsList.length≤K
  uFactors : (stripFive (q+8)).primeFactorsList.length≤K
  residual : extra X q

def rights (K : ℕ) (α γ : ℝ) (extra : ℕ → ℕ → Prop) (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2*scale X)).filter (fun q => RightData K X Z q α γ extra)

private theorem right_clean {K X Z w q : ℕ} {α γ : ℝ} {extra : ℕ → ℕ → Prop}
    (hw : w ≤ Z) (h : q ∈ rights K α γ extra X Z) : RightClean w q := by
  have d := (mem_filter.mp h).2
  intro r hr h7
  refine ⟨clean_mono hw d.cleanQ r hr,clean_mono hw d.cleanV r hr,clean_mono hw d.cleanT r hr,?_⟩
  intro hd
  exact clean_mono hw d.cleanU r hr ((divisor_strip (Nat.mem_primesLE.mp hr).2 h7).mpr hd)

/-- The lower bound may be proved on the single chosen CRT row for each n.
The right support used in the left Chen transfer is fixed before n is chosen. -/
def RowSupply (κ : ℝ) (K : ℕ) (α γ : ℝ) (extra : ℕ → ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X,
    let Z := powerFloor X κ
    c*(X:ℝ)*density (rightRoots n) Z ≤
      (((roughFiber X n Z (rights K α γ extra X Z)).filter (fun q => q%1050=rightWheel n)).card:ℝ)

theorem relative_supply {K : ℕ} {κ α γ : ℝ} {extra : ℕ → ℕ → Prop} (h : RowSupply κ K α γ extra) :
    RelativeRoughSupply κ ChenPowerRows.window (rights K α γ extra) := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c,hc,hh.mono ?_⟩
  intro X hX n hn
  exact (hX n hn).trans (Nat.cast_le.mpr (card_le_card (filter_subset ..)))

theorem whole_window_transfer {K : ℕ} {κ α γ : ℝ} {extra : ℕ → ℕ → Prop}
    (hκ : 0<κ) (hκ₁ : κ≤1) (h : RowSupply κ K α γ extra) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, n ∉ E →
          let Z := powerFloor X κ
          let w := smallCut (3*scale X) Q
          let S := squarefreeFiber X n w (rights K α γ extra X Z)
          c*(X:ℝ)/Real.log X^6 ≤ (S.card:ℝ) ∧
          ∀ q ∈ S, (n-q)+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
            RightData K X Z q α γ extra := by
  obtain ⟨Q,_,c,ρ,_,_,hc,hρ,hρ₁,hh⟩ := squarefree_transfer_for_targets hκ hκ₁
    (targets:=ChenPowerRows.window) (fun _ => Subset.rfl)
    (F:=rights K α γ extra) (fun _ _ => filter_subset ..) (fun _ _ _ _ => right_clean)
    (fun _ _ _ hq => (mem_filter.mp hq).2.squarefree) (relative_supply h)
  refine ⟨Q,c,ρ,hc,hρ,hρ₁,hh.mono ?_⟩
  intro X hX
  obtain ⟨_,_,E,hE,hN⟩ := hX
  refine ⟨E,hE,?_⟩
  intro n hn hGood Z w S
  refine ⟨(hN n hn hGood).2.1,?_⟩
  intro q hq
  obtain ⟨hbase,hsf⟩ := mem_filter.mp hq
  obtain ⟨hr,hqn,_,hp,_,_⟩ := mem_filter.mp hbase
  exact ⟨Nat.sub_add_cancel hqn,hp,hsf,(mem_filter.mp hr).2⟩

#print axioms wheel_and_shift_unit
#print axioms all_target_rows
#print axioms whole_window_transfer

end
end Chen39PrimeQWholeWindow
