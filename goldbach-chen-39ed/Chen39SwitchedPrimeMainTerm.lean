import Chen39SwitchedPrimePhysical
import Chen39SwitchedPrimeGridValues

namespace Chen39SwitchedPrimeMainTerm

open Finset Filter Chen39SwitchedPrimePhysical Chen39SwitchedPrimeTriangle
open Chen39SwitchedPrimeGridCertificate Chen39SwitchedPrimeGridValues
open Chen39TripleBVStockChange (fullStock)
open scoped Classical Topology
noncomputable section

def bounds (a J : ℝ) (X : ℕ) : Prop :=
  let Z := ⌈(X:ℝ)^a⌉₊
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  fullStock X Z Y ≤ (J/24)*(X:ℝ)/Real.log X ∧ primeQInventory X Z Y ≤ (J/24)*(X:ℝ)/Real.log X

private theorem of_grid {A B S : ℕ} {a J : ℝ} (hA : 0<A) (hAB : A≤B) (hB : 3≤B)
    (hS : 0<S) (hcut : (A:ℝ)<(3*B:ℕ)*a) (hnum : ((run B S (B-A+1)).2:ℝ)/S < J) :
    ∀ᶠ X : ℕ in atTop, bounds a J X := by
  let R := ((run B S (B-A+1)).2:ℝ)/S
  let δ := (J-R)/96
  have hδ : 0 < δ := div_pos (sub_pos.mpr hnum) (by norm_num)
  have hgrid := grid_certificate hA hAB hB hS
  have hc : (∑ ij ∈ cells A B,(bin (3*B) ij).coefficient)/2+δ+δ ≤ J/24 := by
    change 12*_ ≤ R at hgrid
    change R<J at hnum
    dsimp only [δ]
    linarith only [hgrid,hnum.le]
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0 < δ/12 by positivity)
  filter_upwards [actual_inventory_upper hA hB hcut hδ,hsmall,eventually_ge_atTop (2:ℕ)]
    with X hstock hlog hx
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hl := Real.log_pos hx₁
  have hx₀ : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have hlog' : Real.log (X:ℝ) ≤ δ/12*(X:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hl.le,
      abs_of_nonneg hx₀] using hlog
  have hh : 12 ≤ δ*(X:ℝ)/Real.log X := (le_div_iff₀ hl).mpr (by nlinarith only [hlog'])
  let Z := ⌈(X:ℝ)^a⌉₊
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  have hboth : fullStock X Z Y + 12 ≤ J/24*(X:ℝ)/Real.log X := by
    calc _ ≤ _ := add_le_add hstock hh
      _ = ((∑ ij ∈ cells A B,(bin (3*B) ij).coefficient)/2+δ+δ)*(X:ℝ)/Real.log X := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X)) hl.le
  exact ⟨(le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 12)).trans hboth,
    (prime_q_inventory_le X Z Y).trans hboth⟩

/-- The integer threshold used by the physical reverse sieve. Both product
windows and the half weight on repeated high primes are part of the result. -/
theorem at_one_eleventh : ∀ᶠ X : ℕ in atTop, bounds (1/11) (548263/1000000) X := by
  apply of_grid (A:=2999) (B:=11000) (S:=1000000000000) (by decide) (by decide)
    (by decide) (by decide) (by norm_num)
  change ((run 11000 1000000000000 8002).2:ℝ)/1000000000000 < _
  rw [grid_at_one_eleventh]
  norm_num

/-- The threshold used for the five- and six-mark estimates. -/
theorem at_point091 : ∀ᶠ X : ℕ in atTop, bounds (91/1000) (547661/1000000) X := by
  apply of_grid (A:=3002) (B:=11000) (S:=1000000000000) (by decide) (by decide)
    (by decide) (by decide) (by norm_num)
  change ((run 11000 1000000000000 7999).2:ℝ)/1000000000000 < _
  rw [grid_at_point091]
  norm_num

#print axioms at_one_eleventh
#print axioms at_point091

end
end Chen39SwitchedPrimeMainTerm
