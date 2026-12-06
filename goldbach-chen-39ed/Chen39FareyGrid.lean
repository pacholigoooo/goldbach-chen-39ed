import Conjectures.Goldbach.RoughFifthMass

namespace Chen39FareyGrid

open Finset OAI.LargePrimeGaps
open scoped Classical
noncomputable section

def grid (d : ℕ) : Finset ℚ := (range d).image (fun j : ℕ => (j:ℚ)/d)

def allFrequencies (D : ℕ) : Finset ℚ := (Icc 1 D).biUnion grid

def moduli (D : ℕ) (r : ℚ) := (Icc 1 D).filter fun d => r∈grid d

theorem grid_spec {d : ℕ} {r : ℚ} (hr : r∈grid d) : 0≤r ∧ r<1 ∧ r.den∣d := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  have hjd := mem_range.mp hj
  have hd : 0<d := by omega
  refine ⟨by positivity,(div_lt_one (Nat.cast_pos.mpr hd)).mpr (Nat.cast_lt.mpr hjd),?_⟩
  have h := Rat.den_dvd (j:ℤ) (d:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at h
  exact_mod_cast h

theorem frequency_spec {D : ℕ} {r : ℚ} (hr : r∈allFrequencies D) : 0≤r ∧ r<1 ∧ r.den≤D := by
  obtain ⟨d,hd,hrd⟩ := mem_biUnion.mp hr
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  obtain ⟨hr₁,hr₂,hm⟩ := grid_spec hrd
  exact ⟨hr₁,hr₂,(Nat.le_of_dvd (by omega) hm).trans h₂⟩

private theorem zmod_phase (d j q u n : ℕ) [NeZero d] :
    bvExp (((q:ℝ)+u-n)*(((j:ℚ)/d:ℚ):ℝ)) =
      ZMod.stdAddChar ((j:ZMod d)*((q:ZMod d)+(u:ZMod d)-(n:ZMod d))) := by
  have he : (j:ZMod d)*((q:ZMod d)+(u:ZMod d)-(n:ZMod d)) =
      (((j:ℤ)*((q:ℤ)+u-n):ℤ):ZMod d) := by push_cast; rfl
  rw [he,ZMod.stdAddChar_coe]
  unfold bvExp
  congr 1
  push_cast
  ring

/-- On a single modulus, the reduced rational frequencies in its grid
give the indicator of the actual congruence before any averaging. -/
theorem row_orthogonality {d : ℕ} (hd : 0<d) (q u n : ℕ) :
    (∑ r ∈ grid d,bvExp (((q:ℝ)+u-n)*(r:ℝ))) =
      if (q+u) ≡ n [MOD d] then (d:ℂ) else 0 := by
  let : NeZero d := ⟨hd.ne'⟩
  have hinj : Set.InjOn (fun j : ℕ => (j:ℚ)/d) (↑(range d) : Set ℕ) := by
    intro i hi j hj he
    exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hd.ne' : (d:ℚ)≠0)).mp he
  let A := (q:ZMod d)+(u:ZMod d)-(n:ZMod d)
  have hA : A=0 ↔ (q+u) ≡ n [MOD d] := by
    unfold A
    rw [sub_eq_zero,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  have hsum := AddChar.sum_mulShift A (ZMod.isPrimitive_stdAddChar d)
  rw [ZMod.card d] at hsum
  have hsum' : (∑ j : ZMod d, ZMod.stdAddChar (j*A)) =
      if (q+u) ≡ n [MOD d] then (d:ℂ) else 0 := by
    split
    next h => simpa only [hA.mpr h,ite_true] using hsum
    next h =>
      have hn : A≠0 := fun e => h (hA.mp e)
      simpa only [hn,ite_false,Nat.cast_zero] using hsum
  have hchar : (∑ j ∈ range d, ZMod.stdAddChar ((j:ZMod d)*A)) =
      (∑ j : ZMod d, ZMod.stdAddChar (j*A)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ZMod.stdAddChar ((j:ZMod d)*A))]
    have eqv := (ZMod.finEquiv d).toEquiv.sum_comp (fun j : ZMod d => ZMod.stdAddChar (j*A))
    cases d with
    | zero => omega
    | succ d =>
      convert eqv using 1
      apply sum_congr rfl
      intro j _
      congr 2
      exact Fin.cast_val_eq_self j
  calc _ = ∑ j ∈ range d,bvExp (((q:ℝ)+u-n)*(((j:ℚ)/d:ℚ):ℝ)) := by
        unfold grid
        rw [sum_image hinj]
    _ = ∑ j ∈ range d, ZMod.stdAddChar ((j:ZMod d)*A) :=
      sum_congr rfl (fun j _ => zmod_phase d j q u n)
    _ = _ := hchar.trans hsum'

#print axioms row_orthogonality

end
end Chen39FareyGrid
