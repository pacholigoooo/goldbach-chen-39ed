import Chen39PhysicalPrimeAP
import Chen39ActualSecondMoment

namespace Chen39PhysicalMomentAP

open Finset Filter Chen39PhysicalPrimeAP Chen39ActualSecondMoment Chen39PhysicalLogMoment
open Chen39ScaledPrimeBands Chen39SemiprimeInventory Chen39MobiusLogMoments
open scoped Topology Classical
noncomputable section

def actual (W u X : ℕ) (a b : ℝ) : Finset (ℕ×ℕ) :=
  (smaller X a b ×ˢ X.primesLE).filter fun z => lo X<z.1*z.2 ∧ z.1*z.2≤hi X ∧ z.1*z.2≡u [MOD W]

private def residueUnit {W u : ℕ} (hu : u.Coprime W) (r : ℕ) : (ZMod W)ˣ :=
  if hr : r.Coprime W then (ZMod.unitOfCoprime r hr)⁻¹*ZMod.unitOfCoprime u hu else 1

private def residue {W u : ℕ} (hu : u.Coprime W) (r : ℕ) : ℕ := (residueUnit hu r : ZMod W).val

private theorem congruence {W u r s : ℕ} [NeZero W] (hu : u.Coprime W) (hr : r.Coprime W) :
    s ≡ residue hu r [MOD W] ↔ r*s ≡ u [MOD W] := by
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,
    residue,ZMod.natCast_zmod_val,residueUnit,dite_eq_left hr]
  let R := ZMod.unitOfCoprime r hr
  let U := ZMod.unitOfCoprime u hu
  change ((s:ZMod W)=((R⁻¹*U : (ZMod W)ˣ):ZMod W)) ↔ (R:ZMod W)*(s:ZMod W)=(U:ZMod W)
  constructor
  · intro h
    rw [h,Units.val_mul,←mul_assoc,Units.mul_inv,one_mul]
  · intro h
    rw [Units.val_mul,←h,←mul_assoc,Units.inv_mul,one_mul]

private theorem is_weightedAP {W u : ℕ} [NeZero W] (hu : u.Coprime W) {a b : ℝ} (ha : 0<a) :
    ∀ᶠ X : ℕ in atTop,
      (∑ z∈actual W u X a b,weight z)=weightedAP W (residue hu) X a b := by
  have hp := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp.eventually_ge_atTop W,eventually_ge_atTop (120:ℕ)] with X hbig hX
  unfold weightedAP actual
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hpr,hra,_⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
    (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hr
  have hrW : W<r := Nat.cast_lt.mp (hbig.trans_lt hra)
  have hcop : r.Coprime W := hpr.coprime_iff_not_dvd.mpr (fun hd =>
    hrW.not_ge (Nat.le_of_dvd (NeZero.pos W) hd))
  have hrow : row W (residue hu r) X r =
      X.primesLE.filter (fun s => lo X<r*s ∧ r*s≤hi X ∧ r*s≡u [MOD W]) := by
    ext s
    rw [mem_row hpr.pos,mem_filter,Nat.mem_primesLE,congruence hu hcop]
    constructor
    · rintro ⟨hs,hc,hl,hU⟩
      have hsX := (Nat.le_mul_of_pos_left s hpr.pos).trans
        (hU.trans (show hi X≤X by unfold hi; omega))
      exact ⟨⟨hsX,hs⟩,hl,hU,hc⟩
    · rintro ⟨⟨_,hs⟩,hl,hU,hc⟩
      exact ⟨hs,hc,hl,hU⟩
  rw [hrow,mul_sum,sum_filter]
  apply sum_congr rfl
  intro s _
  split <;> simp_all [weight]

theorem physical_weight_mod {W u : ℕ} [NeZero W] (hu : u.Coprime W)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) :
    Tendsto (fun X : ℕ => (∑ z∈actual W u X a b,weight z)/((X:ℝ)*Real.log X))
      atTop (𝓝 (((b-a)/24)/(W.totient:ℝ))) := by
  have h := weighted_limit W (residue hu) (fun r => ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩)
    ha hab hb
  have hW : (W.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos W)).ne'
  apply (h.div_const (W.totient:ℝ)).congr'
  filter_upwards [is_weightedAP hu (b:=b) ha] with X hX
  rw [hX]
  field_simp

/-- The second divisor moment for the actual semiprime products in a
prescribed reduced class, with the physical integer endpoints of 39ed. -/
theorem physical_second_mod {W u : ℕ} [NeZero W] (hu : u.Coprime W)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1/2) :
    Tendsto (fun X : ℕ => (∑ z∈actual W u X a b,moment 2 (z.1*z.2))*Real.log X/X)
      atTop (𝓝 (((b-a)/12)/(W.totient:ℝ))) := by
  have hsub (X : ℕ) : actual W u X a b ⊆ stock X a b := by
    intro z hz
    obtain ⟨hbox,hl,hh,_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hbox,hl,hh⟩
  convert second_moment_of_weight hb _ hsub (physical_weight_mod hu ha hab
    (show b<1 by linarith)) using 1
  ring_nf

#print axioms physical_weight_mod
#print axioms physical_second_mod

end
end Chen39PhysicalMomentAP
