import Chen39FareyDetector

namespace Chen39FareyRootLift

open Finset OAI.LargePrimeGaps Chen39FareyDetector Chen39FareyGrid Chen39FareyRows
open scoped Classical
noncomputable section

private theorem root_congr {d a b : ℕ} (h : a ≡ b [MOD d]) :
    d∣a*(a+2) ↔ d∣b*(b+2) := by
  have hh := h.mul (h.add_right 2)
  exact ⟨fun ha => Nat.modEq_zero_iff_dvd.mp (hh.symm.trans ha.modEq_zero_nat),
         fun hb => Nat.modEq_zero_iff_dvd.mp (hh.trans hb.modEq_zero_nat)⟩

private theorem reduce_root {h e u : ℕ} (hh : 0<h) (hu : u∈roots (h*e)) :
    u%h ∈ roots h := by
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (Nat.mod_lt _ hh),(root_congr (Nat.mod_modEq u h)).mpr
    ((dvd_mul_right h e).trans (mem_filter.mp hu).2)⟩

theorem uniform_fiber {h e : ℕ} (hh : 0<h) (he : 0<e) (hc : h.Coprime e)
    {a : ℕ} (ha : a∈roots h) :
    ((roots (h*e)).filter (fun u : ℕ => u%h=a)).card = (roots e).card := by
  have halt := mem_range.mp (mem_filter.mp ha).1
  have haroot := (mem_filter.mp ha).2
  apply card_bij (fun u _ => u%e)
  · intro u hu
    have hde := (dvd_mul_left e h).trans (mem_filter.mp (mem_filter.mp hu).1).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),
      (root_congr (Nat.mod_modEq u e)).mpr hde⟩
  · intro u hu v hv heq
    have hmod : u ≡ v [MOD h*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm,heq⟩
    exact hmod.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp (mem_filter.mp hu).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1)
  · intro v hv
    let z := Nat.chineseRemainder hc a v
    have hzroot : h*e ∣ (z:ℕ)*((z:ℕ)+2) :=
      hc.mul_dvd_of_dvd_of_dvd ((root_congr z.prop.1).mpr haroot)
        ((root_congr z.prop.2).mpr (mem_filter.mp hv).2)
    have hza : (z:ℕ)%h=a := (show (z:ℕ)%h=a%h from z.prop.1).trans (Nat.mod_eq_of_lt halt)
    have hzv : (z:ℕ)%e=v := (show (z:ℕ)%e=v%e from z.prop.2).trans (Nat.mod_eq_of_lt
      (mem_range.mp (mem_filter.mp hv).1))
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hc a v hh.ne' he.ne'),hzroot⟩,hza⟩,hzv⟩

theorem sum_reduced {h e : ℕ} (hh : 0<h) (he : 0<e) (hc : h.Coprime e) (f : ℕ→ℂ) :
    (∑ u ∈ roots (h*e),f (u%h)) = ((roots e).card:ℂ)*∑ a ∈ roots h,f a := by
  have hmaps : ∀ u∈roots (h*e), u%h∈roots h := fun _ hu => reduce_root hh hu
  rw [← sum_fiberwise_of_maps_to hmaps,mul_sum]
  apply sum_congr rfl
  intro a ha
  have H : (∑ u ∈ (roots (h*e)).filter (fun u : ℕ => u%h=a), f (u%h)) =
      ∑ _u ∈ (roots (h*e)).filter (fun u : ℕ => u%h=a), f a :=
    sum_congr rfl (fun _ hu => congrArg f (mem_filter.mp hu).2)
  rw [H,sum_const,nsmul_eq_mul,uniform_fiber hh he hc ha]

private theorem phase_periodic (r : ℚ) (u : ℕ) :
    bvExp ((u:ℝ)*(r:ℝ)) = bvExp (((u%r.den:ℕ):ℝ)*(r:ℝ)) := by
  have hd : (r.den:ℝ)≠0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hnum : (r.den:ℝ)*(r:ℝ)=(r.num:ℝ) := by rw [Rat.cast_def]; field_simp
  have hsplit : ((u%r.den:ℕ):ℝ)+(r.den:ℝ)*((u/r.den:ℕ):ℝ)=(u:ℝ) := by
    exact_mod_cast Nat.mod_add_div u r.den
  have heq : (u:ℝ)*(r:ℝ) = ((u%r.den:ℕ):ℝ)*(r:ℝ) + ((((u/r.den:ℕ):ℤ)*r.num:ℤ):ℝ) := by
    simp only [Int.cast_mul,Int.cast_natCast]
    rw [←hnum]
    linear_combination (r:ℝ)*hsplit.symm
  rw [heq,bvExp_add,bvExp_int,mul_one]

/-- All numerator dependence factors into the explicit Fourier sum of the
roots modulo the reduced denominator. Every lift has the same multiplicity. -/
theorem grouped_factor (D : ℕ) (w : ℕ→ℂ) (r : ℚ)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    grouped D w r = (∑ u ∈ roots r.den,bvExp ((u:ℝ)*(r:ℝ)))*
      ∑ d ∈ moduli D r, (w d/(d:ℂ))*((roots (d/r.den)).card:ℂ) := by
  unfold grouped coefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  by_cases hz : w d=0
  · simp [hz]
  obtain ⟨hdi,hgrid⟩ := mem_filter.mp hd
  have hd₀ : 0<d := (mem_Icc.mp hdi).1
  have hdiv := (grid_spec hgrid).2.2
  have heq := Nat.mul_div_cancel' hdiv
  have he : 0<d/r.den := Nat.div_pos (Nat.le_of_dvd hd₀ hdiv) r.den_pos
  have hc : r.den.Coprime (d/r.den) :=
    Nat.coprime_of_squarefree_mul (heq.symm ▸ hsf d hdi hz)
  have H := sum_reduced r.den_pos he hc (fun a : ℕ => bvExp ((a:ℝ)*(r:ℝ)))
  rw [heq] at H
  have hp := sum_congr (s₁:=roots d) rfl (fun u _ => phase_periodic r u)
  rw [hp,H]
  ring

#print axioms uniform_fiber
#print axioms grouped_factor

end
end Chen39FareyRootLift
