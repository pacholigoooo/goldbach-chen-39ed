import Chen39SwitchedPrimeBands

namespace Chen39ScaledPrimeBands

open Finset Filter GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open private Chen39SwitchedPrimeBands.prefixError Chen39SwitchedPrimeBands.prefix_error_tends
  from Chen39SwitchedPrimeBands
open scoped Topology Classical
noncomputable section

def between (l u : ℝ) : Finset ℕ := primesUpTo ⌊u⌋₊ \ primesUpTo ⌊l⌋₊

theorem mem_between {p : ℕ} {l u : ℝ} (hl : 0≤l) (hu : 0≤u) :
    p ∈ between l u ↔ p.Prime ∧ l < p ∧ (p:ℝ) ≤ u := by
  have he (v : ℝ) (hv : 0≤v) : p ∈ primesUpTo ⌊v⌋₊ ↔ p.Prime ∧ (p:ℝ)≤v :=
    mem_primesUpTo.trans (and_congr_right' (Nat.le_floor_iff hv))
  unfold between
  rw [Finset.mem_sdiff,he u hu,he l hl]
  constructor
  · rintro ⟨⟨hp,hU⟩,hn⟩
    exact ⟨hp,lt_of_not_ge (fun h => hn ⟨hp,h⟩),hU⟩
  · rintro ⟨hp,hL,hU⟩
    exact ⟨⟨hp,hU⟩,fun h => hL.not_ge h.2⟩

private theorem scaled_tends {c a : ℝ} (hc : 0<c) (ha : 0<a) :
    Tendsto (fun X : ℕ => c*(X:ℝ)^a) atTop atTop := by
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h.eventually_ge_atTop (b/c)] with X hX
  change b/c ≤ (X:ℝ)^a at hX
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp hX

private theorem centered_loglog {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    Tendsto (fun X : ℕ => Real.log (Real.log (c*(X:ℝ)^a))-Real.log (Real.log X))
      atTop (𝓝 (Real.log a)) := by
  let hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hinv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hL
  have h := ((tendsto_const_nhds (x:=Real.log c)).mul hinv).add (tendsto_const_nhds (x:=a))
  rw [mul_zero,zero_add] at h
  have hh := (Real.continuousAt_log ha.ne').tendsto.comp h
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),(scaled_tends hc ha).eventually_gt_atTop 1] with X hX hy
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hx₀ := zero_lt_one.trans hx
  have hl := (Real.log_pos hx).ne'
  change Real.log (Real.log c*(Real.log (X:ℝ))⁻¹+a) = _
  rw [← Real.log_div (Real.log_pos hy).ne' hl]
  congr 1
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hx₀ a).ne',Real.log_rpow hx₀]
  field_simp

private theorem scaled_limit_of_order {a b c d : ℝ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (horder : ∀ᶠ X : ℕ in atTop, c*(X:ℝ)^a≤d*(X:ℝ)^b) :
    Tendsto (fun X : ℕ => ∑ p ∈ between (c*(X:ℝ)^a) (d*(X:ℝ)^b),1/(p:ℝ)) atTop
      (𝓝 (Real.log (b/a))) := by
  have hA := Chen39SwitchedPrimeBands.prefix_error_tends.comp (scaled_tends hc ha)
  have hB := Chen39SwitchedPrimeBands.prefix_error_tends.comp (scaled_tends hd hb)
  have h := ((centered_loglog hb hd).sub (centered_loglog ha hc)).add (hB.sub hA)
  rw [sub_zero,add_zero,← Real.log_div hb.ne' ha.ne'] at h
  apply h.congr'
  filter_upwards [horder] with X hX
  let l := c*(X:ℝ)^a
  let u := d*(X:ℝ)^b
  have hlu : l ≤ u := hX
  have hsub : primesUpTo ⌊l⌋₊ ⊆ primesUpTo ⌊u⌋₊ := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨h₁,h₂.trans (Nat.floor_mono hlu)⟩
  have hsum := sum_sdiff hsub (f:=fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ between l u,1/(p:ℝ))+primeReciprocalSum ⌊l⌋₊=primeReciprocalSum ⌊u⌋₊ at hsum
  change (Real.log (Real.log u)-Real.log (Real.log (X:ℝ)))-(Real.log (Real.log l)-Real.log (Real.log (X:ℝ)))+
    (Chen39SwitchedPrimeBands.prefixError u-Chen39SwitchedPrimeBands.prefixError l)=_
  unfold Chen39SwitchedPrimeBands.prefixError
  linarith only [hsum]

/-- The constants at the two physical endpoints may differ. -/
theorem scaled_limit {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c) (hcd : c≤d) :
    Tendsto (fun X : ℕ => ∑ p ∈ between (c*(X:ℝ)^a) (d*(X:ℝ)^b),1/(p:ℝ)) atTop
      (𝓝 (Real.log (b/a))) := by
  refine scaled_limit_of_order ha (ha.trans_le hab) hc (hc.trans_le hcd) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  exact mul_le_mul hcd (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) hab)
    (Real.rpow_nonneg (Nat.cast_nonneg X) a) (hc.trans_le hcd).le

/-- A strict gap between the exponents absorbs arbitrary positive constants
at the ends, including a contraction of the upper endpoint. -/
theorem scaled_limit_strict {a b c d : ℝ} (ha : 0<a) (hab : a<b) (hc : 0<c) (hd : 0<d) :
    Tendsto (fun X : ℕ => ∑ p ∈ between (c*(X:ℝ)^a) (d*(X:ℝ)^b),1/(p:ℝ)) atTop
      (𝓝 (Real.log (b/a))) := by
  refine scaled_limit_of_order ha (ha.trans hab) hc hd ?_
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),hg.eventually_ge_atTop (c/d)] with X hx hX
  have hx₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  change c/d ≤ (X:ℝ)^(b-a) at hX
  have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hX) (Real.rpow_nonneg hx₀.le a)
  calc _ ≤ ((X:ℝ)^(b-a)*d)*(X:ℝ)^a := H
    _ = d*((X:ℝ)^(b-a)*(X:ℝ)^a) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀,sub_add_cancel]

#print axioms scaled_limit
#print axioms scaled_limit_strict

end
end Chen39ScaledPrimeBands
