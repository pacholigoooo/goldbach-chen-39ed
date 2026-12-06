import Conjectures.Goldbach.RoughFifthMass

namespace Chen39SwitchedPrimeBands

open Finset Filter GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open scoped Topology
noncomputable section

def band (X : ℕ) (a b : ℝ) := primesUpTo ⌊(X:ℝ)^b⌋₊ \ primesUpTo ⌊(X:ℝ)^a⌋₊

theorem mem_band {X p : ℕ} {a b : ℝ} : p ∈ band X a b ↔ p.Prime ∧ (X:ℝ)^a < p ∧ (p:ℝ) ≤ (X:ℝ)^b := by
  have hx (z : ℝ) : p ∈ primesUpTo ⌊(X:ℝ)^z⌋₊ ↔ p.Prime ∧ (p:ℝ) ≤ (X:ℝ)^z :=
    mem_primesUpTo.trans (and_congr_right' (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) z)))
  change p ∈ (primesUpTo ⌊(X:ℝ)^b⌋₊ \ primesUpTo ⌊(X:ℝ)^a⌋₊ : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,hx b,hx a]
  constructor
  · rintro ⟨⟨hp,hh⟩,hn⟩
    exact ⟨hp,lt_of_not_ge (fun h => hn ⟨hp,h⟩),hh⟩
  · rintro ⟨hp,hl,hh⟩
    exact ⟨⟨hp,hh⟩,fun h => hl.not_ge h.2⟩

private def prefixError (x : ℝ) := primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)

private theorem prefix_error_tends : Tendsto prefixError atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := mertensSecond
  have hsmall : Tendsto (fun x : ℝ => C/Real.log x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_log_atTop)
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa only [prefixError,Real.norm_eq_abs] using h x hx

/-- Prime reciprocal mass on a real-power box with the literal floor at each end. -/
theorem reciprocal_limit {a b : ℝ} (ha : 0<a) (hab : a ≤ b) :
    Tendsto (fun X : ℕ => ∑ p ∈ band X a b,1/(p:ℝ)) atTop (𝓝 (Real.log (b/a))) := by
  have hb := ha.trans_le hab
  let cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA := prefix_error_tends.comp ((tendsto_rpow_atTop ha).comp cast)
  have hB := prefix_error_tends.comp ((tendsto_rpow_atTop hb).comp cast)
  have h := (tendsto_const_nhds (x:=Real.log (b/a))).add (hB.sub hA)
  rw [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
  have hX : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hlX := Real.log_pos hX
  have hlo : ⌊(X:ℝ)^a⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le hab)
  have hs : primesUpTo ⌊(X:ℝ)^a⌋₊ ⊆ primesUpTo ⌊(X:ℝ)^b⌋₊ := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hp₁,hp₂.trans hlo⟩
  have he := sum_sdiff hs (f:=fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ band X a b,1/(p:ℝ)) + primeReciprocalSum ⌊(X:ℝ)^a⌋₊ = primeReciprocalSum ⌊(X:ℝ)^b⌋₊ at he
  have hlogs : Real.log (Real.log ((X:ℝ)^b))-Real.log (Real.log ((X:ℝ)^a))=Real.log (b/a) := by
    rw [Real.log_rpow (zero_lt_one.trans hX),Real.log_rpow (zero_lt_one.trans hX),
      Real.log_mul hb.ne' hlX.ne',Real.log_mul ha.ne' hlX.ne',Real.log_div hb.ne' ha.ne']
    ring
  change Real.log (b/a) + (prefixError ((X:ℝ)^b)-prefixError ((X:ℝ)^a)) = _
  unfold prefixError
  linarith only [he,hlogs]

theorem reciprocal_rectangle_limit {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c) (hcd : c≤d) :
    Tendsto (fun X : ℕ => ∑ p ∈ band X a b, ∑ r ∈ band X c d,1/((p:ℝ)*r)) atTop
      (𝓝 (Real.log (b/a)*Real.log (d/c))) := by
  apply ((reciprocal_limit ha hab).mul (reciprocal_limit hc hcd)).congr
  intro X
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  exact sum_congr rfl (fun r _ => by rw [one_div_mul_one_div])

#print axioms reciprocal_limit
#print axioms reciprocal_rectangle_limit

end
end Chen39SwitchedPrimeBands
