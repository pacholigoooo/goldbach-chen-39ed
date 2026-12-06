import Chen39SemiprimeWeight
import Batteries.Tactic.OpenPrivate

namespace Chen39SemiprimeLowerWeight

open Finset Filter Chen39SwitchedPrimeInterval Chen39SemiprimeWeight
open private Chen39SemiprimeWeight.fiber from Chen39SemiprimeWeight
open scoped Topology Classical
noncomputable section

theorem factor_weight_lower {σ ε : ℝ} (hσ : 0<σ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0<m → (X:ℝ)^σ ≤ (X:ℝ)/m →
      (1/24-ε)*(X:ℝ)/m ≤ ∑ s ∈ lastPrimes X m, Real.log (s:ℝ) := by
  let δ := min (ε/4) (1/48)
  have hδ : 0<δ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hδ₁ : δ≤ε/4 := min_le_left _ _
  have hδ₂ : δ≤1/48 := min_le_right _ _
  have hpos : 0≤1-δ := by linarith only [hδ₂]
  have hg := Real.tendsto_log_atTop.comp
    ((tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [last_prime_in_physical_interval hσ hδ,eventually_ge_atTop (480:ℕ),
    hg.eventually_ge_atTop (Real.log 2/δ)] with X hP hx hX m hm hy
  let y := (X:ℝ)/m
  have hx₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have hy₀ : 0<y := div_pos hx₀ hm₀
  have hyL : Real.log 2 ≤ Real.log y * δ := by
    apply (div_le_iff₀ hδ).mp
    exact hX.trans (Real.log_le_log (Real.rpow_pos_of_pos hx₀ σ) hy)
  have hpi := (abs_le.mp (hP m hm hy)).1
  rw [← card_lastPrimes] at hpi
  change -δ≤((lastPrimes X m).card:ℝ)*Real.log y/y-1/24 at hpi
  have hcount := (le_div_iff₀ hy₀).mp (show 1/24-δ ≤ ((lastPrimes X m).card:ℝ)*Real.log y/y
    by linarith only [hpi])
  have hterm (s : ℕ) (hs : s∈ lastPrimes X m) : (1-δ)*Real.log y ≤ Real.log (s:ℝ) := by
    obtain ⟨hsp,hsL,_⟩ := (mem_lastPrimes hm).mp hs
    have hXhalf : (X:ℝ) ≤ 2*(lower X:ℝ) := by
      exact_mod_cast (show X≤2*lower X by unfold lower; omega)
    have hsm : (lower X:ℝ)<(s:ℝ)*m := by exact_mod_cast hsL
    have harg : y≤2*(s:ℝ) := (div_le_iff₀ hm₀).mpr (by nlinarith only [hXhalf,hsm])
    have hlog := Real.log_le_log hy₀ harg
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hsp.pos).ne'] at hlog
    nlinarith only [hyL,hlog]
  have hcoef : 1/24-ε ≤ (1-δ)*(1/24-δ) := by
    nlinarith only [hδ₁,sq_nonneg δ,hε.le]
  calc (1/24-ε)*(X:ℝ)/m = (1/24-ε)*y := by dsimp [y]; ring
    _ ≤ ((1-δ)*(1/24-δ))*y := mul_le_mul_of_nonneg_right hcoef hy₀.le
    _ = (1-δ)*((1/24-δ)*y) := mul_assoc _ _ _
    _ ≤ (1-δ)*(((lastPrimes X m).card:ℝ)*Real.log y) :=
      mul_le_mul_of_nonneg_left hcount hpos
    _ = ∑ _s ∈ lastPrimes X m, (1-δ)*Real.log y := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum hterm

theorem sum_second_log_lower {c ε : ℝ} (hc : c<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ R : Finset ℕ, (∀ m ∈ R, 0<m ∧ (m:ℝ)≤(X:ℝ)^c) →
      ((1/24-ε)*(X:ℝ))*(∑ m ∈ R,1/(m:ℝ)) ≤
        ∑ z ∈ pairsFrom X R, Real.log (z.2:ℝ) := by
  have hσ : 0<1-c := by linarith
  filter_upwards [factor_weight_lower hσ hε,eventually_ge_atTop (1:ℕ)] with X h hx R hR
  have hx₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold pairsFrom
  rw [sum_filter,sum_product,mul_sum]
  apply sum_le_sum
  intro m hm
  obtain ⟨hm₁,hmU⟩ := hR m hm
  have hy : (X:ℝ)^(1-c) ≤ (X:ℝ)/m := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hm₁)).mpr
    calc _ ≤ (X:ℝ)^(1-c)*(X:ℝ)^c := mul_le_mul_of_nonneg_left hmU (Real.rpow_nonneg hx₀.le _)
      _ = _ := by rw [← Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]
  change _≤ ∑ s ∈ X.primesLE, if lower X < m*s ∧ m*s≤upper X then Real.log (s:ℝ) else 0
  rw [← sum_filter,Chen39SemiprimeWeight.fiber hm₁,mul_one_div]
  exact h m hm₁ hy

#print axioms sum_second_log_lower

end
end Chen39SemiprimeLowerWeight
