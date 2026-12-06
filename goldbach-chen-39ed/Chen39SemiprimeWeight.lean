import Chen39SwitchedPrimeInterval

namespace Chen39SemiprimeWeight

open Finset Filter Chen39SwitchedPrimeInterval
open scoped Classical Topology
noncomputable section

def pairsFrom (X : ℕ) (R : Finset ℕ) : Finset (ℕ × ℕ) :=
  (R ×ˢ X.primesLE).filter fun z => lower X < z.1*z.2 ∧ z.1*z.2 ≤ upper X

theorem factor_weight_upper {σ ε : ℝ} (hσ : 0<σ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0<m → (X:ℝ)^σ ≤ (X:ℝ)/m →
      ∑ s ∈ lastPrimes X m, Real.log (s:ℝ) ≤ (1/24+ε)*(X:ℝ)/m := by
  filter_upwards [last_prime_in_physical_interval hσ hε,eventually_ge_atTop (1:ℕ)]
    with X h hx m hm hy
  have hx₀ : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hpi := (abs_le.mp (h m hm hy)).2
  rw [← card_lastPrimes] at hpi
  have hu : upper X ≤ X := by unfold upper; omega
  have hbound (s : ℕ) (hs : s ∈ lastPrimes X m) :
      Real.log (s:ℝ) ≤ Real.log ((X:ℝ)/m) := by
    obtain ⟨hp,_,hprod⟩ := (mem_lastPrimes hm).mp hs
    apply Real.log_le_log (Nat.cast_pos.mpr hp.pos)
    apply (le_div_iff₀ hm₀).mpr
    exact_mod_cast hprod.trans hu
  calc _ ≤ ∑ _s ∈ lastPrimes X m, Real.log ((X:ℝ)/m) := sum_le_sum hbound
    _ = ((lastPrimes X m).card:ℝ)*Real.log ((X:ℝ)/m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (1/24+ε)*((X:ℝ)/m) := (div_le_iff₀ (div_pos hx₀ hm₀)).mp (by linarith only [hpi])
    _ = _ := by ring

private theorem fiber {X m : ℕ} (hm : 0<m) :
    X.primesLE.filter (fun s => lower X < m*s ∧ m*s≤upper X) = lastPrimes X m := by
  ext s
  rw [mem_filter,Nat.mem_primesLE,mem_lastPrimes hm,mul_comm m s]
  have hu : upper X ≤ X := by unfold upper; omega
  constructor
  · rintro ⟨⟨_,hp⟩,hl,hh⟩
    exact ⟨hp,hl,hh⟩
  · rintro ⟨hp,hl,hh⟩
    have h := Nat.le_mul_of_pos_right s hm
    exact ⟨⟨h.trans (hh.trans hu),hp⟩,hl,hh⟩

/-- Each last prime is weighted by its own logarithm. This permits a second
orientation of the same two-prime inventory. -/
theorem sum_second_log_upper {c ε : ℝ} (hc : c<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ R : Finset ℕ, (∀ m ∈ R, 0<m ∧ (m:ℝ)≤(X:ℝ)^c) →
      ∑ z ∈ pairsFrom X R, Real.log (z.2:ℝ) ≤
        ((1/24+ε)*(X:ℝ))*(∑ m ∈ R,1/(m:ℝ)) := by
  have hσ : 0<1-c := by linarith
  filter_upwards [factor_weight_upper hσ hε,eventually_ge_atTop (1:ℕ)] with X h hx R hR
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
  change (∑ s ∈ X.primesLE,if lower X < m*s ∧ m*s≤upper X then Real.log (s:ℝ) else 0)≤_
  rw [← sum_filter,fiber hm₁,mul_one_div]
  exact h m hm₁ hy

#print axioms sum_second_log_upper

end
end Chen39SemiprimeWeight
