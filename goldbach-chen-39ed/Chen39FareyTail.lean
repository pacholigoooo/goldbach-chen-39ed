import Chen39FareyDetector

namespace Chen39FareyTail

open Finset Chen39FareyDispersion Chen39FareyGrid Chen39FareyRows Chen39FareyDetector
open scoped Classical
noncomputable section

private theorem harmonic_nonneg_real (D : ℕ) : 0 ≤ (harmonic D:ℝ) := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)

/-- The physical right sequence can carry arbitrary simultaneous prime and
almost-prime restrictions. Its distribution in progressions is not assumed. -/
theorem physical_mean_square {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N M D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin M→ℂ),
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      (∑ n : Fin N, ‖sieveSum D w B n - contribution (small D Y) (grouped D w) B n‖^2) ≤
        (sieveBound N D*sieveBound M D*(C*(D:ℝ)^ε*(1/(Y:ℝ))*(harmonic D:ℝ))^2)*
        (∑ q : Fin M, ‖B q‖^2) := by
  obtain ⟨C,hC,hc⟩ := coefficient_bound hε
  refine ⟨C,hC,?_⟩
  intro N M D Y hD hY w B hw hsf
  simp only [tail_exact]
  apply mean_square hD (fun r hr => frequency_spec (mem_filter.mp hr).1)
  intro r hr
  have hsub : moduli D r ⊆ multiples D r.den := by
    intro d hd
    obtain ⟨hdD,hrd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hdD,(grid_spec hrd).2.2⟩
  have h := hc D r (moduli D r) w hsub
    (fun d hd => hw d (mem_filter.mp hd).1)
    (fun d hd => hsf d (mem_filter.mp hd).1)
  have hden : (Y:ℝ)≤r.den := by
    exact_mod_cast (le_of_lt (lt_of_not_ge (mem_filter.mp hr).2))
  have hK : 0 ≤ C*(D:ℝ)^ε := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg D) ε)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hY) hden) hK) (harmonic_nonneg_real D))

/-- Chebyshev's inequality counts exceptional target integers once each. -/
theorem exceptional_card {N : ℕ} (f : Fin N → ℂ) {H : ℝ} (hH : 0≤H) :
    (((univ : Finset (Fin N)).filter (fun n => H≤‖f n‖)).card : ℝ)*H^2 ≤
      ∑ n : Fin N, ‖f n‖^2 := by
  let E := (univ : Finset (Fin N)).filter (fun n => H≤‖f n‖)
  calc _ = ∑ n ∈ E, H^2 := by simp [E]
    _ ≤ ∑ n ∈ E, ‖f n‖^2 := sum_le_sum (fun n hn =>
      pow_le_pow_left₀ hH (mem_filter.mp hn).2 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun n _ _ => sq_nonneg _)

private theorem zero_grid {d : ℕ} (hd : 0<d) : (0:ℚ)∈grid d := by
  exact mem_image.mpr ⟨0,mem_range.mpr hd,by simp⟩

theorem zero_coefficient (D : ℕ) (w : ℕ→ℂ) :
    grouped D w 0 = ∑ d ∈ Icc 1 D, (w d/(d:ℂ))*((roots d).card:ℂ) := by
  have hm : moduli D 0 = Icc 1 D := by
    ext d
    exact mem_filter.trans (and_iff_left_of_imp (fun hd => zero_grid (mem_Icc.mp hd).1))
  simp [grouped,coefficient,hm,OAI.LargePrimeGaps.bvExp]

theorem zero_contribution {M : ℕ} (D : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) :
    contribution {0} (grouped D w) B n =
      (∑ d ∈ Icc 1 D, (w d/(d:ℂ))*((roots d).card:ℂ))*(∑ q : Fin M, B q) := by
  simp [contribution,transform,zero_coefficient,OAI.LargePrimeGaps.bvExp]

#print axioms physical_mean_square
#print axioms exceptional_card
#print axioms zero_contribution

end
end Chen39FareyTail
