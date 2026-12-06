import Chen39FareyRootLift
import Chen39FareyDivisors
import Chen39FareyTail

namespace Chen39FareySharpBound

open Finset OAI.LargePrimeGaps Chen39FareyDetector Chen39FareyGrid Chen39FareyDivisors
open Chen39FareyRows Chen39FareyRootLift Chen39FareyDispersion
open scoped Classical
noncomputable section

private theorem harmonic_sum (D : ℕ) :
    (∑ d ∈ Icc 1 D,1/(d:ℝ)) = (harmonic D:ℝ) := by
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast,one_div]

theorem harmonic_divisors (D : ℕ) :
    (∑ m ∈ Icc 1 D,(m.divisors.card:ℝ)/(m:ℝ)) ≤ (harmonic D:ℝ)^2 := by
  have hinner (m : ℕ) (hm : m∈Icc 1 D) :
      (m.divisors.card:ℝ)/(m:ℝ)=∑ d ∈ Icc 1 D, if d∣m then 1/(m:ℝ) else 0 := by
    rw [← sum_filter]
    have hk : (Icc 1 D).filter (fun d => d∣m)=m.divisors := by
      ext d
      obtain ⟨hm₁,hmD⟩ := mem_Icc.mp hm
      simp only [mem_filter,mem_Icc,Nat.mem_divisors,and_iff_left (by omega : m≠0)]
      exact and_iff_right_of_imp (fun hd =>
        ⟨Nat.pos_of_dvd_of_pos hd hm₁,(Nat.le_of_dvd hm₁ hd).trans hmD⟩)
    rw [hk,sum_const,nsmul_eq_mul]
    ring
  rw [sum_congr rfl hinner,sum_comm]
  calc _ ≤ ∑ d ∈ Icc 1 D,(1/(d:ℝ))*(harmonic D:ℝ) := by
          apply sum_le_sum
          intro d hd
          rw [←sum_filter]
          exact harmonic_multiples D (mem_Icc.mp hd).1
    _ = _ := by rw [←sum_mul,harmonic_sum,pow_two]

theorem sharp_coefficient (D : ℕ) (r : ℚ) (w : ℕ→ℂ)
    (hw : ∀ d∈Icc 1 D, ‖w d‖≤1) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    ‖grouped D w r‖ ≤ ((roots r.den).card:ℝ)*((harmonic D:ℝ)^2/(r.den:ℝ)) := by
  rw [grouped_factor D w r hsf,norm_mul]
  have hroot : ‖∑ u ∈ roots r.den,bvExp ((u:ℝ)*(r:ℝ))‖ ≤ ((roots r.den).card:ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp)
  let S := moduli D r
  have facts (d : ℕ) (hd : d∈S) :
      0<d/r.den ∧ d/r.den≤D ∧ r.den*(d/r.den)=d := by
    obtain ⟨hi,hg⟩ := mem_filter.mp hd
    obtain ⟨hd₀,hdD⟩ := mem_Icc.mp hi
    have hdiv := (grid_spec hg).2.2
    exact ⟨Nat.div_pos (Nat.le_of_dvd hd₀ hdiv) r.den_pos,
      (Nat.div_le_self ..).trans hdD,Nat.mul_div_cancel' hdiv⟩
  let f := fun m : ℕ => (m.divisors.card:ℝ)/(m:ℝ)
  have hpoint (d : ℕ) (hd : d∈S) :
      ‖(w d/(d:ℂ))*((roots (d/r.den)).card:ℂ)‖ ≤ (1/(r.den:ℝ))*f (d/r.den) := by
    obtain ⟨_,_,he⟩ := facts d hd
    have hi := (mem_filter.mp hd).1
    by_cases hz : w d=0
    · rw [hz,zero_div,zero_mul,norm_zero]
      unfold f
      positivity
    have hsd := hsf d hi hz
    have hm : Squarefree (d/r.den) := hsd.squarefree_of_dvd ⟨r.den,(he.symm.trans (Nat.mul_comm ..))⟩
    rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    calc _ ≤ (1/(d:ℝ))*(((d/r.den).divisors.card):ℝ) := mul_le_mul
            (div_le_div_of_nonneg_right (hw d hi) (Nat.cast_nonneg d)) 
            (Nat.cast_le.mpr (card_roots_le hm)) (by positivity) (by positivity)
      _ = _ := by
        have H : (r.den:ℝ)*((d/r.den:ℕ):ℝ)=(d:ℝ) := by exact_mod_cast he
        unfold f
        conv_lhs => rw [←H]
        ring
  have hinj : Set.InjOn (fun d : ℕ => d/r.den) (↑S : Set ℕ) := by
    intro d hd₁ e he₁ H
    exact (facts d hd₁).2.2.symm.trans ((congrArg (fun t : ℕ => r.den*t) H).trans (facts e he₁).2.2)
  have hsub : S.image (fun d : ℕ => d/r.den) ⊆ Icc 1 D := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨(facts d hd).1,(facts d hd).2.1⟩
  have hsum : (∑ d ∈ S,f (d/r.den)) ≤ (harmonic D:ℝ)^2 := by
    rw [←sum_image hinj]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by unfold f; positivity)).trans
      (harmonic_divisors D)
  apply mul_le_mul hroot _ (norm_nonneg _) (Nat.cast_nonneg _)
  have h := (norm_sum_le _ _).trans (sum_le_sum hpoint)
  rw [←mul_sum] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

/-- Denominator decay with no D^ε loss. This controls, for instance,
fixed powers of the logarithm as well as fixed powers of X. -/
theorem denominator_decay {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ (D Y : ℕ), 0<Y → ∀ (w : ℕ→ℂ),
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      ∀ r∈large D Y, ‖grouped D w r‖ ≤ C*(harmonic D:ℝ)^2*(Y:ℝ)^(ε-1) := by
  obtain ⟨C,hC,hτ⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound ε hε
  refine ⟨C,hC,?_⟩
  intro D Y hY w hw hsf r hr
  by_cases hzero : ∀ d∈moduli D r,w d=0
  · have hz : grouped D w r=0 := by
      unfold grouped coefficient
      exact sum_eq_zero (fun d hd => by simp [hzero d hd])
    rw [hz,norm_zero]
    positivity
  push Not at hzero
  obtain ⟨d,hd,hw₀⟩ := hzero
  have hsfk : Squarefree r.den := (hsf d (mem_filter.mp hd).1 hw₀).squarefree_of_dvd
    (grid_spec (mem_filter.mp hd).2).2.2
  have hcard := (Nat.cast_le.mpr (card_roots_le hsfk) : ((roots r.den).card:ℝ)≤r.den.divisors.card).trans
    (hτ r.den)
  have hk : (0:ℝ)<r.den := Nat.cast_pos.mpr r.den_pos
  have hYk : (Y:ℝ)≤r.den := Nat.cast_le.mpr (le_of_lt (lt_of_not_ge (mem_filter.mp hr).2))
  calc _ ≤ _ := sharp_coefficient D r w hw hsf
    _ ≤ (C*(r.den:ℝ)^ε)*((harmonic D:ℝ)^2/(r.den:ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C*(harmonic D:ℝ)^2*(r.den:ℝ)^(ε-1) := by
      rw [Real.rpow_sub hk,Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (Nat.cast_pos.mpr hY) hYk (sub_nonpos.mpr hε₁)) (by positivity)

#print axioms harmonic_divisors
#print axioms sharp_coefficient
#print axioms denominator_decay

end
end Chen39FareySharpBound
