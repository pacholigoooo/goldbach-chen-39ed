import Chen39FiveDilatedFourier

/-! Exact Fourier mass of the independent prime-divisor markings. -/
namespace Chen39FiveDilatedLeftSpectral

open Finset
open scoped Classical BigOperators

def labels (P : Finset ℕ) : Finset (Σ _ : ℕ, ℕ) := P.sigma (fun r => Ioo 0 r)

def frequency (x : Σ _ : ℕ, ℕ) : ℚ := (x.2 : ℚ)/(x.1 : ℚ)

theorem frequency_nonzero {P : Finset ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ labels P) : frequency x ≠ 0 := by
  obtain ⟨ha,hr⟩ := mem_Ioo.mp (mem_sigma.mp hx).2
  unfold frequency
  exact (div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (ha.trans hr))).ne'

theorem distinct_prime_frequencies {P : Finset ℕ} (hP : ∀ r ∈ P,r.Prime) :
    Set.InjOn frequency (labels P : Set (Σ _ : ℕ, ℕ)) := by
  intro x hx y hy he
  obtain ⟨r,a⟩ := x
  obtain ⟨s,b⟩ := y
  obtain ⟨hr,ha⟩ := mem_sigma.mp hx
  obtain ⟨hs,hb⟩ := mem_sigma.mp hy
  obtain ⟨ha₀,ha₁⟩ := mem_Ioo.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Ioo.mp hb
  have hp := hP r hr
  have hq := hP s hs
  have hd : a*s=b*r := by
    change (a : ℚ)/(r : ℚ)=(b : ℚ)/(s : ℚ) at he
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)).mp he
  have hDiv : r∣a*s := by rw [hd]; exact dvd_mul_left r b
  have hNot : ¬r∣a := fun h => (not_le_of_gt ha₁) (Nat.le_of_dvd ha₀ h)
  have hrs := (Nat.dvd_prime_two_le hq hp.two_le).mp ((hp.dvd_mul.mp hDiv).resolve_left hNot)
  subst s
  have hab := Nat.eq_of_mul_eq_mul_right hp.pos hd
  subst b
  rfl

noncomputable def coefficient (P : Finset ℕ) (w : ℕ → ℝ) (phase : (Σ _ : ℕ, ℕ) → ℂ) (ξ : ℚ) : ℂ :=
  if ξ=0 then ((1-∑ r ∈ P,w r/(r : ℝ) : ℝ) : ℂ) else
    -∑ x ∈ labels P, if frequency x=ξ then ((w x.1/(x.1 : ℝ) : ℝ) : ℂ)*phase x else 0

set_option maxHeartbeats 1000000 in
/-- These are the coefficients of the usual AP expansion, with arbitrary
unit phases for the individual residue classes. -/
theorem exact_norm_budget (P : Finset ℕ) (w : ℕ → ℝ) (phase : (Σ _ : ℕ, ℕ) → ℂ)
    (hP : ∀ r ∈ P,r.Prime) (hw : ∀ r ∈ P,0 ≤ w r) (hPhase : ∀ x ∈ labels P, ‖phase x‖=1) :
    (∑ ξ ∈ insert 0 ((labels P).image frequency), ‖coefficient P w phase ξ‖) =
      |1-∑ r ∈ P,w r/(r : ℝ)|+∑ r ∈ P,w r*(1-1/(r : ℝ)) := by
  have hInj := distinct_prime_frequencies hP
  have h₀ : (0 : ℚ) ∉ (labels P).image frequency := by
    intro h
    obtain ⟨x,hx,hx₀⟩ := mem_image.mp h
    exact frequency_nonzero hx hx₀
  have hAt (x : Σ _ : ℕ, ℕ) (hx : x ∈ labels P) : ‖coefficient P w phase (frequency x)‖ = w x.1/(x.1 : ℝ) := by
    have hr := (mem_sigma.mp hx).1
    rw [coefficient,ite_eq_right (frequency_nonzero hx),norm_neg,Finset.sum_eq_single x]
    · rw [ite_eq_left rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hw _ hr) (Nat.cast_nonneg _)),hPhase _ hx,mul_one]
    · intro y hy hyx
      exact ite_eq_right fun he => hyx (hInj hy hx he)
    · exact fun h => (h hx).elim
  rw [sum_insert h₀,sum_image hInj]
  have hSum : (∑ x ∈ labels P, ‖coefficient P w phase (frequency x)‖) =
      ∑ r ∈ P,w r*(1-1/(r : ℝ)) := calc
    _ = ∑ x ∈ labels P,w x.1/(x.1 : ℝ) := sum_congr rfl hAt
    _ = ∑ r ∈ P, ∑ _a ∈ Ioo 0 r,w r/(r : ℝ) := by rw [labels,sum_sigma']
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      have hp := hP r hr
      simp only [sum_const,nsmul_eq_mul,Nat.card_Ioo,Nat.sub_zero,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
      field_simp [show (r : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero]
  rw [hSum,coefficient,ite_eq_left rfl,Complex.norm_real,Real.norm_eq_abs]

/-- The successful single-shift P₃ parameter family consumes too much
level to run a separate lower linear sieve at the Chen cutoff `1/11`. -/
theorem independent_product_levels_cross_half {η d : ℝ} (hη : η ≤ 1/100) (hd : 2/11 ≤ d) :
    1/2+(2/11-1/400) ≤ (1/4-η)+(1/4+3*η/4)+d := by
  linarith only [hη,hd]

#print axioms distinct_prime_frequencies
#print axioms exact_norm_budget
#print axioms independent_product_levels_cross_half

end Chen39FiveDilatedLeftSpectral
