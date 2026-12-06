import Chen39PrimeParitySupply
import Mathlib.Algebra.Order.Chebyshev

namespace Chen39MarkedPrimeComparison

open Finset ArithmeticFunction
open scoped Classical

noncomputable section

def smooth (z a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p ≤ z

def rough (z u : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ u → z < p

theorem smooth_coprime_rough {z a u : ℕ} (ha : smooth z a) (hu : rough z u) :
    a.Coprime u := by
  by_contra h
  obtain ⟨p, hp, hd, he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (hu p hp he).not_ge (ha p hp hd)

/-- At most one selected product can have a rough residual, even on the model side. -/
theorem unique_mark {z a b u v : ℕ} (ha : smooth z a) (hb : smooth z b)
    (hu : rough z u) (hv : rough z v) (h : a*u=b*v) : a=b := by
  apply Nat.dvd_antisymm
  · apply (smooth_coprime_rough ha hv).dvd_of_dvd_mul_right
    rw [←h]
    exact dvd_mul_right a u
  · apply (smooth_coprime_rough hb hu).dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_right b v

theorem rank_of_marked_prime {k a u : ℕ} (ha : a ≠ 0)
    (hk : a.primeFactorsList.length = k) (hu : u.Prime) :
    (a*u).primeFactorsList.length = k+1 := by
  simpa only [←cardFactors_apply, cardFactors_mul ha hu.ne_zero,
    cardFactors_apply_prime hu] using congrArg (· + 1) hk

theorem positive_mark_forces_composite {k a u : ℕ} (hpos : 0 < k) (ha : a ≠ 0)
    (hk : a.primeFactorsList.length = k) (hu : u.Prime) : ¬ (a*u).Prime := by
  intro hp
  have h := rank_of_marked_prime ha hk hu
  rw [Nat.primeFactorsList_prime hp] at h
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- Bounded real prime weight minus a normalized rough surrogate. -/
theorem comparison_bounded (b c : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : |b-c| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [hb.1,hc.2], by linarith [hb.2,hc.1]⟩

variable {ι : Type*}

/-- The row index can include the two Vaughan variables and the selected mark. -/
theorem regroup_residual (rows : Finset ι) (U : Finset ℕ) (v : ι → ℕ)
    (f : ι → ℂ) (w : ℕ → ℂ) (hU : ∀ i ∈ rows, v i ∈ U) :
    (∑ i ∈ rows, f i * w (v i)) =
      ∑ u ∈ U, w u * ∑ i ∈ rows, if v i = u then f i else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (v i) (hU i hi)]
  · simp [mul_comm]
  · intro u _ hu
    simp [Ne.symm hu]

/-- The residual weight disappears before major and minor arcs are separated. -/
theorem residual_energy (U : Finset ℕ) (w B : ℕ → ℂ) (hw : ∀ u ∈ U, ‖w u‖ ≤ 1) :
    ‖∑ u ∈ U, w u * B u‖ ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, ‖B u‖ ^ 2 := by
  have h : ‖∑ u ∈ U, w u * B u‖ ≤ ∑ u ∈ U, ‖B u‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw u hu) (norm_nonneg _)).trans_eq (one_mul _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sq_sum_le_card_mul_sum_sq (s := U) (f := fun u => ‖B u‖))

private theorem local_ratios {l : ℝ} (hl : 2 < l) :
    1-1/l = (l-1)/l ∧ 1-1/(l-1) = (l-2)/(l-1) := by
  have h₀ : l ≠ 0 := by linarith
  have h₁ : l-1 ≠ 0 := by linarith
  constructor
  · field_simp [h₀]
  · field_simp [h₁]
    ring

theorem unmarked_euler_factor {l : ℝ} (hl : 2 < l) :
    (1-1/(l-1))/(1-1/l) = 1-1/(l-1)^2 := by
  obtain ⟨he, hf⟩ := local_ratios hl
  have h₀ : l ≠ 0 := by linarith
  have h₁ : l-1 ≠ 0 := by linarith
  rw [hf,he,div_div_eq_mul_div]
  field_simp [h₀,h₁]
  ring

theorem marked_euler_factor {l : ℝ} (hl : 2 < l) :
    (1/(l-1))*(1-1/l)/(1-1/(l-1)) = (1/l)*((l-1)/(l-2)) := by
  obtain ⟨he, hf⟩ := local_ratios hl
  have h₀ : l ≠ 0 := by linarith
  have h₁ : l-1 ≠ 0 := by linarith
  have h₂ : l-2 ≠ 0 := by linarith
  rw [he,hf,div_div_eq_mul_div]
  field_simp [h₀,h₁,h₂]

end

#print axioms smooth_coprime_rough
#print axioms unique_mark
#print axioms rank_of_marked_prime
#print axioms positive_mark_forces_composite
#print axioms comparison_bounded
#print axioms regroup_residual
#print axioms residual_energy
#print axioms unmarked_euler_factor
#print axioms marked_euler_factor

end Chen39MarkedPrimeComparison
