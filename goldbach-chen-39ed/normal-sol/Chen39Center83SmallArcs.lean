import Conjectures.Cuts.Task83b0918ec06adfbe3b67046d
import Conjectures.Goldbach.AnalyticLargeSieve

namespace Chen39Center83SmallArcs

open Finset Set MeasureTheory InsideProgression
open ProgressionCharacterAbel (phase phase_add)
open scoped Classical ComplexConjugate

noncomputable section

theorem major_mono {Q Q' M M' : ℕ} (hQ : Q ≤ Q') (hM' : 0 < M') (hM : M' ≤ M) :
    majorArcs Q M ⊆ majorArcs Q' M' := by
  intro t ht
  obtain ⟨d, a, hd, hdQ, ha, hc, hClose⟩ := ht
  refine ⟨d, a, hd, hdQ.trans hQ, ha, hc, hClose.trans ?_⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hQ) (Nat.cast_nonneg M)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg Q') (Nat.cast_pos.mpr hM') (Nat.cast_le.mpr hM))

/-- The two prefixes are evaluated at the physical scales qM₀ and qM₁,
but use the same inside index. Q can be shared by several physical moduli. -/
theorem common_minor_window (hsup : MinorSupInput) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ q a M₀ M₁ Q : ℕ,
      3 ≤ q → a < q → a.Coprime q → 0 < M₀ → M₀ ≤ M₁ → N₀ ≤ q * M₀ →
      (Nat.log 2 (q * M₁ + 2)) ^ 12 ≤ Q →
      (q : ℝ) * Real.log (↑(q * M₀ : ℕ) : ℝ) ^ 48 ≤ Real.sqrt (↑(q * M₀ : ℕ) : ℝ) →
      (q : ℝ) * Real.log (↑(q * M₁ : ℕ) : ℝ) ^ 48 ≤ Real.sqrt (↑(q * M₁ : ℕ) : ℝ) →
      ∀ t ∈ Icc (0 : ℝ) 1, t ∈ (majorArcs Q M₀)ᶜ →
      ‖insideSum q a M₁ t - insideSum q a M₀ t‖ ≤
        K * (M₁ : ℝ) / Real.log (↑(q * M₁ : ℕ) : ℝ) ^ 4 +
        K * (M₀ : ℝ) / Real.log (↑(q * M₀ : ℕ) : ℝ) ^ 4 := by
  obtain ⟨K, hK, N₀, hPoint⟩ := hsup
  refine ⟨K, hK, N₀, ?_⟩
  intro q a M₀ M₁ Q hq ha hcop hM₀ hM hN₀ hQ hSize₀ hSize₁ t ht htMinor
  have hqPos : 0 < q := by omega
  have hPrefix (m : ℕ) (hm₀ : M₀ ≤ m) (hm₁ : m ≤ M₁)
      (hSize : (q : ℝ) * Real.log (↑(q * m : ℕ) : ℝ) ^ 48 ≤
        Real.sqrt (↑(q * m : ℕ) : ℝ)) :
      ‖insideSum q a m t‖ ≤ K * (m : ℝ) / Real.log (↑(q * m : ℕ) : ℝ) ^ 4 := by
    have hDiv : q * m / q = m := Nat.mul_div_cancel_left m hqPos
    have hBase : (Nat.log 2 (q * m + 2)) ^ 12 ≤ Q :=
      (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right (Nat.mul_le_mul_left q hm₁) 2)) _).trans hQ
    have hMinor : t ∈ (majorArcs ((Nat.log 2 (q * m + 2)) ^ 12) (q * m / q))ᶜ := by
      rw [hDiv]
      exact fun h => htMinor (major_mono hBase hM₀ hm₀ h)
    have h := hPoint (q * m) (hN₀.trans (Nat.mul_le_mul_left q hm₀)) q hq hSize a ha hcop t ht hMinor
    rwa [hDiv] at h
  exact (norm_sub_le _ _).trans
    (add_le_add (hPrefix M₁ hM le_rfl hSize₁) (hPrefix M₀ le_rfl hM hSize₀))

def bandSum (q a M L : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ico M (M + L), (insideWeight q a k : ℂ) * phase ((k : ℝ) * t)

def energy (q a M L : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico M (M + L), ‖(insideWeight q a k : ℂ)‖ ^ 2

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

/-- A common additive-frequency shift can be absorbed without changing the
diagonal energy of the genuine prime logarithmic weights. -/
theorem band_large_sieve (q a M L Q : ℕ) (β : ℝ) :
    (∑ d ∈ Finset.Icc 1 Q, ∑ c ∈ (Finset.range d).filter (fun c => c.Coprime d),
      ‖bandSum q a M L ((c : ℝ) / d + β)‖ ^ 2) ≤
    (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * energy q a M L := by
  let w (k : ℕ) : ℂ := (insideWeight q a k : ℂ) * phase ((k : ℝ) * β)
  have hShift (t : ℝ) :
      bandSum q a M L (t + β) = ∑ k ∈ Finset.Ico M (M + L), w k * phase ((k : ℝ) * t) := by
    unfold bandSum
    apply sum_congr rfl
    intro k _
    rw [mul_add, phase_add]
    unfold w
    ac_rfl
  simp_rw [hShift]
  have hSieve := Conjectures.Goldbach.AnalyticLargeSieve M L Q w
  change (∑ d ∈ Finset.Icc 1 Q, ∑ c ∈ (Finset.range d).filter (fun c => c.Coprime d),
    ‖(∑ k ∈ Finset.Ico M (M + L), w k * phase ((k : ℝ) * ((c : ℝ) / d)))‖ ^ 2) ≤
      (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ico M (M + L), ‖w k‖ ^ 2 at hSieve
  simpa only [w, norm_mul, phase_norm, mul_one, energy] using hSieve

/-- The mixed large-sieve consequence bounds absolute mass at the sampled
frequencies. The physical moduli are independent and the k window is shared. -/
theorem band_cross_large_sieve (q a q' a' M L Q : ℕ) (β : ℝ) :
    (∑ d ∈ Finset.Icc 1 Q, ∑ c ∈ (Finset.range d).filter (fun c => c.Coprime d),
      2 * ‖bandSum q a M L ((c : ℝ) / d + β) *
        conj (bandSum q' a' M L ((c : ℝ) / d + β))‖) ≤
    (Real.pi * (L : ℝ) + (Q : ℝ) ^ 2) * (energy q a M L + energy q' a' M L) := by
  have hPoint (s t : ℂ) : 2 * ‖s * conj t‖ ≤ ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [sq_nonneg (‖s‖ - ‖t‖)]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 Q, ∑ c ∈ (Finset.range d).filter (fun c => c.Coprime d),
        (‖bandSum q a M L ((c : ℝ) / d + β)‖ ^ 2 +
          ‖bandSum q' a' M L ((c : ℝ) / d + β)‖ ^ 2) :=
      sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => hPoint _ _))
    _ ≤ _ := by
      simp_rw [sum_add_distrib, mul_add]
      exact add_le_add (band_large_sieve q a M L Q β) (band_large_sieve q' a' M L Q β)

theorem paired_energy_density (z w : ℂ) :
    2 * (z * conj w).re = ‖z‖ ^ 2 + ‖w‖ ^ 2 - ‖z - w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- The exact signed condition on the shared mask can be expressed as a
paired difference energy. Upper bounds for the separate energies give no
upper bound of this strength for the paired difference. -/
theorem cross_lower_iff_paired_energy {F G : ℝ → ℂ} {A : Set ℝ} {μ : Measure ℝ}
    (hF : IntegrableOn (fun t => ‖F t‖ ^ 2) A μ)
    (hG : IntegrableOn (fun t => ‖G t‖ ^ 2) A μ)
    (hD : IntegrableOn (fun t => ‖F t - G t‖ ^ 2) A μ) (c : ℝ) :
    (c ≤ ∫ t in A, (F t * conj (G t)).re ∂μ) ↔
      (∫ t in A, ‖F t - G t‖ ^ 2 ∂μ) ≤
        (∫ t in A, ‖F t‖ ^ 2 ∂μ) + (∫ t in A, ‖G t‖ ^ 2 ∂μ) - 2 * c := by
  have hEq : 2 * (∫ t in A, (F t * conj (G t)).re ∂μ) =
      (∫ t in A, ‖F t‖ ^ 2 ∂μ) + (∫ t in A, ‖G t‖ ^ 2 ∂μ) -
        ∫ t in A, ‖F t - G t‖ ^ 2 ∂μ := by
    have hPlus : IntegrableOn (fun t => ‖F t‖ ^ 2 + ‖G t‖ ^ 2) A μ := hF.add hG
    rw [← integral_const_mul, ← integral_add hF hG, ← integral_sub hPlus hD]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun t => paired_energy_density (F t) (G t)))
  constructor <;> intro h <;> linarith only [hEq, h]

#print axioms common_minor_window
#print axioms band_cross_large_sieve
#print axioms cross_lower_iff_paired_energy

end

end Chen39Center83SmallArcs
