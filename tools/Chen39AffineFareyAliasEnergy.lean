import Chen39AffineFareyAliasBound
import Chen39FareyAliasEnergy
import Chen39PrefixEnergy

/-! The three collision shifts are separated before summing the actual
right divisors. -/

namespace Chen39AffineFareyAliasEnergy

open Finset Chen39AffineFareyAliasBound Chen39AffineFareyRoots Chen39AffineFareyDetector
open Chen39FareyAliasBound (aliasCost)
open Chen39FareyAliasEnergy (cost_zero cost_nonzero)
open Chen39FareyDispersion Chen39FareySharpBound Chen39PrefixEnergy
open private Chen39FareyDispersion.sieveBound_nonneg from Chen39FareyDispersion
open scoped BigOperators Classical

noncomputable section

theorem near_energy {M : ℕ} (B : Fin M→ℂ) :
    (∑ q : Fin M,∑ t : Fin M,if collision q t=0 then ‖B q‖*‖B t‖ else 0) =
      energy B := by
  simp_rw [collision_zero_iff,Fin.val_inj]
  simp [energy,pow_two]

/-- Uniform estimate for the alias cost. Only the zero shift
pays the harmonic term. -/
theorem bounded_alias_energy {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (D Y M : ℕ), 0<Y → ∀ B : Fin M→ℂ,
      (∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*aliasCost D Y (collision q t)) ≤
        (harmonic D:ℝ)^2*energy B+
        (C*((5*M+2:ℕ):ℝ)^ε/(Y:ℝ))*(∑ q : Fin M,‖B q‖)^2 := by
  obtain ⟨C,hC,hTau⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (ε/6)
    (by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro D Y M hY B
  let K := C^2*((5*M+2:ℕ):ℝ)^ε/(Y:ℝ)
  have hK : 0≤K := by dsimp only [K]; positivity
  have hPow : (((((5*M+2:ℕ):ℝ)^3)^(ε/6))^2)=((5*M+2:ℕ):ℝ)^ε := by
    rw [←Real.rpow_mul_natCast (by positivity) (ε/6) 2,←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hPoint (q t : Fin M) : (‖B q‖*‖B t‖)*aliasCost D Y (collision q t) ≤
      (if collision q t=0 then ‖B q‖*‖B t‖ else 0)*(harmonic D:ℝ)^2+
      (‖B q‖*‖B t‖)*K := by
    have hw : 0≤‖B q‖*‖B t‖ := by positivity
    by_cases hc : collision q t=0
    · rw [hc,ite_eq_left rfl]
      exact (mul_le_mul_of_nonneg_left (cost_zero D Y) hw).trans
        (le_add_of_nonneg_right (mul_nonneg hw hK))
    · rw [ite_eq_right hc,zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (cost_nonzero hY hc).trans
      have hSize : ((collision q t:ℕ):ℝ) ≤ ((5*M+2:ℕ):ℝ)^3 := by
        exact_mod_cast collision_size q.isLt t.isLt
      have hT := (hTau (collision q t)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hSize (by positivity : 0≤ε/6)) hC.le)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Y)
      calc
        _ ≤ (C*((((5*M+2:ℕ):ℝ)^3)^(ε/6)))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2
        _ = _ := by rw [mul_pow,hPow]
  calc
    _ ≤ ∑ q : Fin M,∑ t : Fin M,
        ((if collision q t=0 then ‖B q‖*‖B t‖ else 0)*(harmonic D:ℝ)^2+
          (‖B q‖*‖B t‖)*K) := sum_le_sum (fun q _ => sum_le_sum (fun t _ => hPoint q t))
    _ = (∑ q : Fin M,∑ t : Fin M,if collision q t=0 then ‖B q‖*‖B t‖ else 0)*
          (harmonic D:ℝ)^2+(∑ q : Fin M,‖B q‖)^2*K := by
      simp only [sum_add_distrib,←sum_mul,←mul_sum,pow_two]
    _ ≤ energy B*(harmonic D:ℝ)^2+(∑ q : Fin M,‖B q‖)^2*K :=
      add_le_add_left (mul_le_mul_of_nonneg_right (near_energy B).le (sq_nonneg (harmonic D:ℝ))) _
    _ = _ := by dsimp only [K]; ring

theorem refined_mean_square {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N M D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin M→ℂ),
        (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D,w d≠0 → Squarefree d) →
        (∑ n : Fin N, ‖sieveSum D w B n-contribution (small D Y) (grouped D w) B n‖^2) ≤
        sieveBound N D*(harmonic D:ℝ)^4*
          ((harmonic D:ℝ)^2*energy B+
            (C*((5*M+2:ℕ):ℝ)^ε/(Y:ℝ))*(∑ q : Fin M,‖B q‖)^2) := by
  obtain ⟨C,hC,hB⟩ := bounded_alias_energy hε
  refine ⟨C,hC,?_⟩
  intro N M D Y hD hY w B hw hsf
  exact (explicit_pair_tail hD w B hw hsf).trans
    (mul_le_mul_of_nonneg_left (hB D Y M hY B) (mul_nonneg (Chen39FareyDispersion.sieveBound_nonneg N D) (by positivity)))

#print axioms near_energy
#print axioms refined_mean_square

end

end Chen39AffineFareyAliasEnergy
