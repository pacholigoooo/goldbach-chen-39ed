import Chen39FareySharpBound
import Chen39FareyExceptional

namespace Chen39FareySharpTail

open Finset Chen39FareyGrid Chen39FareyDetector Chen39FareyDispersion Chen39FareyTail
open Chen39FareyExceptional Chen39FareySharpBound
open private Chen39FareyExceptional.bounded_sieve from Chen39FareyExceptional
open private Chen39FareyDispersion.sieveBound_nonneg from Chen39FareyDispersion
open private Chen39FareyTail.harmonic_nonneg_real from Chen39FareyTail
open scoped Classical
noncomputable section

theorem physical_sharp {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ (N M D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin M→ℂ),
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      (∑ n : Fin N, ‖sieveSum D w B n-contribution (small D Y) (grouped D w) B n‖^2) ≤
        (sieveBound N D*sieveBound M D*(C*(harmonic D:ℝ)^2*(Y:ℝ)^(ε-1))^2)*
          (∑ q : Fin M, ‖B q‖^2) := by
  obtain ⟨C,hC,h⟩ := denominator_decay hε hε₁
  refine ⟨C,hC,?_⟩
  intro N M D Y hD hY w B hw hsf
  simp only [tail_exact]
  exact mean_square hD (fun r hr => frequency_spec (mem_filter.mp hr).1) _ _ (h D Y hY w hw hsf)

/-- The exceptional count uses the actual right square mass. The estimate
holds for all positive integer cutoffs, including powers of the logarithm. -/
theorem exceptional_mass {a ε : ℝ} (ha : 0<a) (hε : 0<ε) (hε₁ : ε≤1) :
    ∃ K : ℝ, 0<K ∧ ∀ (X D Y : ℕ), 0<D → D^2≤X → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ),
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      ((exceptions X D Y w B (a*(X:ℝ)/(1+Real.log X)^6)).card:ℝ) ≤
        K*(1+Real.log X)^18*(Y:ℝ)^(2*(ε-1))*(∑ q : Fin (targetLength X), ‖B q‖^2) := by
  obtain ⟨C,hC,hm⟩ := physical_sharp hε hε₁
  refine ⟨16*C^2/a^2,by positivity,?_⟩
  intro X D Y hD hDX hY w B hw hsf
  let L := 1+Real.log (X:ℝ)
  let s := (Y:ℝ)^(ε-1)
  let V := ∑ q : Fin (targetLength X), ‖B q‖^2
  have hx : 0<X := lt_of_lt_of_le (pow_pos hD 2) hDX
  have hx₀ : (0:ℝ)<X := Nat.cast_pos.mpr hx
  have hL : 0<L := by dsimp [L]; linarith only [Real.log_natCast_nonneg X]
  have hs : 0 ≤ s := Real.rpow_nonneg (Nat.cast_nonneg Y) _
  have hD1 := (show D≤X by nlinarith only [hD,hDX])
  have hH : (harmonic D:ℝ) ≤ L := (harmonic_le_one_add_log D).trans
    (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hD1)) 1)
  have hS := Chen39FareyExceptional.bounded_sieve hx hD hDX
  have hS₀ := Chen39FareyDispersion.sieveBound_nonneg (targetLength X) D
  have hH₀ := Chen39FareyTail.harmonic_nonneg_real D
  have hV : 0≤V := sum_nonneg (fun q _ => sq_nonneg _)
  have h1 := exceptional_card (fun n : Fin (targetLength X) => error X D Y w B n)
    (show 0≤a*(X:ℝ)/L^6 by positivity)
  have h2 := hm (targetLength X) (targetLength X) D Y hD hY w B hw hsf
  have h3 : ((exceptions X D Y w B (a*(X:ℝ)/L^6)).card:ℝ)*(a*(X:ℝ)/L^6)^2 ≤
      (sieveBound (targetLength X) D*sieveBound (targetLength X) D*
        (C*(harmonic D:ℝ)^2*s)^2)*V := h1.trans h2
  have h4 : ((exceptions X D Y w B (a*(X:ℝ)/L^6)).card:ℝ)*(a*(X:ℝ)/L^6)^2 ≤
      ((4*(X:ℝ)*L)*(4*(X:ℝ)*L)*(C*L^2*s)^2)*V := by
    apply h3.trans
    apply mul_le_mul_of_nonneg_right _ hV
    apply mul_le_mul (mul_le_mul hS hS hS₀ (by positivity)) _ (sq_nonneg _) (by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hH₀ hH 2) hC.le) hs
  have hsq : (Y:ℝ)^(2*(ε-1))=s^2 := by
    rw [mul_comm (2:ℝ)]
    simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (Nat.cast_nonneg Y) (ε-1) 2
  rw [hsq]
  apply (le_of_mul_le_mul_right · (show 0<(a*(X:ℝ)/L^6)^2 by positivity))
  change _ ≤ (16*C^2/a^2*L^18*s^2*V)*(a*(X:ℝ)/L^6)^2
  exact h4.trans_eq (by field_simp [ha.ne',hL.ne']; ring)

#print axioms physical_sharp
#print axioms exceptional_mass

end
end Chen39FareySharpTail
