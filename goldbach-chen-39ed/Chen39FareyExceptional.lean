import Chen39FareyTail
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Chen39FareyExceptional

open Finset Filter Chen39FareyDispersion Chen39FareyGrid Chen39FareyDetector Chen39FareyTail
open scoped Classical Topology
noncomputable section

def targetLength (X : ℕ) := 2*X+1

def error (X D Y : ℕ) (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ) (n : ℕ) :=
  sieveSum D w B n - contribution (small D Y) (grouped D w) B n

def exceptions (X D Y : ℕ) (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ) (H : ℝ) :
    Finset (Fin (targetLength X)) :=
  univ.filter (fun n : Fin (targetLength X) => H≤‖error X D Y w B n‖)

private theorem logs_absorbed {ε : ℝ} (hε : 0<ε) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, (1+Real.log (X:ℝ))^k ≤ (X:ℝ)^ε := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).bound
    (by positivity : 0 < 1/(2:ℝ)^k)
  have hl := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)
  filter_upwards [h,hl] with X hX hL
  change ‖(Real.log (X:ℝ))^(k:ℝ)‖ ≤ 1/(2:ℝ)^k*‖(X:ℝ)^ε‖ at hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _)] at hX
  have hl' : 1≤Real.log (X:ℝ) := hL
  calc _ ≤ (2*Real.log (X:ℝ))^k := pow_le_pow_left₀
          (by linarith only [hl']) (by linarith only [hl']) _
    _ = 2^k*(Real.log (X:ℝ))^k := mul_pow .. 
    _ ≤ 2^k*(1/2^k*(X:ℝ)^ε) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by field_simp

private theorem bounded_sieve {X D : ℕ} (hX : 1≤X) (hD : 0<D) (hDX : D^2≤X) :
    sieveBound (targetLength X) D ≤ 4*(X:ℝ)*(1+Real.log X) := by
  have hs : (D:ℝ)^2≤X := by exact_mod_cast hDX
  have hn : ((targetLength X:ℕ):ℝ) ≤ 3*(X:ℝ) := by
    exact_mod_cast (by unfold targetLength; omega : targetLength X ≤ 3*X)
  have hH := (harmonic_le_one_add_log (D^2)).trans (add_le_add_right
    (Real.log_le_log (Nat.cast_pos.mpr (pow_pos hD 2)) (Nat.cast_le.mpr hDX)) 1)
  have hL := Real.log_natCast_nonneg X
  unfold sieveBound
  calc _ ≤ 3*(X:ℝ)+(D:ℝ)^2*(1+Real.log X) :=
        add_le_add hn (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
    _ ≤ 3*(X:ℝ)+(X:ℝ)*(1+Real.log X) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hs (by linarith only [hL])) _
    _ ≤ _ := by nlinarith only [mul_nonneg (Nat.cast_nonneg X) hL]

private theorem pack_exponents {x : ℝ} (hx : 0<x) (ε θ : ℝ) :
    x*(x^(ε/4))^2*x^(ε/2)/(x^θ)^2=x^(1-2*θ+ε) := by
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
    mul_comm x (x^_),← Real.rpow_add_one hx.ne',← Real.rpow_add hx,← Real.rpow_sub hx]
  congr 1
  push_cast
  ring

/-- With a cutoff comparable to X^θ, every bounded sequence of genuine
right witnesses loses at most O(X^(1−2θ+ε)) target integers at the
six-form threshold. The bound is uniform in its support and sieve weights. -/
theorem exceptional_power {a θ ε : ℝ} (ha : 0<a) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop, ∀ (D Y : ℕ), 0<D → D^2≤X →
      (X:ℝ)^θ≤2*(Y:ℝ) → ∀ (w : ℕ→ℂ) (B : Fin (targetLength X)→ℂ),
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
      (∀ q, ‖B q‖≤1) →
      ((exceptions X D Y w B (a*(X:ℝ)/(1+Real.log X)^6)).card:ℝ) ≤
        K*(X:ℝ)^(1-2*θ+ε) := by
  obtain ⟨C,hC,hm⟩ := physical_mean_square (show 0<ε/4 by linarith)
  refine ⟨192*C^2/a^2,by positivity,?_⟩
  filter_upwards [logs_absorbed (show 0<ε/2 by linarith) 16,eventually_ge_atTop (1:ℕ)]
    with X hlog hX
  intro D Y hD hDX hY w B hw hsf hB
  let x : ℝ := X
  let L := 1+Real.log x
  have hx : 0<x := Nat.cast_pos.mpr (by omega)
  have hL : 0<L := by dsimp [L,x]; linarith only [Real.log_natCast_nonneg X]
  have hxt : 0<x^θ := Real.rpow_pos_of_pos hx θ
  have hYp : (0:ℝ)<Y := by dsimp [x] at hxt; linarith only [hY,hxt]
  have hDs : (D:ℝ)≤x := by
    change (D:ℝ) ≤ (X:ℝ)
    exact_mod_cast (show D≤X by nlinarith [Nat.one_le_iff_ne_zero.mpr hD.ne'])
  have hre : (D:ℝ)^(ε/4) ≤ x^(ε/4) :=
    Real.rpow_le_rpow (Nat.cast_nonneg D) hDs (by linarith)
  have hH : (harmonic D:ℝ) ≤ L := (harmonic_le_one_add_log D).trans
    (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hD) hDs) 1)
  have hi : 1/(Y:ℝ) ≤ 2/x^θ := (div_le_div_iff₀ hYp hxt).mpr (by simpa using hY)
  have hS := bounded_sieve hX hD hDX
  have hS₀ : 0 ≤ sieveBound (targetLength X) D := by
    have hH₀ : (0:ℝ)≤(harmonic (D^2):ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
    unfold sieveBound
    positivity
  have hH₀ : (0:ℝ)≤(harmonic D:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hCoeff : C*(D:ℝ)^(ε/4)*(1/(Y:ℝ))*(harmonic D:ℝ) ≤
      C*x^(ε/4)*(2/x^θ)*L :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hre hC.le) hi
      (by positivity) (by positivity)) hH hH₀ (by positivity)
  have hMass : (∑ q : Fin (targetLength X), ‖B q‖^2) ≤ 3*x := by
    calc _ ≤ ∑ _q : Fin (targetLength X), (1:ℝ)^2 :=
          sum_le_sum (fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hB q) 2)
      _ = (targetLength X:ℝ) := by simp
      _ ≤ _ := by
        change (targetLength X:ℝ) ≤ 3*(X:ℝ)
        exact_mod_cast (by unfold targetLength; omega : targetLength X≤3*X)
  have h1 := exceptional_card (fun n : Fin (targetLength X) => error X D Y w B n)
    (show 0≤a*x/L^6 by positivity)
  have h2 := hm (targetLength X) (targetLength X) D Y hD (Nat.cast_pos.mp hYp) w B hw hsf
  have h1' : ((exceptions X D Y w B (a*x/L^6)).card:ℝ)*(a*x/L^6)^2 ≤
      ∑ n : Fin (targetLength X), ‖error X D Y w B n‖^2 := by
    simpa only [exceptions] using h1
  have h3 := h1'.trans h2
  have h4 : ((exceptions X D Y w B (a*x/L^6)).card:ℝ)*(a*x/L^6)^2 ≤
      ((4*x*L)*(4*x*L)*(C*x^(ε/4)*(2/x^θ)*L)^2)*(3*x) :=
    h3.trans (mul_le_mul (mul_le_mul (mul_le_mul hS hS hS₀ (by positivity)) 
      (pow_le_pow_left₀ (by positivity) hCoeff 2) (sq_nonneg _) (by positivity))
      hMass (sum_nonneg (fun q _ => sq_nonneg _)) (by positivity))
  have hpos : 0<(a*x/L^6)^2 := by positivity
  apply (le_of_mul_le_mul_right · hpos)
  change _ ≤ (192*C^2/a^2*x^(1-2*θ+ε))*(a*x/L^6)^2
  calc _ ≤ _ := h4
    _ = (192*C^2/a^2*(x*(x^(ε/4))^2*L^16/(x^θ)^2))*(a*x/L^6)^2 := by
          field_simp [hL.ne',ha.ne',hxt.ne']
          ring
    _ ≤ (192*C^2/a^2*(x*(x^(ε/4))^2*x^(ε/2)/(x^θ)^2))*(a*x/L^6)^2 := by
      gcongr
    _ = _ := by rw [pack_exponents hx]

#print axioms exceptional_power

end
end Chen39FareyExceptional
