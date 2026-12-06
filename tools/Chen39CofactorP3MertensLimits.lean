import Chen39CofactorP3Mertens
import Chen39CofactorP3Radii

/-! Lower Mertens limits supplement the existing finite upper bounds. -/
namespace Chen39CofactorP3MertensLimits

open Finset Filter Chen39CofactorP3Mertens Chen39CofactorP4Hybrid
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open scoped Topology
noncomputable section

open private Chen39CofactorP3Mertens.linear_factor_pos
  Chen39CofactorP3Mertens.reciprocal_sum_le_log_inverse_product from Chen39CofactorP3Mertens

private def prefixError (n : ℕ) : ℝ :=
  primeReciprocalSum (n - 1) - (Real.log (Real.log (n : ℝ)) + mertensSecondConstant)

private theorem prefix_step {n : ℕ} (hn : 1 ≤ n) :
    primeReciprocalSum n = primeReciprocalSum (n - 1) +
      (if n.Prime then 1 / (n : ℝ) else 0) := by
  simp only [primeReciprocalSum, primesUpTo, Nat.sub_add_cancel hn, sum_filter, sum_range_succ]

private theorem error_tendsto {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (a C : ℝ) :
    Tendsto (fun X => C / (a * Real.log (B X : ℝ))) atTop (𝓝 0) := by
  have hLog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hB)
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => C / a) atTop (𝓝 (C/a))).mul
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hLog)
  simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_comm ((a:ℝ)⁻¹)] using h

private theorem prefixError_tendsto : Tendsto prefixError atTop (𝓝 0) := by
  obtain ⟨C,_,hM⟩ := mertensSecond
  have h₁ : Tendsto (fun n : ℕ => C / Real.log (n : ℝ)) atTop (𝓝 0) := by
    simpa only [id_eq, one_mul] using error_tendsto (B := id) tendsto_id 1 C
  have h₂ : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero_norm' ?_ (by simpa only [zero_add] using h₁.add h₂)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hM' : |primeReciprocalSum n - (Real.log (Real.log (n : ℝ)) + mertensSecondConstant)| ≤
      C / Real.log (n : ℝ) := by
    simpa only [Nat.floor_natCast] using hM (n : ℝ) (by exact_mod_cast hn)
  have hEndpoint : |(if n.Prime then 1 / (n : ℝ) else 0)| ≤ 1 / (n : ℝ) := by
    have h : 0 ≤ 1 / (n : ℝ) := by positivity
    split_ifs
    · rw [abs_of_nonneg h]
    · simpa only [abs_zero] using h
  rw [Real.norm_eq_abs]
  unfold prefixError
  have he : primeReciprocalSum (n - 1) - (Real.log (Real.log (n : ℝ)) + mertensSecondConstant) =
      (primeReciprocalSum n - (Real.log (Real.log (n : ℝ)) + mertensSecondConstant)) -
        (if n.Prime then 1 / (n : ℝ) else 0) := by
    rw [prefix_step (by omega : 1 ≤ n)]
    ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hM' hEndpoint)

private theorem interval_reciprocal_eq_prefix {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ intervalPrimes a b, 1 / (p : ℝ)) =
      primeReciprocalSum (b - 1) - primeReciprocalSum (a - 1) := by
  have hSub : primesUpTo (a - 1) ⊆ primesUpTo (b - 1) := by
    intro p hp
    exact mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hp).1,
      (mem_primesUpTo.mp hp).2.trans (Nat.sub_le_sub_right hab 1)⟩
  have hDiff : intervalPrimes a b = primesUpTo (b - 1) \ primesUpTo (a - 1) := by
    apply Finset.ext
    intro p
    simp only [mem_intervalPrimes, Finset.mem_sdiff, mem_primesUpTo]
    constructor
    · rintro ⟨hP,hL,hR⟩
      exact ⟨⟨hP,by omega⟩,fun h => by have := h.2; omega⟩
    · rintro ⟨⟨hP,hR⟩,hNot⟩
      have hL : ¬ p ≤ a - 1 := fun h => hNot ⟨hP,h⟩
      exact ⟨hP,by omega,by omega⟩
  rw [hDiff, Finset.sum_sdiff_eq_sub hSub]
  rfl

private theorem power_tends (a : ℕ) (ha : 0 < a) :
    Tendsto (fun B : ℕ => B^a) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop (max x 1)] with B hB
  have hB₀ : 0 < B := (le_max_right x 1).trans hB
  have hPow : B ≤ B^a := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB₀ (Nat.succ_le_of_lt ha)
  exact (le_max_left _ _).trans (hB.trans hPow)

private theorem loglog_power_sub {B lo hi : ℕ} (hB : 1 < B) (hlo : 0 < lo) (hhi : 0 < hi) :
    Real.log (Real.log ((B^hi : ℕ) : ℝ)) - Real.log (Real.log ((B^lo : ℕ) : ℝ)) =
      Real.log ((hi : ℝ) / (lo : ℝ)) := by
  have hLog : 0 < Real.log (B : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hB)
  have hLo : (lo : ℝ) ≠ 0 := (Nat.cast_pos.mpr hlo).ne'
  have hHi : (hi : ℝ) ≠ 0 := (Nat.cast_pos.mpr hhi).ne'
  simp only [Nat.cast_pow, Real.log_pow]
  rw [Real.log_mul hHi hLog.ne',Real.log_mul hLo hLog.ne',Real.log_div hHi hLo]
  ring

theorem prime_reciprocal_power_limit {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    {lo hi : ℕ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    Tendsto (fun X => ∑ p ∈ intervalPrimes (B X ^ lo) (B X ^ hi), 1 / (p : ℝ))
      atTop (𝓝 (Real.log ((hi : ℝ) / (lo : ℝ)))) := by
  let r := Real.log ((hi : ℝ) / (lo : ℝ))
  have h₁ := prefixError_tendsto.comp ((power_tends lo hlo).comp hB)
  have h₂ := prefixError_tendsto.comp ((power_tends hi (hlo.trans_le hhi)).comp hB)
  have hBoth : Tendsto (fun X => r + (prefixError (B X ^ hi) - prefixError (B X ^ lo)))
      atTop (𝓝 r) := by
    simpa only [Function.comp_apply, sub_zero, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).add (h₂.sub h₁)
  apply hBoth.congr'
  filter_upwards [hB.eventually_ge_atTop (2 : ℕ)] with X hX
  have ha : 1 ≤ B X ^ lo := one_le_pow₀ (by omega : 1 ≤ B X)
  have hab : B X ^ lo ≤ B X ^ hi := Nat.pow_le_pow_right (by omega) hhi
  rw [interval_reciprocal_eq_prefix ha hab]
  have hLog := loglog_power_sub (by omega : 1 < B X) hlo (hlo.trans_le hhi)
  unfold prefixError r
  linarith only [hLog]

theorem marked_reciprocal_power_limit {B : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    {lo hi : ℕ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    Tendsto (fun X => ∑ p ∈ intervalPrimes (B X ^ lo) (B X ^ hi), 1 / ((p : ℝ)-1))
      atTop (𝓝 (Real.log ((hi : ℝ) / (lo : ℝ)))) := by
  obtain ⟨C,_,hUp⟩ := finite_power_band_bounds
  let r := Real.log ((hi : ℝ) / (lo : ℝ))
  have hU : Tendsto (fun X => r + C / ((lo : ℝ)*Real.log (B X : ℝ))) atTop (𝓝 r) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).add (error_tendsto hB (lo : ℝ) C)
  refine (prime_reciprocal_power_limit hB hlo hhi).squeeze' hU ?_ ?_
  · refine Eventually.of_forall ?_
    intro X
    apply sum_le_sum
    intro p hp
    have hP := (mem_intervalPrimes.mp hp).1
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hP.two_le
    exact one_div_le_one_div_of_le (by linarith only [hp₂]) (by linarith)
  · filter_upwards [hB.eventually_ge_atTop (3 : ℕ)] with X hX
    exact (hUp (B X) lo hi hX hlo hhi).2

theorem band_density_power_limit {B y : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    {lo hi : ℕ} (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hy : ∀ᶠ X in atTop, y X < B X ^ lo) :
    Tendsto (fun X => bandDensity (y X) (B X ^ lo) / bandDensity (y X) (B X ^ hi))
      atTop (𝓝 ((hi : ℝ) / (lo : ℝ))) := by
  obtain ⟨C,_,hUp⟩ := finite_power_band_bounds
  let r := (hi : ℝ) / (lo : ℝ)
  have hr : 0 < r := div_pos (Nat.cast_pos.mpr (hlo.trans_le hhi)) (Nat.cast_pos.mpr hlo)
  have hL : Tendsto (fun X => Real.exp (∑ p ∈ intervalPrimes (B X ^ lo) (B X ^ hi),
      1 / ((p : ℝ)-1))) atTop (𝓝 r) := by
    have h := (Real.continuous_exp.continuousAt.tendsto :
      Tendsto Real.exp (𝓝 (Real.log r)) (𝓝 (Real.exp (Real.log r)))).comp
        (marked_reciprocal_power_limit hB hlo hhi)
    rw [Real.exp_log hr] at h
    exact h
  have hU : Tendsto (fun X => r*(1+C / ((lo : ℝ)*Real.log (B X : ℝ)))) atTop (𝓝 r) := by
    simpa only [add_zero,mul_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).mul
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
          (error_tendsto hB (lo : ℝ) C))
  refine hL.squeeze' hU ?_ ?_
  · filter_upwards [hB.eventually_ge_atTop (3 : ℕ),hy] with X hX hY
    have hBase : 0 < B X := by omega
    have hA : 2 < B X^lo := (by omega : 2 < B X).trans_le (by
      simpa only [pow_one] using Nat.pow_le_pow_right hBase (Nat.succ_le_of_lt hlo))
    rw [bandDensity_ratio_eq_inverse_interval hA hY (Nat.pow_le_pow_right hBase hhi)]
    have hP : ∀ p ∈ intervalPrimes (B X ^ lo) (B X ^ hi), 2 < p :=
      fun _ hp => hA.trans_le (mem_intervalPrimes.mp hp).2.1
    have h := Real.exp_le_exp.mpr (Chen39CofactorP3Mertens.reciprocal_sum_le_log_inverse_product hP)
    rwa [Real.exp_log (prod_pos (fun p hp =>
      inv_pos.mpr (Chen39CofactorP3Mertens.linear_factor_pos (hP p hp))))] at h
  · filter_upwards [hB.eventually_ge_atTop (3 : ℕ),hy] with X hX hY
    exact (hUp (B X) lo hi hX hlo hhi).1 (y X) hY

open Chen39CofactorP3Radii

theorem richert_row_limits {B y : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    (hy : ∀ᶠ X in atTop, y X < B X) (i : Fin 5) :
    Tendsto (fun X => bandDensity (y X) (upperCut (B X) i) / bandDensity (y X) (lowerCut (B X)))
      atTop (𝓝 (16 / (upperExp i : ℝ))) ∧
    Tendsto (fun X => ∑ p ∈ marks (B X) i, 1 / ((p : ℝ)-1))
      atTop (𝓝 (Real.log ((hiExp i : ℝ) / (loExp i : ℝ)))) := by
  constructor
  · have hCut : ∀ᶠ X in atTop, y X < B X ^ upperExp i := by
      filter_upwards [hB.eventually_ge_atTop (1 : ℕ),hy] with X hX hY
      exact hY.trans_le (by simpa only [pow_one] using
        Nat.pow_le_pow_right (show 0 < B X from hX) (upper_exp_pos i))
    simpa only [upperCut,lowerCut,Nat.cast_ofNat] using
      band_density_power_limit hB (show 0 < upperExp i from upper_exp_pos i)
        (upper_exp_lt_lower i).le hCut
  · exact marked_reciprocal_power_limit hB (by unfold loExp; omega)
      (by unfold loExp hiExp; omega)

#print axioms prime_reciprocal_power_limit
#print axioms marked_reciprocal_power_limit
#print axioms band_density_power_limit
#print axioms richert_row_limits

end
end Chen39CofactorP3MertensLimits
