import Chen39PrimeQSelbergPhysical
import Conjectures.Goldbach.ReflectedLowerTailDensity

/-! The exact Mertens normalization on the physical narrow-level Selberg band. -/

namespace Chen39PrimeQSelbergMertens

open Finset Filter Asymptotics
open Chen39PrimeQSelbergFinite Chen39PrimeQSelbergHarmonic Chen39PrimeQSelbergPhysical
open scoped BigOperators Topology Classical
noncomputable section

theorem lowEuler_floor_mul_log :
    Tendsto (fun y : ℝ => lowEuler ⌊y⌋₊ * Real.log y) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h₀ : Tendsto GoldbachMertensSource.E₃ atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp GoldbachMertensSource.E₃.bound'
  have he := (Real.continuous_exp.continuousAt.tendsto.comp h₀)
  rw [Real.exp_zero] at he
  have hh := (tendsto_const_nhds (x := Real.exp (-Real.eulerMascheroniConstant))).mul he
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  have hset : (⌊y⌋₊ : ℕ).primesLE = ((Ioc 0 ⌊y⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  rw [lowEuler, euler, hset, GoldbachMertensSource.prod_one_minus_div_prime_eq hy]
  exact (div_mul_cancel₀ _ (Real.log_pos hy).ne').symm

theorem lowEuler_floor_rpow_mul_log {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun X : ℕ => lowEuler ⌊(X:ℝ)^β⌋₊ * Real.log X) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant)/β)) := by
  have hp := (_root_.tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ((lowEuler_floor_mul_log.comp hp).div_const β).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
  have hX' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change (lowEuler ⌊(X:ℝ)^β⌋₊*Real.log ((X:ℝ)^β))/β =
    lowEuler ⌊(X:ℝ)^β⌋₊ * Real.log X
  rw [Real.log_rpow hX']
  field_simp [hβ.ne']

private theorem cutoff_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun X : ℕ => ⌊(X:ℝ)^β⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((_root_.tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem physical_scalar_limit {κ a c : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun X : ℕ =>
      (1-10/((⌊(X:ℝ)^κ⌋₊:ℕ):ℝ)) *
        (lowEuler ⌊(X:ℝ)^a⌋₊ * Real.log X) *
        (lowEuler ⌊(X:ℝ)^c⌋₊ * Real.log X)^2 /
          Real.exp (22/((⌊(X:ℝ)^κ⌋₊:ℕ):ℝ))) atTop
      (𝓝 (Real.exp (-3*Real.eulerMascheroniConstant)/(a*c^2))) := by
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (cutoff_atTop hκ)
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hz
  have h10 : Tendsto (fun X : ℕ => 1-10/((⌊(X:ℝ)^κ⌋₊:ℕ):ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (hinv.const_mul 10)
  have h22 : Tendsto (fun X : ℕ => Real.exp (22/((⌊(X:ℝ)^κ⌋₊:ℕ):ℝ))) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hinv.const_mul (22:ℝ))
    rw [mul_zero, Real.exp_zero] at h
    exact h.congr' (Filter.Eventually.of_forall fun X => by rfl)
  have hT := ((h10.mul (lowEuler_floor_rpow_mul_log ha)).mul
    ((lowEuler_floor_rpow_mul_log hc).pow 2)).div h22 one_ne_zero
  have hval : Real.exp (-Real.eulerMascheroniConstant)/a*
      (Real.exp (-Real.eulerMascheroniConstant)/c)^2 =
      Real.exp (-3*Real.eulerMascheroniConstant)/(a*c^2) := by
    have hE : Real.exp (-Real.eulerMascheroniConstant)^3 =
        Real.exp (-3*Real.eulerMascheroniConstant) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [div_pow, div_mul_div_comm, ← pow_succ', hE]
  rw [one_mul, div_one, hval] at hT
  exact hT.congr' (Filter.Eventually.of_forall fun _ => rfl)

/-- The physical denominator bound holds for every sufficiently large integer
scale and simultaneously for all half-levels (bin[b_0,c]). Removal of
marks above the radius is uniform. -/
theorem physical_narrow_probability_eventually {κ a c b₀ : ℝ}
    (hκ : 0 < κ) (hκb : κ < b₀) (hbc : b₀ ≤ c) (hca : c ≤ a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℝ, b₀ ≤ b → b ≤ c →
      ∀ (s : BoundingSieve) (L : Finset ℕ),
        s.prodPrimes.primeFactors = highPrimes ⌊(X:ℝ)^κ⌋₊ ⌊(X:ℝ)^a⌋₊ \ L →
        Disjoint L (⌊(X:ℝ)^b⌋₊:ℕ).primesLE →
        (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = threeProfile ⌊(X:ℝ)^c⌋₊ p) →
        (Real.exp (-3*Real.eulerMascheroniConstant)/(a*c^2)-ε) * (b^3/6) ≤
          probability s.prodPrimes.primeFactors (fun p => s.nu p)
            (fun B => (∏ p ∈ B, p) ≤ ⌊(X:ℝ)^b⌋₊) := by
  have hb₀ : 0 < b₀ := hκ.trans hκb
  have hc := hb₀.trans_le hbc
  have ha := hc.trans_le hca
  have hT := (tendsto_order.mp (physical_scalar_limit hκ ha hc)).1
    (Real.exp (-3*Real.eulerMascheroniConstant)/(a*c^2)-ε) (by linarith)
  have hZ := (cutoff_atTop hκ).eventually (eventually_ge_atTop (10:ℕ))
  filter_upwards [hT,hZ,eventually_ge_atTop (1:ℕ)] with X hTX hZX hX
  intro b hb hbc' s L hs hL hg
  have hX' : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hXpos := zero_lt_one.trans_le hX'
  have hY : 1 ≤ (X:ℝ)^b := Real.one_le_rpow hX' (hb₀.trans_le hb).le
  have hZY : ⌊(X:ℝ)^κ⌋₊ ≤ ⌊(X:ℝ)^b⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX' (hκb.le.trans hb))
  have hYC : ⌊(X:ℝ)^b⌋₊ ≤ ⌊(X:ℝ)^c⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX' hbc')
  have hCA : ⌊(X:ℝ)^c⌋₊ ≤ ⌊(X:ℝ)^a⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX' hca)
  refine (mul_le_mul_of_nonneg_right hTX.le (by have := hb₀.trans_le hb; positivity)).trans_eq
    ?_ |>.trans (probability_ge_physical_log_cube s hY hZX hZY hYC hCA L hs hL hg)
  rw [Real.log_rpow hXpos]
  ring

/-- The true-prime (q) certificate uses (2bin[.0036,.0038]) for
its common-band part, with cutoffs (.091) and (.0019). -/
theorem prime_q_lowest_band_probability {κ : ℝ} (hκ : 0 < κ) (hκb : κ < 9/5000)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℝ, 9/5000 ≤ b → b ≤ 19/10000 →
      ∀ (s : BoundingSieve) (L : Finset ℕ),
        s.prodPrimes.primeFactors = highPrimes ⌊(X:ℝ)^κ⌋₊ ⌊(X:ℝ)^(91/1000:ℝ)⌋₊ \ L →
        Disjoint L (⌊(X:ℝ)^b⌋₊:ℕ).primesLE →
        (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = threeProfile ⌊(X:ℝ)^(19/10000:ℝ)⌋₊ p) →
        (Real.exp (-3*Real.eulerMascheroniConstant)/((91/1000)*(19/10000)^2)-ε) *
          (b^3/6) ≤ probability s.prodPrimes.primeFactors (fun p => s.nu p)
            (fun B => (∏ p ∈ B, p) ≤ ⌊(X:ℝ)^b⌋₊) :=
  physical_narrow_probability_eventually hκ hκb (by norm_num) (by norm_num) hε

open ArithmeticFunction
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- An upper bound with the genuine window density and the divisor-weighted
remainder throughout the short-level range of the true-prime certificate. -/
theorem prime_q_lowest_band_siftedSum {κ : ℝ} (hκ : 0 < κ) (hκb : κ < 9/5000)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ b : ℝ, 9/5000 ≤ b → b ≤ 19/10000 →
      ∀ (s : BoundingSieve) (L : Finset ℕ),
        s.prodPrimes.primeFactors = highPrimes ⌊(X:ℝ)^κ⌋₊ ⌊(X:ℝ)^(91/1000:ℝ)⌋₊ \ L →
        (∀ p ∈ L, (X:ℝ)^(19/10000:ℝ) < p) →
        (∀ p ∈ s.prodPrimes.primeFactors, s.nu p = threeProfile ⌊(X:ℝ)^(19/10000:ℝ)⌋₊ p) →
        0 ≤ s.totalMass →
        s.siftedSum ≤ s.totalMass * euler s.prodPrimes.primeFactors (fun p => s.nu p) /
          ((Real.exp (-3*Real.eulerMascheroniConstant)/((91/1000)*(19/10000)^2)/(1+η)) *
            (b^3/6)) + ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ ⌊(X:ℝ)^b⌋₊^2),
              (3:ℝ)^cardDistinctFactors m * |s.rem m| := by
  let C := Real.exp (-3*Real.eulerMascheroniConstant)/((91/1000)*(19/10000)^2)
  have hC : 0 < C := div_pos (Real.exp_pos _) (by norm_num)
  have hη' : 1 < 1+η := by linarith
  have hε : 0 < C - C/(1+η) := sub_pos.mpr (div_lt_self hC hη')
  have hh := prime_q_lowest_band_probability hκ hκb hε
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with X hX hX₁
  intro b hb hc s L hs hL hg hnon
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX₁
  have hb₀ : 0 < b := (by norm_num : (0:ℝ)<9/5000).trans_le hb
  have hbX : 1 ≤ (X:ℝ)^b := Real.one_le_rpow hXr hb₀.le
  have hR : 1 ≤ ⌊(X:ℝ)^b⌋₊ := Nat.le_floor (by simpa using hbX)
  have hdl : Disjoint L (⌊(X:ℝ)^b⌋₊:ℕ).primesLE := by
    apply Finset.disjoint_left.mpr
    intro p hp₁ hp₂
    have hpx : (p:ℝ) ≤ (X:ℝ)^b := (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp₂).1).trans
      (Nat.floor_le (zero_le_one.trans hbX))
    exact (not_lt_of_ge (hpx.trans (Real.rpow_le_rpow_of_exponent_le hXr hc))) (hL p hp₁)
  have hv := hX b hb hc s L hs hdl hg
  change (C - (C - C/(1+η))) * (b^3/6) ≤ _ at hv
  rw [sub_sub_cancel] at hv
  have hc₀ : 0 < (C/(1+η))*(b^3/6) :=
    mul_pos (div_pos hC (zero_lt_one.trans hη')) (div_pos (pow_pos hb₀ 3) (by norm_num))
  exact (siftedSum_le_of_probability s hR hnon hc₀ hv).trans
    (add_le_add le_rfl (errSum_le_weighted s hR))

#print axioms lowEuler_floor_mul_log
#print axioms physical_narrow_probability_eventually
#print axioms prime_q_lowest_band_probability
#print axioms prime_q_lowest_band_siftedSum

end
end Chen39PrimeQSelbergMertens
