import Chen39CofactorBVWeight

namespace Chen39MixedBV

open Finset Filter OAI.LargePrimeGaps GoldbachRoughFifth Chen39CofactorBVRows Chen39CofactorBVWeight
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped Classical Topology
noncomputable section

open private Chen39CofactorBVWeight.primeProduct_upper from Chen39CofactorBVWeight
open private Chen39CofactorPrimeSieve.log_neg_rpow_compare from Chen39CofactorPrimeSieve

private theorem prime_power_cost {θ : ℝ} (hθ : θ < 1/2) (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^θ →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (show 0 < (1/2-θ) by linarith)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (1/2-θ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have h20 : θ + 1/2 + (1/2-θ) = 1 := by ring
  calc
    _ ≤ ((N : ℝ)^θ) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^θ * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^θ * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(1/2-θ)) := by
      gcongr
    _ = ε * (((N : ℝ)^θ * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(1/2-θ)) := by ring
    _ = ε * N := by rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, h20, Real.rpow_one]

theorem divisor_moment (z k : ℕ) :
    let P := z.primesLE.prod id
    (∑ d ∈ P.divisors, (k : ℝ) ^ d.primeFactors.card / d) ≤ primeProduct z.primesLE ^ k := by
  intro P
  have hP : Squarefree P := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq)
    · exact fun p hp => (Nat.prime_of_mem_primesLE hp).squarefree
  have hPF : P.primeFactors = z.primesLE := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE hp)
  rw [MathlibNt.SieveTheory.LinearSieve.Internal.sum_divisors_eq_sum_primeFactors_powerset hP, hPF]
  calc
    _ = ∏ p ∈ z.primesLE, (1 + (k : ℝ) / p) := by
      rw [Finset.prod_one_add]
      apply sum_congr rfl
      intro s hs
      have hS (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp)
      have hFactors : (s.prod id).primeFactors = s := Nat.primeFactors_prod hS
      rw [hFactors, prod_div_distrib, prod_const]
      simp only [Nat.cast_prod, id_eq]
    _ ≤ primeProduct z.primesLE ^ k := by
      unfold primeProduct
      rw [← prod_pow]
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      have hSub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp₁
      calc
        1 + (k : ℝ) / p ≤ 1 + (k : ℝ) * (1 / ((p : ℝ) - 1)) := by
          gcongr
          rw [← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hSub (by linarith)
        _ ≤ _ := (one_add_mul_le_pow (a := 1 / ((p : ℝ) - 1))
          (by linarith only [one_div_nonneg.mpr hSub.le]) k).trans_eq (by ring)

/-- The two endpoints of the original cofactor window share one BV budget. -/
theorem total_class_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ Icc 1 ⌊(X : ℝ) ^ θ⌋₊, classError (X / 6) (7 * X / 40) m) ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  let gap := (1/2 - θ)/2
  let ξ := gap+θ
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hξ : ξ < 1/2 := by dsimp [ξ,gap]; linarith
  let b : ℝ := (A : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf ξ b hξ hb
  refine ⟨(2 * M + 1) * (2 : ℝ) ^ b, by positivity, ?_⟩
  have hLo : Tendsto (fun X : ℕ => X / 6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [eventually_ge_atTop (6 * l)] with X hX
    omega
  have hHi : Tendsto (fun X : ℕ => 7 * X / 40) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [eventually_ge_atTop (40 * l)] with X hX
    omega
  let hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hAPcut := ((tendsto_rpow_atTop hgap).comp
    (hCast.comp hLo)).eventually_ge_atTop ((7 : ℝ) ^ θ)
  filter_upwards [eventually_ge_atTop (480 : ℕ), (hCast.comp hLo).eventually hBV,
    (hCast.comp hHi).eventually hBV, prime_power_cost hhalf b 1 zero_lt_one, hAPcut,
    ((Real.tendsto_log_atTop).comp hCast).eventually_ge_atTop 1] with X hX hBVLo hBVHi hPower hAPcut hLog
  let D := ⌊(X : ℝ) ^ θ⌋₊
  let L := X / 6
  let U := 7 * X / 40
  let T := Real.log (X : ℝ)
  have hX₀ : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hT : 0 < T := zero_lt_one.trans_le hLog
  have hL₀ : 0 < (L : ℝ) := by dsimp [L]; exact_mod_cast (show 0 < X / 6 by omega)
  have hLX (y : ℕ) (hy : L ≤ y) : (X : ℝ) ≤ 7 * y := by
    have h : X ≤ 7 * y := by dsimp [L] at hy; omega
    exact_mod_cast h
  have hXX (y : ℕ) (hy : L ≤ y) : (X : ℝ) ≤ (y : ℝ) ^ 2 := by
    have hy₇ : 7 ≤ y := by dsimp [L] at hy; omega
    calc
      _ ≤ 7 * (y : ℝ) := hLX y hy
      _ ≤ (y : ℝ) ^ 2 := by rw [pow_two]; gcongr; exact_mod_cast hy₇
  have hD (y : ℕ) (hy : L ≤ y) : D ≤ ⌊(y : ℝ) ^ ξ⌋₊ := by
    have hy₀ : 0 < (y : ℝ) := hL₀.trans_le (Nat.cast_le.mpr hy)
    apply Nat.floor_mono
    calc
      _ ≤ (7 * (y : ℝ)) ^ θ := Real.rpow_le_rpow hX₀.le (hLX y hy) hθ.le
      _ = (7 : ℝ) ^ θ * (y : ℝ) ^ θ := Real.mul_rpow (by norm_num) hy₀.le
      _ ≤ (y : ℝ) ^ gap * (y : ℝ) ^ θ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hAPcut.trans (Real.rpow_le_rpow hL₀.le (Nat.cast_le.mpr hy) hgap.le)
      _ = _ := by rw [← Real.rpow_add hy₀]
  have hB (y : ℕ) (hy : L ≤ y) (hyX : y ≤ X)
      (he : (∑ m ∈ Icc 1 ⌊(y : ℝ) ^ ξ⌋₊, (endpointError y m : ℝ)) ≤
        M * (y : ℝ) * Real.log (y : ℝ) ^ (-b)) :
      (∑ m ∈ Icc 1 D, (endpointError y m : ℝ)) ≤ M * X * ((2 : ℝ) ^ b * T ^ (-b)) := by
    have hy₀ : 0 < (y : ℝ) := hL₀.trans_le (Nat.cast_le.mpr hy)
    have h := Real.log_le_log hX₀ (hXX y hy)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    have hcompare := Chen39CofactorPrimeSieve.log_neg_rpow_compare (by linarith only [show T = Real.log (X : ℝ) from rfl,
      hT, h] : 0 < Real.log (y : ℝ)) hT (by simpa only [T] using h) hb
    calc
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (hD y hy))
        (fun m _ _ => (endpointError y m).coe_nonneg)).trans he
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hyX) hM.le) hcompare
        (Real.rpow_nonneg (Real.log_natCast_nonneg _) _) (by positivity)
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hUX : U ≤ X := by dsimp [U]; omega
  have h1 := hB L le_rfl (hLU.trans hUX) hBVLo
  have h2 := hB U hLU hUX hBVHi
  have h3 := hPower D (Nat.floor_le (Real.rpow_nonneg hX₀.le _))
  simp only [one_mul] at h3
  have h4 : (D : ℝ) * (Chebyshev.psi U - Chebyshev.theta U) ≤ (X : ℝ) * ((2 : ℝ) ^ b * T ^ (-b)) := by
    have hP : Chebyshev.psi U - Chebyshev.theta U ≤ Chebyshev.psi X - Chebyshev.theta X := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      simp only [Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset_filter _ (Ioc_subset_Ioc_right hUX)
      · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    calc
      _ ≤ _ := (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg D)).trans h3
      _ ≤ _ := by
        rw [Real.rpow_neg hT.le, div_eq_mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb.le,
          hX₀]) (by positivity)
  change (∑ m ∈ Icc 1 D, classError L U m) ≤ _
  simp only [classError, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc
    _ ≤ ((2 * M + 1) * (2 : ℝ) ^ b) * (X : ℝ) * T ^ (-b) := by
      linarith only [h1, h2, h4]
    _ ≤ _ := by
      have hTexp : T ^ A ≤ T ^ b := by
        rw [show b = (A : ℝ) + 1 from rfl, Real.rpow_add hT, Real.rpow_natCast, Real.rpow_one]
        exact le_mul_of_one_le_right (pow_nonneg hT.le A) hLog
      rw [Real.rpow_neg hT.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hT A) hTexp

set_option maxHeartbeats 1000000 in
/-- Arbitrary fixed root multiplicity at every squarefree modulus of sub-half level. -/
theorem weighted_class_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (r A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ θ⌋₊ W,
        (r : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (W * d)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C₁, hC₁, hAP⟩ := total_class_error hθ hhalf (2 * A + (r^2+1))
  obtain ⟨C₂, hC₂, hPoint⟩ := classError_trivial_uniform
  obtain ⟨K, hK, hKP⟩ := Chen39CofactorBVWeight.primeProduct_upper
  let H := C₂ * K ^ (r^2)
  let B := 1 + C₁ * H
  have hH : 0 < H := by dsimp [H]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (480 : ℕ), hAP,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with X hX hAP hLog z hz W hW
  let D := ⌊(X : ℝ) ^ θ⌋₊
  let S := bvModuli z D W
  let E := classError (X / 6) (7 * X / 40)
  let T := Real.log (X : ℝ)
  have hT : 0 < T := zero_lt_one.trans_le hLog
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hW₁ : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hD : (D : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hX₁ hhalf.le)
  have hdpos (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hDW (d : ℕ) (hd : d ∈ S) : W * d ≤ D := (mem_filter.mp hd).2
  have hS : S.image (W * ·) ⊆ Icc 1 D := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos hW (hdpos d hd), hDW d hd⟩
  have hE (m : ℕ) : 0 ≤ E m := classError_nonneg ..
  have hSum : (∑ d ∈ S, E (W * d)) ≤ C₁ * (X : ℝ) / T ^ (2 * A + (r^2+1)) := by
    rw [← sum_image (f := E) (g := (W * ·)) (fun d _ e _ h => Nat.eq_of_mul_eq_mul_left hW h)]
    exact (sum_le_sum_of_subset_of_nonneg hS (fun m _ _ => hE m)).trans hAP
  have hSub : z.primesLE ⊆ X.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hz, Nat.prime_of_mem_primesLE hp⟩
  have hV : primeProduct z.primesLE ≤ K * T := by
    apply le_trans _ (hKP X hLog)
    unfold primeProduct
    apply prod_le_prod_of_subset_of_one_le₀ hSub
    · intro p hp
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      positivity
    · intro p hp _
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr hp₁.le))
  have hMom : (∑ d ∈ S, ((r : ℝ) ^ d.primeFactors.card)^2 * E (W * d)) ≤
      H * (X : ℝ) * T ^ (r^2+1) := by
    calc
      _ ≤ ∑ d ∈ S, ((r^2:ℕ) : ℝ) ^ d.primeFactors.card * (C₂ * (X : ℝ) * T / d) := by
        apply sum_le_sum
        intro d hd
        rw [← pow_mul, mul_comm d.primeFactors.card, pow_mul, show (r : ℝ)^2 = ((r^2:ℕ):ℝ) by norm_cast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp := hPoint X (X / 6) (7 * X / 40) (W * d) (by omega) (by omega) (by omega) hLog
          (Nat.mul_pos hW (hdpos d hd)) ((Nat.cast_le.mpr (hDW d hd)).trans hD)
        apply hp.trans
        apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (hdpos d hd))
        rw [Nat.cast_mul]
        exact le_mul_of_one_le_left (Nat.cast_nonneg d) hW₁
      _ = (C₂ * (X : ℝ) * T) * ∑ d ∈ S, ((r^2:ℕ) : ℝ) ^ d.primeFactors.card / d := by
        rw [mul_sum]
        exact sum_congr rfl (fun d _ => by ring)
      _ ≤ (C₂ * (X : ℝ) * T) * primeProduct z.primesLE ^ (r^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => by positivity)).trans
          (divisor_moment z (r^2))
      _ ≤ (C₂ * (X : ℝ) * T) * (K * T) ^ (r^2) := by
        have h0 := zero_le_one.trans (product_one_le z.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hV _) (by positivity)
      _ = _ := by dsimp [H]; ring
  have hBoth := (Chen39NonuniformCofactor.weighted_error_cauchy S (E ∘ (W * ·))
    (fun d => (r : ℝ) ^ d.primeFactors.card) (fun d _ => hE (W * d))).trans
    (mul_le_mul hSum hMom (sum_nonneg (fun d _ => mul_nonneg (sq_nonneg _) (hE (W * d))))
      (by positivity))
  have hScale : (C₁ * (X : ℝ) / T ^ (2 * A + (r^2+1))) * (H * (X : ℝ) * T ^ (r^2+1)) =
      (C₁ * H) * ((X : ℝ) / T ^ A) ^ 2 := by
    rw [pow_add, mul_comm 2 A, pow_mul]
    field_simp [(pow_pos hT A).ne', (pow_pos hT (r^2+1)).ne']
  have hSquare : (C₁ * H) * ((X : ℝ) / T ^ A) ^ 2 ≤ (B * (X : ℝ) / T ^ A) ^ 2 := by
    have h0 : C₁ * H ≤ B ^ 2 := by dsimp [B]; nlinarith only [mul_pos hC₁ hH, sq_nonneg (C₁ * H)]
    calc
      _ ≤ B ^ 2 * ((X : ℝ) / T ^ A) ^ 2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
      _ = _ := by ring
  have hResult := (hBoth.trans_eq hScale).trans hSquare
  change (∑ d ∈ S, (r : ℝ) ^ d.primeFactors.card * E (W * d)) ≤ B * (X : ℝ) / T ^ A
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hResult

#print axioms total_class_error
#print axioms weighted_class_error

end
end Chen39MixedBV

