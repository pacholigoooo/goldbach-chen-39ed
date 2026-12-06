import Chen39CofactorBVRows
import Chen39CofactorDensityScale
import Chen39NonuniformCofactor

namespace Chen39CofactorBVWeight

open Finset Filter OAI.LargePrimeGaps GoldbachRoughFifth Chen39CofactorBVRows
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped Classical Topology
noncomputable section

private theorem endpointError_trivial {T X m : ℕ} (hT : 1 ≤ T) (hTX : T ≤ X)
    (hm : 0 < m) (hmX : m ≤ X) :
    (endpointError T m : ℝ) ≤ 2 * ((X : ℝ) / m) * Real.log X + (X : ℝ) / m.totient := by
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmφ : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hLog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hTop : 0 ≤ 2 * ((X : ℝ) / m) * Real.log X + (X : ℝ) / m.totient := by positivity
  change (endpointError T m : ℝ) ≤ ((⟨_, hTop⟩ : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold endpointError
  apply Finset.sup_le
  intro c hc
  split_ifs
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mk, Nat.floor_natCast]
    unfold residuePrefix residueSlice
    let S := (Ioc 0 T).filter (fun a => a % m = c)
    have hCard : (S.card : ℝ) ≤ (T : ℝ) / m + 1 := by
      have hS : S = (Icc 1 T).filter (fun u => u ≡ c [MOD m]) := by
        ext u
        simp only [S, mem_filter, mem_Ioc, mem_Icc, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hc)]
        omega
      rw [hS]
      have h := (abs_le.mp (Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc
        m c 1 T hm hT)).2
      have hLen : T - 1 + 1 = T := Nat.sub_add_cancel hT
      rw [hLen] at h
      linarith only [h]
    have hu (u : ℕ) (hu : u ∈ S) : ArithmeticFunction.vonMangoldt u ≤ Real.log X :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp (mem_filter.mp hu).1).1)
          (Nat.cast_le.mpr ((mem_Ioc.mp (mem_filter.mp hu).1).2.trans hTX)))
    have hSum : (∑ u ∈ S, ArithmeticFunction.vonMangoldt u) ≤
        2 * ((X : ℝ) / m) * Real.log X := by
      calc
        _ ≤ ∑ _u ∈ S, Real.log X := sum_le_sum hu
        _ = (S.card : ℝ) * Real.log X := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((T : ℝ) / m + 1) * Real.log X := mul_le_mul_of_nonneg_right hCard hLog
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hLog
          have ht := div_le_div_of_nonneg_right (Nat.cast_le.mpr hTX) hm₀.le
          have ho : 1 ≤ (X : ℝ) / m := (le_div_iff₀ hm₀).mpr (by rw [one_mul]; exact_mod_cast hmX)
          linarith only [ht, ho]
    change |(∑ u ∈ S, ArithmeticFunction.vonMangoldt u) - (T : ℝ) / m.totient| ≤ _
    apply (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hmφ.le)]
    exact add_le_add hSum (div_le_div_of_nonneg_right (Nat.cast_le.mpr hTX) hmφ.le)
  · exact bot_le

open private ChenSquareSample.WindowModel.ratio_product from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem primeProduct_upper : ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    primeProduct X.primesLE ≤ K * Real.log X := by
  obtain ⟨C, hC, h⟩ := prime_product_band
  refine ⟨3 * C, by linarith, ?_⟩
  intro X hLog
  have hX : 1 ≤ (X : ℝ) := by
    by_contra! h
    linarith only [Real.log_nonpos (Nat.cast_nonneg X) h.le, hLog]
  have hLog' := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ) + 1)
    (show (X : ℝ) + 1 ≤ 2 * X by linarith)
  rw [Real.log_mul (by norm_num) (by positivity : (X : ℝ) ≠ 0)] at hLog'
  have hBand := h X 0 (Nat.zero_le X)
  simp at hBand
  exact hBand.trans (by nlinarith only [hC, hLog, hLog', Real.log_two_lt_d9])

theorem classError_trivial_uniform : ∃ C : ℝ, 0 < C ∧ ∀ X L U m : ℕ,
    1 ≤ L → L ≤ U → U ≤ X → 1 ≤ Real.log (X : ℝ) → 0 < m →
    (m : ℝ) ≤ Real.sqrt X → classError L U m ≤ C * (X : ℝ) * Real.log X / m := by
  obtain ⟨K, hK, hPr⟩ := primeProduct_upper
  refine ⟨6 + 2 * K, by linarith, ?_⟩
  intro X L U m hL hLU hUX hLog hm hM
  have hX₁ : (1 : ℝ) ≤ X := by
    by_contra! h
    linarith only [Real.log_nonpos (Nat.cast_nonneg X) h.le, hLog]
  have hSqrtX : Real.sqrt (X : ℝ) ≤ X := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one (X : ℝ)]
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1:ℝ)/2 ≤ 1))
  have hmx : m ≤ X := Nat.cast_le.mp (hM.trans hSqrtX)
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM' : Real.sqrt (X : ℝ) ≤ (X : ℝ) / m := by
    apply (le_div_iff₀ hm₀).mpr
    exact (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)).trans_eq
      (by rw [← pow_two, Real.sq_sqrt (Nat.cast_nonneg X)])
  have hSub : m.primeFactors ⊆ X.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).trans hmx,
      Nat.prime_of_mem_primeFactors hp⟩
  have hProd : primeProduct m.primeFactors ≤ primeProduct X.primesLE := by
    unfold primeProduct
    apply prod_le_prod_of_subset_of_one_le₀ hSub
    · intro p hp
      have hp₁ : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
      positivity
    · intro p hp _
      have hp₁ : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      exact le_add_of_nonneg_right (one_div_nonneg.mpr (sub_nonneg.mpr hp₁.le))
  have hPhi : (X : ℝ) / m.totient ≤ K * ((X : ℝ) / m) * Real.log X := by
    calc
      _ = ((X : ℝ) / m) * ((m : ℝ) / m.totient) := by field_simp
      _ ≤ ((X : ℝ) / m) * (K * Real.log X) := by
        rw [ChenSquareSample.WindowModel.ratio_product hm]
        exact mul_le_mul_of_nonneg_left (hProd.trans (hPr X hLog)) (by positivity)
      _ = _ := by ring
  have hU := endpointError_trivial (hL.trans hLU) hUX hm hmx
  have hL' := endpointError_trivial hL (hLU.trans hUX) hm hmx
  have hGap : Chebyshev.psi U - Chebyshev.theta U ≤ 2 * ((X : ℝ) / m) * Real.log X := by
    calc
      _ ≤ 2 * Real.sqrt (U : ℝ) * Real.log U := Chebyshev.psi_sub_theta_le (by exact_mod_cast hL.trans hLU)
      _ ≤ 2 * ((X : ℝ) / m) * Real.log X := by
        have hS := (Real.sqrt_le_sqrt (Nat.cast_le.mpr hUX)).trans hM'
        have hL := Real.log_le_log (Nat.cast_pos.mpr (show 0 < U by omega)) (Nat.cast_le.mpr hUX)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hL
          (Real.log_natCast_nonneg U) (by positivity)
  calc
    classError L U m ≤ (6 + 2 * K) * ((X : ℝ) / m) * Real.log X := by
      unfold classError
      nlinarith only [hU, hL', hGap, hPhi]
    _ = _ := by ring

private theorem root_square_moment (z : ℕ) :
    let P := z.primesLE.prod id
    (∑ d ∈ P.divisors, (25 : ℝ) ^ d.primeFactors.card / d) ≤ primeProduct z.primesLE ^ 25 := by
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
    _ = ∏ p ∈ z.primesLE, (1 + (25 : ℝ) / p) := by
      rw [Finset.prod_one_add]
      apply sum_congr rfl
      intro s hs
      have hS (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp)
      have hFactors : (s.prod id).primeFactors = s := Nat.primeFactors_prod hS
      rw [hFactors, prod_div_distrib, prod_const]
      simp only [Nat.cast_prod, id_eq]
    _ ≤ primeProduct z.primesLE ^ 25 := by
      unfold primeProduct
      rw [← prod_pow]
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
      have hSub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp₁
      calc
        1 + (25 : ℝ) / p ≤ 1 + (25 : ℝ) * (1 / ((p : ℝ) - 1)) := by
          gcongr
          rw [← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hSub (by linarith)
        _ ≤ _ := (one_add_mul_le_pow (a := 1 / ((p : ℝ) - 1))
          (by linarith only [one_div_nonneg.mpr hSub.le]) 25).trans_eq (by ring)

open private Chen39CofactorPrimeSieve.log_neg_rpow_compare from Chen39CofactorPrimeSieve

/-- The two endpoints of the original cofactor window share one BV budget. -/
theorem eventually_total_class_error (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop,
      (∑ m ∈ Icc 1 ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊, classError (X / 6) (7 * X / 40) m) ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  let b : ℝ := (A : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (19 / 40) b (by norm_num) hb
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
  have hAPcut := ((tendsto_rpow_atTop (show 0 < (1 / 40 : ℝ) by norm_num)).comp
    (hCast.comp hLo)).eventually_ge_atTop ((7 : ℝ) ^ (9 / 20 : ℝ))
  filter_upwards [eventually_ge_atTop (480 : ℕ), (hCast.comp hLo).eventually hBV,
    (hCast.comp hHi).eventually hBV, eventually_bvPrimePower_cost b 1 zero_lt_one, hAPcut,
    ((Real.tendsto_log_atTop).comp hCast).eventually_ge_atTop 1] with X hX hBVLo hBVHi hPower hAPcut hLog
  let D := ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊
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
  have hD (y : ℕ) (hy : L ≤ y) : D ≤ ⌊(y : ℝ) ^ (19 / 40 : ℝ)⌋₊ := by
    have hy₀ : 0 < (y : ℝ) := hL₀.trans_le (Nat.cast_le.mpr hy)
    apply Nat.floor_mono
    calc
      _ ≤ (7 * (y : ℝ)) ^ (9 / 20 : ℝ) := Real.rpow_le_rpow hX₀.le (hLX y hy) (by norm_num)
      _ = (7 : ℝ) ^ (9 / 20 : ℝ) * (y : ℝ) ^ (9 / 20 : ℝ) := Real.mul_rpow (by norm_num) hy₀.le
      _ ≤ (y : ℝ) ^ (1 / 40 : ℝ) * (y : ℝ) ^ (9 / 20 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hAPcut.trans (Real.rpow_le_rpow hL₀.le (Nat.cast_le.mpr hy) (by norm_num))
      _ = _ := by rw [← Real.rpow_add hy₀]; norm_num
  have hB (y : ℕ) (hy : L ≤ y) (hyX : y ≤ X)
      (he : (∑ m ∈ Icc 1 ⌊(y : ℝ) ^ (19 / 40 : ℝ)⌋₊, (endpointError y m : ℝ)) ≤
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

def bvModuli (z D W : ℕ) : Finset ℕ := ((z.primesLE.prod id).divisors).filter (fun d => W * d ≤ D)

set_option maxHeartbeats 1000000 in
/-- Weighted BV for simultaneous tests of at most five reduced residues
at every prime divisor, with modulus multiplicity paid by a finite Euler product. -/
theorem eventually_weighted_class_error (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℕ in atTop, ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊ W,
        (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (W * d)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C₁, hC₁, hAP⟩ := eventually_total_class_error (2 * A + 26)
  obtain ⟨C₂, hC₂, hPoint⟩ := classError_trivial_uniform
  obtain ⟨K, hK, hKP⟩ := primeProduct_upper
  let H := C₂ * K ^ 25
  let B := 1 + C₁ * H
  have hH : 0 < H := by dsimp [H]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [eventually_ge_atTop (480 : ℕ), hAP,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with X hX hAP hLog z hz W hW
  let D := ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊
  let S := bvModuli z D W
  let E := classError (X / 6) (7 * X / 40)
  let T := Real.log (X : ℝ)
  have hT : 0 < T := zero_lt_one.trans_le hLog
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hW₁ : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hD : (D : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
  have hdpos (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hDW (d : ℕ) (hd : d ∈ S) : W * d ≤ D := (mem_filter.mp hd).2
  have hS : S.image (W * ·) ⊆ Icc 1 D := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos hW (hdpos d hd), hDW d hd⟩
  have hE (m : ℕ) : 0 ≤ E m := classError_nonneg ..
  have hSum : (∑ d ∈ S, E (W * d)) ≤ C₁ * (X : ℝ) / T ^ (2 * A + 26) := by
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
  have hMom : (∑ d ∈ S, ((5 : ℝ) ^ d.primeFactors.card)^2 * E (W * d)) ≤
      H * (X : ℝ) * T ^ 26 := by
    calc
      _ ≤ ∑ d ∈ S, (25 : ℝ) ^ d.primeFactors.card * (C₂ * (X : ℝ) * T / d) := by
        apply sum_le_sum
        intro d hd
        rw [← pow_mul, mul_comm d.primeFactors.card, pow_mul, show (5 : ℝ)^2 = 25 by norm_num]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp := hPoint X (X / 6) (7 * X / 40) (W * d) (by omega) (by omega) (by omega) hLog
          (Nat.mul_pos hW (hdpos d hd)) ((Nat.cast_le.mpr (hDW d hd)).trans hD)
        apply hp.trans
        apply div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (hdpos d hd))
        rw [Nat.cast_mul]
        exact le_mul_of_one_le_left (Nat.cast_nonneg d) hW₁
      _ = (C₂ * (X : ℝ) * T) * ∑ d ∈ S, (25 : ℝ) ^ d.primeFactors.card / d := by
        rw [mul_sum]
        exact sum_congr rfl (fun d _ => by ring)
      _ ≤ (C₂ * (X : ℝ) * T) * primeProduct z.primesLE ^ 25 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => by positivity)).trans
          (root_square_moment z)
      _ ≤ (C₂ * (X : ℝ) * T) * (K * T) ^ 25 := by
        have h0 := zero_le_one.trans (product_one_le z.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hV _) (by positivity)
      _ = _ := by dsimp [H]; ring
  have hBoth := (Chen39NonuniformCofactor.weighted_error_cauchy S (E ∘ (W * ·))
    (fun d => (5 : ℝ) ^ d.primeFactors.card) (fun d _ => hE (W * d))).trans
    (mul_le_mul hSum hMom (sum_nonneg (fun d _ => mul_nonneg (sq_nonneg _) (hE (W * d))))
      (by positivity))
  have hScale : (C₁ * (X : ℝ) / T ^ (2 * A + 26)) * (H * (X : ℝ) * T ^ 26) =
      (C₁ * H) * ((X : ℝ) / T ^ A) ^ 2 := by
    rw [pow_add, mul_comm 2 A, pow_mul]
    field_simp [(pow_pos hT A).ne', (pow_pos hT 26).ne']
  have hSquare : (C₁ * H) * ((X : ℝ) / T ^ A) ^ 2 ≤ (B * (X : ℝ) / T ^ A) ^ 2 := by
    have h0 : C₁ * H ≤ B ^ 2 := by dsimp [B]; nlinarith only [mul_pos hC₁ hH, sq_nonneg (C₁ * H)]
    calc
      _ ≤ B ^ 2 * ((X : ℝ) / T ^ A) ^ 2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
      _ = _ := by ring
  have hResult := (hBoth.trans_eq hScale).trans hSquare
  change (∑ d ∈ S, (5 : ℝ) ^ d.primeFactors.card * E (W * d)) ≤ B * (X : ℝ) / T ^ A
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hResult

#print axioms eventually_weighted_class_error

end
end Chen39CofactorBVWeight
