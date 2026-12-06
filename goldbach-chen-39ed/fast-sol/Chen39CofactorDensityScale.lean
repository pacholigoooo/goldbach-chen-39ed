import Chen39CofactorCommonDensity

namespace Chen39CofactorDensityScale

open Finset Filter Chen39CofactorCommonDensity
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39FourMoment (rightRoots rightRoots_local)
open scoped Classical

open private ChenSixLocalDensity.normalized_subset_lower ChenSixLocalDensity.factor ChenSixLocalDensity.factor_bounds
  from ChenSixLocalDensity

private noncomputable def scaleLog (w : ℕ) : ℝ :=
  1 + Real.log ((w : ℝ) + 1)

private theorem scaleLog_pos (w : ℕ) : 0 < scaleLog w :=
  add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg w)))

theorem wheel_primeProduct_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 7 ≤ z →
      c * scaleLog z ≤ primeProduct (z.primesLE \ (7 : ℕ).primesLE) := by
  let K := primeProduct (7 : ℕ).primesLE
  have hK : 0 < K := zero_lt_one.trans_le
    (product_one_le _ (fun _ h => Nat.prime_of_mem_primesLE h))
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  intro z hz
  let S := z.primesLE \ (7 : ℕ).primesLE
  have hSub : (7 : ℕ).primesLE ⊆ z.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hz, Nat.prime_of_mem_primesLE hp⟩
  have hProd : primeProduct z.primesLE = primeProduct S * K := by
    unfold primeProduct
    exact (prod_sdiff hSub).symm
  have hArg : (3 : ℝ) ≤ (z : ℝ) + 1 := by
    have hZ : (7 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith only [hZ]
  have hLog : 1 ≤ Real.log ((z : ℝ) + 1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_three.le.trans hArg)
  have hL := log_le_prime_product z
  rw [hProd] at hL
  have hM : scaleLog z ≤ (2 * K) * primeProduct S := by
    dsimp only [scaleLog]
    linarith only [hL, hLog]
  have hSmall : scaleLog z / (2 * K) ≤ primeProduct S :=
    (div_le_iff₀ (show 0 < 2 * K by positivity)).mpr (by simpa only [mul_comm] using hM)
  exact (le_of_eq (by ring)).trans hSmall

noncomputable def linearTail (w z : ℕ) : ℝ :=
  ∏ p ∈ z.primesLE \ w.primesLE, (1 - 1 / ((p : ℝ) - 1))

private theorem linear_tail_normalization {p : ℕ} (hp : 7 < p) :
    ChenSixLocalDensity.factor p ≤
      (1 - 1 / ((p : ℝ) - 1)) * (1 + 1 / ((p : ℝ) - 1)) := by
  let x : ℝ := p
  let a := 1 / x
  let b := 1 - a
  let c := 1 + 1 / (x - 1)
  have hx : 7 < x := by
    change (7 : ℝ) < (p : ℝ)
    exact_mod_cast hp
  have hx₀ : 0 < x := by linarith only [hx]
  have hxm : 0 < x - 1 := by linarith only [hx]
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ha₁ : a ≤ 1 := (div_le_one hx₀).mpr (by linarith only [hx])
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have he : b * c = 1 := by
    dsimp only [b, c, a]
    field_simp [hx₀.ne', hxm.ne']
    ring
  have hB : 1 - 4 * a ≤ b ^ 4 := by
    have h := one_add_mul_le_pow (a := -a) (by linarith only [ha₁] : -2 ≤ -a) 4
    simpa [b, sub_eq_add_neg, mul_neg] using h
  have hTwo : 0 ≤ 1 - 2 * a := by
    dsimp only [a]
    have h := (div_le_one hx₀).mpr (by linarith only [hx] : (2 : ℝ) ≤ x)
    rw [mul_one_div]
    exact sub_nonneg.mpr h
  have hLow : 1 - 6 * a ≤ (1 - 2 * a) * b ^ 4 := by
    calc
      _ ≤ (1 - 2 * a) * (1 - 4 * a) := by nlinarith only [sq_nonneg a]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hTwo
  have hScale : (1 - 6 * a) * c ^ 6 ≤ (1 - 2 * a) * c ^ 2 := by
    calc
      _ ≤ ((1 - 2 * a) * b ^ 4) * c ^ 6 := mul_le_mul_of_nonneg_right hLow (pow_nonneg hc 6)
      _ = (1 - 2 * a) * c ^ 2 * (b * c) ^ 4 := by ring
      _ = _ := by rw [he, one_pow, mul_one]
  change (1 - 6 / x) * c ^ 6 ≤ (1 - 1 / (x - 1)) * c
  rw [show 6 / x = 6 * a by dsimp only [a]; ring]
  apply hScale.trans_eq
  dsimp only [a, c]
  field_simp [hx₀.ne', hxm.ne']
  ring

/-- The one-root interval has the lower Mertens ratio needed by the
nonuniform right sieve, with a constant independent of both cutoffs. -/
theorem linearTail_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ w z : ℕ, 7 ≤ w → w ≤ z →
      c * (scaleLog w / scaleLog z) ≤ linearTail w z := by
  obtain ⟨K, hK, hPbound⟩ := prime_product_band
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(720 / 46656) / K, by positivity, ?_⟩
  intro w z hw hwz
  let S := z.primesLE \ w.primesLE
  have hSeven (p : ℕ) (hp : p ∈ S) : 7 < p := by
    obtain ⟨hP, hNot⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hNot (Nat.mem_primesLE.mpr ⟨h.trans hw, Nat.prime_of_mem_primesLE hP⟩)
  have hSub : S ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    exact mem_Ioc.mpr ⟨by have := hSeven p hp; omega,
      (Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1).trans (le_max_right ..)⟩
  have hNorm := ChenSixLocalDensity.normalized_subset_lower z S hSub
  have hComp : (∏ p ∈ S, ChenSixLocalDensity.factor p) ≤ linearTail w z * primeProduct S := by
    unfold linearTail primeProduct
    rw [← prod_mul_distrib]
    apply prod_le_prod₀
    · exact fun p hp => (ChenSixLocalDensity.factor_bounds (by have := hSeven p hp; omega)).1
    · exact fun p hp => linear_tail_normalization (hSeven p hp)
  have hTail : 0 ≤ linearTail w z := by
    apply prod_nonneg
    intro p hp
    have hp' : 7 < (p : ℝ) := by exact_mod_cast hSeven p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith only [hp'])).mpr (by linarith only [hp']))
  have hBound : (720 / 46656 : ℝ) ≤ linearTail w z * (K * scaleLog z / scaleLog w) :=
    ((show (720 / 46656 : ℝ) ≤ _ from hNorm).trans hComp).trans
      (mul_le_mul_of_nonneg_left (hPbound z w hwz) hTail)
  have hG : 0 < K * scaleLog z / scaleLog w := div_pos (mul_pos hK₀ (scaleLog_pos z)) (scaleLog_pos w)
  refine Eq.trans_le ?_ ((div_le_iff₀ hG).mpr hBound)
  field_simp [hK₀.ne', (scaleLog_pos w).ne', (scaleLog_pos z).ne']

private theorem normalized_tail_lower (n w z : ℕ) :
    let S := z.primesLE \ w.primesLE
    (720 / 46656 : ℝ) ≤
      (∏ p ∈ S, (1 - localMass (rightRoots n) p)) * primeProduct S ^ 6 := by
  intro S
  let A := S.filter (fun p => 7 < p)
  have hSub : A ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    obtain ⟨hSP, h7⟩ := mem_filter.mp hp
    have hP := (mem_sdiff.mp hSP).1
    exact mem_Ioc.mpr ⟨by omega, (Nat.le_of_mem_primesLE hP).trans (le_max_right ..)⟩
  have hLower := ChenSixLocalDensity.normalized_subset_lower z A hSub
  change (720 / 46656 : ℝ) ≤ ∏ p ∈ S.filter (fun p => 7 < p), ChenSixLocalDensity.factor p at hLower
  rw [prod_filter] at hLower
  have hCompare : (∏ p ∈ S, if 7 < p then ChenSixLocalDensity.factor p else 1) ≤
      ∏ p ∈ S, (1 - localMass (rightRoots n) p) * (1 + 1 / ((p : ℝ) - 1)) ^ 6 := by
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · by_cases h7 : 7 < p
      · have hp' : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
        rw [ite_eq_left h7, ChenSixLocalDensity.factor]
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp')) (by positivity)
      · simp [h7]
    · have hpP := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
      have hp₁ : (1 : ℝ) < p := Nat.one_lt_cast.mpr hpP.one_lt
      by_cases h7 : 7 < p
      · rw [ite_eq_left h7, ChenSixLocalDensity.factor, localMass]
        have hCard : ((rightRoots n p).card : ℝ) ≤ 6 := by exact_mod_cast (rightRoots_local n p hpP).1
        exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (div_le_div_of_nonneg_right hCard (Nat.cast_nonneg p)) 1) (by positivity)
      · rw [ite_eq_right h7]
        simp only [rightRoots, ite_eq_right h7, localMass, card_empty, Nat.cast_zero, zero_div,
          sub_zero, one_mul]
        exact one_le_pow₀ (le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith)))
  rw [prod_mul_distrib, prod_pow] at hCompare
  exact hLower.trans hCompare

/-- Relative six-root density on the entire band, including collisions.
The constant is independent of both cutoffs and the target. -/
theorem commonDensity_tail_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n w z : ℕ, w ≤ z →
      c * (scaleLog w / scaleLog z) ^ 6 * commonDensity n w ≤ commonDensity n z := by
  obtain ⟨K, hK, hKbound⟩ := prime_product_band
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(720 / 46656) / K ^ 6, by positivity, ?_⟩
  intro n w z hwz
  let S := z.primesLE \ w.primesLE
  let V := ∏ p ∈ S, (1 - localMass (rightRoots n) p)
  let G := K * scaleLog z / scaleLog w
  have hG : 0 < G := div_pos (mul_pos hK₀ (scaleLog_pos z)) (scaleLog_pos w)
  have hPG : primeProduct S ≤ G := hKbound z w hwz
  have hP : 0 ≤ primeProduct S := zero_le_one.trans
    (product_one_le _ (fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1))
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr
    ((rightRoots_local n p (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)).2.trans (by norm_num)))
  have hCompare : (720 / 46656 : ℝ) ≤ V * G ^ 6 :=
    (normalized_tail_lower n w z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP hPG 6) hV)
  have hProd : commonDensity n z = V * commonDensity n w := by
    have hSub : w.primesLE ⊆ z.primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hwz, Nat.prime_of_mem_primesLE hp⟩
    unfold commonDensity density
    exact (prod_sdiff hSub).symm
  have hTail : (720 / 46656 : ℝ) / G ^ 6 ≤ V := (div_le_iff₀ (pow_pos hG _)).mpr hCompare
  rw [hProd]
  calc
    _ = ((720 / 46656 : ℝ) / G ^ 6) * commonDensity n w := by
      dsimp only [G]
      field_simp [hK₀.ne', (scaleLog_pos w).ne', (scaleLog_pos z).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hTail (commonDensity_bounds n w).1

/-- Physical rescaling of the relative product. Only the sixth power of
the cutoff exponent is lost. -/
theorem commonDensity_lower_on_power_cut :
    ∃ c : ℝ, 0 < c ∧ ∀ (X B n z : ℕ) (α : ℝ), 3 ≤ X → X ≤ B → 0 < α →
      let w := ⌊(B : ℝ) ^ α⌋₊
      w ≤ z → z ≤ X → c * α ^ 6 * commonDensity n w ≤ commonDensity n z := by
  obtain ⟨C, hC, hTail⟩ := commonDensity_tail_lower
  refine ⟨C / 3 ^ 6, by positivity, ?_⟩
  intro X B n z α hX hXB hα w hwz hzX
  let ℓ := Real.log (X : ℝ)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ : 1 ≤ ℓ := (Real.le_log_iff_exp_le hx).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have hwLog : α * ℓ ≤ scaleLog w := by
    have hPow := Real.log_le_log (Real.rpow_pos_of_pos hB α)
      (Nat.lt_floor_add_one ((B : ℝ) ^ α)).le
    rw [Real.log_rpow hB] at hPow
    have hMono := Real.log_le_log hx (Nat.cast_le.mpr hXB)
    have h' := (mul_le_mul_of_nonneg_left hMono hα.le).trans hPow
    dsimp only [scaleLog]
    linarith only [h']
  have hzLog : scaleLog z ≤ 3 * ℓ := by
    have hZ : (z : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      have hMono : (z : ℝ) ≤ X := Nat.cast_le.mpr hzX
      linarith only [hMono, show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)]
    have h := Real.log_le_log (by positivity : 0 < (z : ℝ) + 1) hZ
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    dsimp only [scaleLog]
    linarith only [h, hℓ, Real.log_two_lt_d9]
  have hRatio : α / 3 ≤ scaleLog w / scaleLog z := by
    apply (le_div_iff₀ (scaleLog_pos z)).mpr
    calc
      _ ≤ (α / 3) * (3 * ℓ) := mul_le_mul_of_nonneg_left hzLog (by positivity)
      _ = α * ℓ := by ring
      _ ≤ _ := hwLog
  calc
    _ = C * (α / 3) ^ 6 * commonDensity n w := by ring
    _ ≤ C * (scaleLog w / scaleLog z) ^ 6 * commonDensity n w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hRatio 6) hC.le) (commonDensity_bounds n w).1
    _ ≤ _ := hTail n w z hwz

theorem original_scale_bounds {X : ℕ} (hX : 4 ≤ X) :
    X ≤ 3 * (3 * X / 5) ∧ 3 * (3 * X / 5) ≤ 2 * X := by
  omega

/-- The fixed rank determines the eventual threshold. The relative
constant in the comparison to the fixed right cutoff is uniform in rank. -/
theorem eventually_original_commonDensity_lower {κ : ℝ} (hκ₁ : κ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 0 < Q → 2 * rankAlpha Q < κ →
      ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
        let w := smallCut (3 * (3 * X / 5)) Q
        let Z := ⌊(X : ℝ) ^ κ⌋₊
        w ≤ Z ∧ c * rankAlpha Q ^ 6 * commonDensity n w ≤ commonDensity n Z := by
  obtain ⟨C, hC, hDensity⟩ := commonDensity_lower_on_power_cut
  refine ⟨64 * C, by positivity, ?_⟩
  intro Q hQ hCut
  let a := 2 * rankAlpha Q
  have ha : 0 < a := by dsimp [a, rankAlpha]; positivity
  have hGap : 0 < κ - a := sub_pos.mpr hCut
  have hGrowth := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hGrowth.eventually_ge_atTop ((2 : ℝ) ^ a), eventually_ge_atTop (4 : ℕ)]
    with X hGrowth hX n w Z
  let B := 3 * (3 * X / 5)
  have hB : X ≤ B ∧ B ≤ 2 * X := original_scale_bounds hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hGrowth' : (2 : ℝ) ^ a ≤ (X : ℝ) ^ (κ - a) := hGrowth
  have hwZ : w ≤ Z := Nat.floor_le_floor (calc
    (B : ℝ) ^ a ≤ (2 * (X : ℝ)) ^ a := by
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ ha.le
      exact_mod_cast hB.2
    _ = (2 : ℝ) ^ a * (X : ℝ) ^ a := Real.mul_rpow (by positivity) hx.le
    _ ≤ (X : ℝ) ^ (κ - a) * (X : ℝ) ^ a := mul_le_mul_of_nonneg_right hGrowth' (by positivity)
    _ = (X : ℝ) ^ κ := by rw [← Real.rpow_add hx, sub_add_cancel])
  have hZX : Z ≤ X := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ hκ₁).trans_eq (Real.rpow_one _)
  have h := hDensity X B n Z a (by omega) hB.1 ha hwZ hZX
  refine ⟨hwZ, ?_⟩
  change C * (2 * rankAlpha Q) ^ 6 * commonDensity n w ≤ commonDensity n Z at h
  convert h using 1
  ring

/-- Multiplication of the two Mertens factors with the relative six-root
tail. The resulting rank loss in the zero-one right main term is sixth power. -/
theorem eventually_original_cofactor_product_lower {κ a : ℝ} (hκ : 0 < κ)
    (hκa : κ ≤ a) (ha : a ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 0 < Q → 2 * rankAlpha Q < κ →
      ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
        let w := smallCut (3 * (3 * X / 5)) Q
        let Y := ⌊(X : ℝ) ^ κ⌋₊
        let Z := ⌊(X : ℝ) ^ a⌋₊
        c * rankAlpha Q ^ 6 * commonDensity n w ≤
          commonDensity n Y * primeProduct (Y.primesLE \ (7 : ℕ).primesLE) *
            linearTail Y Z / Real.log (X : ℝ) := by
  obtain ⟨C, hC, hV⟩ := eventually_original_commonDensity_lower (hκa.trans ha)
  obtain ⟨C₀, hC₀, hP⟩ := wheel_primeProduct_lower
  obtain ⟨C₁, hC₁, hT⟩ := linearTail_lower
  refine ⟨C * C₀ * C₁ * κ ^ 2 / 3, by positivity, ?_⟩
  intro Q hQ hRank
  have hY := (tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hV Q hQ hRank, hY.eventually_ge_atTop (7 : ℝ), eventually_ge_atTop (3 : ℕ)]
    with X hV hY hX n w Y Z
  let ℓ := Real.log (X : ℝ)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hℓ₁ : 1 ≤ ℓ := (Real.le_log_iff_exp_le hx).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hX))
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hY₇ : 7 ≤ Y := Nat.le_floor hY
  have hYZ : Y ≤ Z := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx₁ hκa)
  have hZX : Z ≤ X := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hx₁ ha).trans_eq (Real.rpow_one _))
  have hYLog : κ * ℓ ≤ scaleLog Y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx _)
      (Nat.lt_floor_add_one ((X : ℝ) ^ κ)).le
    rw [Real.log_rpow hx] at h
    dsimp only [scaleLog]
    linarith only [h]
  have hZLog : scaleLog Z ≤ 3 * ℓ := by
    have hZX' : (Z : ℝ) ≤ X := Nat.cast_le.mpr hZX
    have hCmp : (Z : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      linarith only [hZX', hx₁]
    have h := Real.log_le_log (by positivity : 0 < (Z : ℝ) + 1) hCmp
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    dsimp only [scaleLog]
    linarith only [h, hℓ₁, Real.log_two_lt_d9]
  have hRatio : κ / 3 ≤ scaleLog Y / scaleLog Z := by
    apply (le_div_iff₀ (scaleLog_pos Z)).mpr
    calc
      _ ≤ (κ / 3) * (3 * ℓ) := mul_le_mul_of_nonneg_left hZLog (by positivity)
      _ = κ * ℓ := by ring
      _ ≤ _ := hYLog
  have hP' : C₀ * (κ * ℓ) ≤ primeProduct (Y.primesLE \ (7 : ℕ).primesLE) :=
    (mul_le_mul_of_nonneg_left hYLog hC₀.le).trans (hP Y hY₇)
  have hT' : C₁ * (κ / 3) ≤ linearTail Y Z :=
    (mul_le_mul_of_nonneg_left hRatio hC₁.le).trans (hT Y Z hY₇ hYZ)
  have hV' : C * rankAlpha Q ^ 6 * commonDensity n w ≤ commonDensity n Y := (hV n).2
  have hvY : 0 ≤ commonDensity n Y := (commonDensity_bounds n Y).1
  have hLeft : 0 ≤ C₀ * (κ * ℓ) := by positivity
  have hRight : 0 ≤ primeProduct (Y.primesLE \ (7 : ℕ).primesLE) := hLeft.trans hP'
  calc
    _ = ((C * rankAlpha Q ^ 6 * commonDensity n w) * (C₀ * (κ * ℓ)) * (C₁ * (κ / 3))) / ℓ := by
      field_simp [hℓ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul hV' hP' hLeft hvY) hT' (by positivity) (mul_nonneg hvY hRight)) hℓ.le

#print axioms commonDensity_tail_lower
#print axioms commonDensity_lower_on_power_cut
#print axioms eventually_original_commonDensity_lower
#print axioms wheel_primeProduct_lower
#print axioms linearTail_lower
#print axioms eventually_original_cofactor_product_lower

end Chen39CofactorDensityScale
