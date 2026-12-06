import ChenEightDensity39
import Conjectures.Goldbach.ChenPrescribedProgressions

/-! A relative divisor moment for an affine form of slope 1 or 5, with eight sieve roots. -/
namespace ChenEightAffineMoment39

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped BigOperators Classical Topology

open private ChenSquareSample.RoughModel.expand_short_divisors
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

set_option maxRecDepth 8192

def SingleResidue (A : Finset ℕ) (F : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, d.Coprime 5 → ∀ v ∈ A, ∀ u ∈ A, d ∣ F v → d ∣ F u → v ≡ u [MOD d]

private theorem coprime_slope {d a : ℕ} (hd : d.Coprime 5) (ha : a = 1 ∨ a = 5) :
    d.gcd a = 1 := by
  rcases ha with rfl | rfl
  · exact Nat.gcd_one_right _
  · exact hd

theorem residue_positive_slope {A : Finset ℕ} {F : ℕ → ℕ} {a b c : ℕ}
    (ha : a = 1 ∨ a = 5) (hF : ∀ q ∈ A, F q + c = a*q + b) : SingleResidue A F := by
  intro d hd v hv u hu hdv hdu
  have h := (hdv.modEq_zero_nat.trans hdu.modEq_zero_nat.symm).add_right c
  rw [hF v hv, hF u hu] at h
  exact Nat.ModEq.cancel_left_of_coprime (coprime_slope hd ha) (Nat.ModEq.add_right_cancel' b h)

theorem residue_negative_slope {A : Finset ℕ} {F : ℕ → ℕ} {a b : ℕ}
    (ha : a = 1 ∨ a = 5) (hF : ∀ q ∈ A, F q + a*q = b) : SingleResidue A F := by
  intro d hd v hv u hu hdv hdu
  have h : F v + a*v ≡ F u + a*u [MOD d] := by rw [hF v hv, hF u hu]
  exact Nat.ModEq.cancel_left_of_coprime (coprime_slope hd ha)
    ((hdv.modEq_zero_nat.trans hdu.modEq_zero_nat.symm).add_left_cancel h)

private theorem eventually_density_floor :
    ∀ᶠ X : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (y : ℕ), y ≤ X →
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      (X : ℝ) ^ (-(1/8 : ℝ)) ≤ density R y := by
  obtain ⟨c,hc,hFloor⟩ := ChenEightDensity39.density_log_floor_eight
  have hSucc : Tendsto (fun X : ℕ => X + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with X hX
    omega
  have hLog := hSucc.eventually (ChenPrescribedProgressions.log_power_le 8
    (by norm_num : (0 : ℝ) < 1/8) (show 0 < c/512 by positivity))
  have hOneLog := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hSucc)).eventually_ge_atTop 1
  filter_upwards [hLog,hOneLog,eventually_ge_atTop (1 : ℕ)] with X hLX hL₁ hX R y hy hR
  let L := Real.log ((X : ℝ)+1)
  have hL : 1 ≤ L := by simpa only [L,Function.comp_apply,Nat.cast_add_one] using hL₁
  have hLX' : L^8 ≤ (c/512)*((X : ℝ)+1)^(1/8 : ℝ) := by
    simpa only [L,Nat.cast_add_one] using hLX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hScale : ((X : ℝ)+1)^(1/8 : ℝ) ≤ 2*(X : ℝ)^(1/8 : ℝ) := by
    have hOne : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
    calc
      _ ≤ (2*(X : ℝ))^(1/8 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ)^(1/8 : ℝ)*(X : ℝ)^(1/8 : ℝ) := Real.mul_rpow (by norm_num) hx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
          (by norm_num : (1/8 : ℝ) ≤ 1))) (by positivity)
  have hY : 0 < 1+Real.log ((y : ℝ)+1) := by
    have h := Real.log_nonneg (show 1 ≤ (y : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith only [h]
  have hYpow : (1+Real.log ((y : ℝ)+1))^8 ≤ c*(X : ℝ)^(1/8 : ℝ) := by
    have hlogy := Real.log_le_log (by positivity : 0 < (y : ℝ)+1)
      (add_le_add (Nat.cast_le.mpr hy) (le_refl (1 : ℝ)))
    calc
      _ ≤ (2 * L)^8 := pow_le_pow_left₀ hY.le (by dsimp only [L] at hL ⊢; linarith only [hlogy,hL]) 8
      _ = 256 * L^8 := by rw [mul_pow]; norm_num
      _ ≤ 256*((c/512)*((X : ℝ)+1)^(1/8 : ℝ)) := mul_le_mul_of_nonneg_left hLX' (by norm_num)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hScale hc.le]
  apply (show (X : ℝ)^(-(1/8 : ℝ)) ≤ c/(1+Real.log ((y : ℝ)+1))^8 by
    rw [Real.rpow_neg hx.le, inv_eq_one_div]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (pow_pos hY 8)).mpr
      (by simpa only [one_mul] using hYpow)).trans (hFloor R y hR)

private theorem eventually_rounding :
    ∀ᶠ X : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (y d : ℕ), 0 < d →
      y ≤ FareyBrun.cut X 131072 → (d : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) →
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      ((y^(8*(256+2)) : ℕ) : ℝ)^2 ≤ (X : ℝ)/d * density R y := by
  filter_upwards [eventually_density_floor,eventually_ge_atTop (2 : ℕ)] with X hFloor hX R y d hd hy hdX hR
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hyX := hy.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  have hy₁ : (y : ℝ) ≤ (X : ℝ)^(1/131072 : ℝ) :=
    (Nat.cast_le.mpr hy).trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hErr : ((y^(8*(256+2)) : ℕ) : ℝ)^2 ≤ (X : ℝ)^(1/8 : ℝ) := by
    push_cast
    rw [←pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hy₁ _).trans
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  calc
    _ ≤ (X : ℝ)^(1/8 : ℝ) := hErr
    _ ≤ (X : ℝ)^(5/8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    _ = ((X : ℝ)/(X : ℝ)^(1/4 : ℝ))*(X : ℝ)^(-(1/8 : ℝ)) := by
      rw [show (X : ℝ)/(X : ℝ)^(1/4 : ℝ) = (X : ℝ)^(1-1/4 : ℝ) by
        rw [Real.rpow_sub hx,Real.rpow_one]]
      rw [← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hd) hdX)
      (hFloor R y hyX hR) (by positivity) (by positivity)

private theorem divisor_row_count (R : (p : ℕ) → Finset (ZMod p)) (F : ℕ → ℕ) (A : Finset ℕ)
    {d y X : ℕ} (hd : 0 < d) (hdX : d ≤ X) (h5 : d.Coprime 5) (hCop : d.Coprime (primorial y))
    (hR : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) (hA : A ⊆ sifted R y 0 X)
    (hUnique : SingleResidue A F)
    (hErr : ((y^(8*(256+2)) : ℕ) : ℝ)^2 ≤ (X : ℝ)/d * density R y) :
    ((A.filter (fun q => d ∣ F q)).card : ℝ) ≤ 9*((X : ℝ)/d)*density R y := by
  let B := A.filter (fun q => d ∣ F q)
  have hV := (ChenEightDensity39.density_pos R y fun p hp => (hR p hp).2).le
  rcases B.eq_empty_or_nonempty with hEmpty | ⟨q₀,hq₀⟩
  · change (B.card : ℝ) ≤ _
    rw [hEmpty,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hq₀A,hq₀D⟩ := mem_filter.mp hq₀
  have hSub : B ⊆ (sifted R y 0 X).filter (fun q => q ≡ q₀ [MOD d]) := by
    intro q hq
    obtain ⟨hqA,hqD⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hA hqA,hUnique d h5 q hqA q₀ hq₀A hqD hq₀D⟩
  have hLen : ((X/d : ℕ) : ℝ) + 1 ≤ 2*((X : ℝ)/d) := by
    have h := (one_le_div (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr hdX : (d : ℝ) ≤ X)
    linarith only [h,Nat.cast_div_le (α := ℝ) (m := X) (n := d)]
  have hCount := ChenEightSieve39.sifted_progression_coprime_eight R y X q₀ d hCop hR
  calc
    _ ≤ _ := (Nat.cast_le.mpr (card_le_card hSub)).trans hCount
    _ ≤ 4*(2*((X : ℝ)/d))*density R y + ((X : ℝ)/d)*density R y :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLen (by norm_num)) hV) hErr
    _ = _ := by ring

private theorem coprime_of_factors_avoid {d : ℕ} (hd : 0 < d) {a : ℕ}
    (h : ∀ p ∈ d.primeFactors, ¬ p ∣ a) : d.Coprime a := by
  by_contra hc
  obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show d.gcd a ≠ 1 from hc)
  exact h p (hp.mem_primeFactors (hpg.trans (Nat.gcd_dvd_left _ _)) hd.ne')
    (hpg.trans (Nat.gcd_dvd_right _ _))

private theorem rough_affine_moment (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (F : ℕ → ℕ) (A : Finset ℕ) (y : ℕ),
        y ≤ FareyBrun.cut X 131072 →
        (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) → A ⊆ sifted R y 0 X →
        SingleResidue A F → (∀ q ∈ A, 0 < F q ∧ F q ≤ 4*X ∧
          ∀ p ∈ (max y 7).primesLE, ¬ p ∣ F q) →
        (∑ q ∈ A, ((F q).divisors.card : ℝ)^m) ≤
          C*(X : ℝ)*density R y*(primeProduct ((4*X).primesLE \ y.primesLE))^D := by
  let k := 64*m
  obtain ⟨D,hEuler⟩ := divisor_euler_bound k
  let c := (2 : ℝ)^k
  refine ⟨9*c,D,by dsimp only [c]; positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [eventually_rounding,ht.eventually_ge_atTop 2,eventually_ge_atTop (5 : ℕ)] with
    X hRound hpow hX R F A y hy hR hA hUnique hClean
  let V := (X : ℝ)^(1/32 : ℝ)
  let Y := ⌈V⌉₊
  let P := (4*X).primesLE \ (max y 7).primesLE
  let U := (Icc 1 (Y^2)).filter (fun d => d.primeFactors ⊆ P)
  let W (d : ℕ) := (d.divisors.card : ℝ)^k
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hV : 2 ≤ V := hpow
  have hY : 2 ≤ Y := by exact_mod_cast hV.trans (Nat.le_ceil V)
  have hY' : (Y : ℝ) ≤ (X : ℝ)^(1/16 : ℝ) := by
    have he : V^2 = (X : ℝ)^(1/16 : ℝ) := by dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    rw [← he]
    nlinarith only [Nat.ceil_lt_add_one (show 0 ≤ V by linarith only [hV]),hV,sq_nonneg (V-2)]
  have hlarge : 4*X < Y^64 := by
    have he : V^64 = (X : ℝ)^2 := by dsimp only [V]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
    have hh := pow_le_pow_left₀ (show 0 ≤ V by linarith only [hV]) (Nat.le_ceil V) 64
    rw [he] at hh
    have hXX : (4 : ℝ)*X < (X : ℝ)^2 := by
      nlinarith only [show (5 : ℝ) ≤ X by exact_mod_cast hX,sq_nonneg ((X : ℝ)-5)]
    exact_mod_cast hXX.trans_le hh
  have hEnds (d : ℕ) (hd : d ∈ U) := mem_Icc.mp (mem_filter.mp hd).1
  have hLev (d : ℕ) (hd : d ∈ U) : (d : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) := by
    apply (Nat.cast_le.mpr (hEnds d hd).2).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY' 2).trans
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  have hPoint (q : ℕ) (hq : q ∈ A) :
      ((F q).divisors.card : ℝ)^m ≤ c*∑ d ∈ U, (if d ∣ F q then W d else 0) := by
    obtain ⟨hq₀,hqX,hqc⟩ := hClean q hq
    have hp' : (F q).primeFactors ⊆ P := by
      intro p hp
      exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans hqX,Nat.prime_of_mem_primeFactors hp⟩,
        fun hh => hqc p hh (Nat.dvd_of_mem_primeFactors hp)⟩
    have hh := short_divisor_sum hq₀ hY (hqX.trans_lt hlarge) m
    change _ ≤ c*(∑ d ∈ (F q).divisors.filter (fun d => d ≤ Y^2), W d) at hh
    rwa [ChenSquareSample.RoughModel.expand_short_divisors P (F q) (Y^2) hq₀ hp' W] at hh
  have hCount (d : ℕ) (hd : d ∈ U) :
      ((A.filter (fun q => d ∣ F q)).card : ℝ) ≤ 9*((X : ℝ)/d)*density R y := by
    have hd₀ : 0 < d := (hEnds d hd).1
    have hdX : d ≤ X := Nat.cast_le.mp ((hLev d hd).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
    have hpBig (p : ℕ) (hp : p ∈ d.primeFactors) : max y 7 < p := by
      have hm := (mem_sdiff.mp ((mem_filter.mp hd).2 hp)).2
      exact lt_of_not_ge (fun h => hm (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩))
    have h5 := coprime_of_factors_avoid hd₀ (a := 5) (fun p hp h =>
      (not_le_of_gt (hpBig p hp)).elim (le_trans (Nat.le_of_dvd (by decide : 0 < 5) h) (by omega)))
    have hCop := coprime_of_factors_avoid hd₀ (a := primorial y) (fun p hp h =>
      not_le_of_gt (hpBig p hp) (((Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mp h).trans (le_max_left _ _)))
    exact divisor_row_count R F A hd₀ hdX h5 hCop hR hA hUnique (hRound R y d hd₀ hy (hLev d hd) hR)
  have hK : 0 ≤ c := by dsimp only [c]; positivity
  have hMass := (ChenEightDensity39.density_pos R y fun p hp => (hR p hp).2).le
  have hTerms (d : ℕ) (hd : d ∈ U) :
      ∑ q ∈ A, (if d ∣ F q then W d else 0) ≤
        (9*(X : ℝ)*density R y)*(W d/d) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hCount d hd) (show 0 ≤ W d by dsimp only [W]; positivity)
    exact h.trans_eq (by ring)
  have hE := hEuler ((4*X).primesLE \ y.primesLE) U (Y^2)
    (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1) (fun d hd =>
      ⟨(hEnds d hd).1, (hEnds d hd).2, fun p hp => by
        obtain ⟨hpP,hpLess⟩ := mem_sdiff.mp ((mem_filter.mp hd).2 hp)
        exact mem_sdiff.mpr ⟨hpP,fun hh => hpLess (Nat.mem_primesLE.mpr
          ⟨(Nat.mem_primesLE.mp hh).1.trans (le_max_left _ _),Nat.prime_of_mem_primesLE hh⟩)⟩⟩)
  have hNonneg : 0 ≤ 9*(X : ℝ)*density R y := by positivity
  apply (sum_le_sum hPoint).trans
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ c*(∑ d ∈ U, (9*(X : ℝ)*density R y)*(W d/d)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hTerms) hK
    _ = c*((9*(X : ℝ)*density R y)*∑ d ∈ U, W d/d) := by simp only [mul_sum]
    _ ≤ c*((9*(X : ℝ)*density R y)*(primeProduct ((4*X).primesLE \ y.primesLE))^D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hNonneg) hK
    _ = _ := by ring

noncomputable def logRatio (X y : ℕ) : ℝ :=
  (1 + Real.log ((X : ℝ)+3)) / (1 + Real.log ((y : ℝ)+1))

theorem relative_affine_moment (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (F : ℕ → ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut X 131072 →
        (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) → A ⊆ sifted R y 0 X →
        SingleResidue A F → (∀ q ∈ A, 0 < F q ∧ F q ≤ 4*X ∧
          ∀ p ∈ (max y 7).primesLE, ¬ p ∣ F q) →
        (∑ q ∈ A, ((F q).divisors.card : ℝ)^m) ≤ C*(X : ℝ)*density R z*logRatio X y^D := by
  obtain ⟨C,D,hC,hm⟩ := rough_affine_moment m
  obtain ⟨K,hK,hband⟩ := prime_product_band
  obtain ⟨C₀,hC₀,hcut⟩ := ChenEightDensity39.density_cut_eight
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨C*C₀*K^8*(2*K)^D,8+D,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (2:ℕ)] with X hm' hX R F A y z hyz hz hR hA hUniq hClean
  have hzX : z ≤ X := hz.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  have hden : 0 < 1+Real.log ((y : ℝ)+1) := by
    have h := Real.log_nonneg (show 1 ≤ (y : ℝ)+1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith only [h]
  have hlog : Real.log ((z : ℝ)+1) ≤ Real.log ((X : ℝ)+3) :=
    Real.log_le_log (by positivity) (by linarith only [show (z : ℝ) ≤ X from Nat.cast_le.mpr hzX])
  have hFar : Real.log (((4*X : ℕ) : ℝ)+1) ≤ 2*Real.log ((X : ℝ)+3) := by
    have h := Real.log_le_log (show 0 < ((4*X : ℕ) : ℝ)+1 by positivity)
      (show ((4*X : ℕ) : ℝ)+1 ≤ ((X : ℝ)+3)^2 by
        push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) X,sq_nonneg (X : ℝ)])
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hVolume : 0 ≤ density R z := (ChenEightDensity39.density_pos R z fun p hp => (hR p hp).2).le
  have hPpos (n : ℕ) : 0 ≤ primeProduct (n.primesLE \ y.primesLE) :=
    zero_le_one.trans (product_one_le _ fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have h₁ : primeProduct (z.primesLE \ y.primesLE) ≤ K*logRatio X y := by
    apply (hband z y hyz).trans
    rw [logRatio, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hK'.le
  have h₂ : primeProduct ((4*X).primesLE \ y.primesLE) ≤ 2*K*logRatio X y := by
    apply (hband (4*X) y (by omega)).trans
    rw [logRatio, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith only [mul_le_mul_of_nonneg_left hFar hK'.le,hK'.le]
  have hV := (hcut R y z hyz hR).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hPpos z) h₁ 8) (mul_nonneg hC₀.le hVolume))
  apply (hm' R F A y (hyz.trans hz) hR hA hUniq hClean).trans
  calc
    _ ≤ C*(X : ℝ)*(C₀*density R z*(K*logRatio X y)^8)*
        ((2*K)*logRatio X y)^D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hV (by positivity))
        (pow_le_pow_left₀ (hPpos (4*X)) h₂ D) (pow_nonneg (hPpos (4*X)) _) (by positivity)
    _ = _ := by rw [pow_add]; simp only [mul_pow]; ring

private theorem prod_le_sum_power (f : Fin 8 → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∏ i, f i) ≤ ∑ i, f i^8 := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (univ : Finset (Fin 8)) f Finset.univ_nonempty
  calc
    _ ≤ ∏ _i : Fin 8, f j := Finset.prod_le_prod₀ (fun i _ => hf i) hm
    _ = (f j)^8 := by simp
    _ ≤ _ := single_le_sum (fun i _ => pow_nonneg (hf i) _) hj

/-- Eight divisor powers can be charged simultaneously to the same Euler
product. Repeating a form is allowed, so this also handles products of fewer
forms. The affine assumptions hold separately for every form. -/
theorem relative_eight_affine_moment (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (F : Fin 8 → ℕ → ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut X 131072 →
        (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) → A ⊆ sifted R y 0 X →
        (∀ i, SingleResidue A (F i)) → (∀ i q, q ∈ A → 0 < F i q ∧ F i q ≤ 4*X ∧
          ∀ p ∈ (max y 7).primesLE, ¬ p ∣ F i q) →
        (∑ q ∈ A, ∏ i, ((F i q).divisors.card : ℝ)^m) ≤ C*(X : ℝ)*density R z*logRatio X y^D := by
  obtain ⟨C,D,hC,hMoment⟩ := relative_affine_moment (m*8)
  refine ⟨8*C,D,by positivity,?_⟩
  filter_upwards [hMoment] with X hX R F A y z hyz hz hR hA hUniq hClean
  calc
    _ ≤ ∑ q ∈ A, ∑ i : Fin 8, ((F i q).divisors.card : ℝ)^(m*8) := by
      apply sum_le_sum
      intro q _
      simpa only [pow_mul] using (prod_le_sum_power
        (fun i => ((F i q).divisors.card : ℝ)^m) (fun _ => by positivity))
    _ = ∑ i : Fin 8, ∑ q ∈ A, ((F i q).divisors.card : ℝ)^(m*8) := sum_comm
    _ ≤ ∑ _i : Fin 8, C*(X : ℝ)*density R z*logRatio X y^D := sum_le_sum fun i _ =>
      hX R (F i) A y z hyz hz hR hA (hUniq i) (hClean i)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

#print axioms residue_positive_slope
#print axioms residue_negative_slope
#print axioms relative_affine_moment
#print axioms relative_eight_affine_moment

end ChenEightAffineMoment39
