import Conjectures.Goldbach.ChenPrescribedProgressions
import ChenSixUpper39

/-!
Six-root relative divisor moments. The sieve step is stated as a precise
upper bound on a progression, to make its arithmetic use explicit.
-/

namespace QuantRowsToJoint39Moment

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos ChenSquareSample.RoughModel.tau_dvd
  ChenSquareSample.RoughModel.tau_mul_le ChenSquareSample.RoughModel.expand_short_divisors
  ChenSquareSample.RoughModel.double_divisor_expand
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions

set_option maxRecDepth 8192

private theorem density_nonneg_local (R : (p : ℕ) → Finset (ZMod p)) (y : ℕ)
    (h : ∀ p, p.Prime → localMass R p ≤ 4 / 5) : 0 ≤ density R y := by
  apply prod_nonneg
  intro p hp
  linarith only [h p (Nat.prime_of_mem_primesLE hp)]

def UpperProgressionsSix : Prop :=
  ∀ (R : (p : ℕ) → Finset (ZMod p)) (y X a d : ℕ), 0 < d →
    (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
    (((sifted R y 0 X).filter (fun n => n ≡ a [MOD d])).card : ℝ) ≤
      4 * ((X : ℝ) / d + 1) * (density R y * (d.divisors.card : ℝ) ^ 3) +
        ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2

theorem upper_progressions_six : UpperProgressionsSix := by
  intro R y X a d hd hr
  have hCount := ChenSixUpper39.sifted_progression_six R y X a d hr
  have hDensity := density_omit R y hd (fun p hp => (hr p hp).2)
  have hLength : ((X / d : ℕ) : ℝ) + 1 ≤ (X : ℝ) / d + 1 :=
    add_le_add Nat.cast_div_le le_rfl
  have h₀ : 0 ≤ ∏ p ∈ y.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p) := by
    apply prod_nonneg
    intro p hp
    have hP := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    linarith only [(hr p hP).2]
  exact hCount.trans (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hLength (by norm_num)) hDensity h₀ (by positivity))
    le_rfl)

def AbsorbedRoundingSix : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (y D : ℕ), 0 < D →
    y ≤ FareyBrun.cut X 131072 → (D : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) →
    (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
    ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) / D * density R y

theorem density_cut_six (R : (p : ℕ) → Finset (ZMod p)) {y z : ℕ} (hyz : y≤z)
    (hr : ∀ p,p.Prime → (R p).card≤6 ∧ localMass R p≤4/5) :
    density R y≤density R z*(primeProduct (z.primesLE\y.primesLE))^30 := by
  let A := z.primesLE\y.primesLE
  have hsub : y.primesLE⊆z.primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hyz,(Nat.mem_primesLE.mp hp).2⟩
  have hf : (∏ p ∈ A,(1-localMass R p))*density R y=density R z := prod_sdiff hsub
  have hg : 1≤∏ p ∈ A,((1-localMass R p)*(1+1/((p:ℝ)-1))^30) := by
    apply Finset.one_le_prod₀
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have h₂ : (2:ℝ)≤p := Nat.cast_le.mpr hpr.two_le
    have hd : 0<(p:ℝ)-1 := by linarith only [h₂]
    have hu : 0≤localMass R p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmax := (hr p hpr).2
    have hmass : localMass R p≤6/(p:ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast (hr p hpr).1) (Nat.cast_nonneg _)
    have hbern := one_add_mul_le_pow (by linarith only [one_div_nonneg.mpr hd.le] : (-2:ℝ)≤1/((p:ℝ)-1)) 30
    norm_num only [Nat.cast_ofNat] at hbern
    have hrec : 1/(p:ℝ)≤1/((p:ℝ)-1) := one_div_le_one_div_of_le hd (by linarith)
    have hlow : 1+30*(1/(p:ℝ))≤(1+1/((p:ℝ)-1))^30 :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrec (by norm_num : (0:ℝ)≤30))).trans hbern
    have hm := mul_le_mul_of_nonneg_left hlow (show 0≤1-localMass R p by linarith only [hmax])
    have ht := mul_le_mul_of_nonneg_right (show 1/5≤1-localMass R p by linarith only [hmax]) (one_div_nonneg.mpr (Nat.cast_nonneg p) : 0≤1/(p:ℝ))
    rw [←mul_one_div] at hmass
    linarith only [hm,ht,hmass]
  rw [prod_mul_distrib,Finset.prod_pow] at hg
  have h := mul_le_mul_of_nonneg_right hg (density_nonneg_local R y (fun p hp => (hr p hp).2))
  change 1*density R y≤((∏ p ∈ A,(1-localMass R p))*primeProduct A^30)*density R y at h
  rw [one_mul,mul_right_comm,hf] at h
  exact h

private theorem eventually_density_floor :
    ∀ᶠ X : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (y : ℕ), y ≤ X →
      (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
      (X : ℝ) ^ (-(1 / 8 : ℝ)) ≤ density R y := by
  obtain ⟨K, hK, hBand⟩ := prime_product_band
  let A := (2 * K) ^ (30 : ℕ)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hA : 0 < A := by dsimp [A]; positivity
  have hSucc : Tendsto (fun X : ℕ => X + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with X hX
    omega
  have hLog := hSucc.eventually (ChenPrescribedProgressions.log_power_le 30
    (by norm_num : (0 : ℝ) < 1 / 8) (show 0 < 1 / (2 * A) by positivity))
  have hOneLog := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hSucc)).eventually_ge_atTop 1
  filter_upwards [hLog, hOneLog, eventually_ge_atTop (1 : ℕ)] with X hLX hLogOne hX R y hy hLocal
  let L := Real.log ((X : ℝ) + 1)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hL₁ : 1 ≤ L := by
    change 1 ≤ Real.log ((X + 1 : ℕ) : ℝ) at hLogOne
    simpa only [Nat.cast_add, Nat.cast_one] using hLogOne
  have hPowLog : L ^ 30 ≤ (1 / (2 * A)) * ((X : ℝ) + 1) ^ (1 / 8 : ℝ) := by
    change (Real.log ((X + 1 : ℕ) : ℝ)) ^ 30 ≤ (1 / (2 * A)) * ((X + 1 : ℕ) : ℝ) ^ (1 / 8 : ℝ) at hLX
    simpa only [Nat.cast_add, Nat.cast_one, L] using hLX
  have hBand' : primeProduct y.primesLE ≤ K * (1 + Real.log ((y : ℝ) + 1)) := by
    simpa using hBand y 0 (Nat.zero_le _)
  have hLogY := Real.log_le_log (by positivity : (0 : ℝ) < (y : ℝ) + 1)
    (add_le_add (Nat.cast_le.mpr hy) le_rfl : (y : ℝ) + 1 ≤ (X : ℝ) + 1)
  have hTop : primeProduct y.primesLE ≤ (2 * K) * L := by
    apply hBand'.trans
    rw [show (2 * K) * L = K * (2 * L) by ring]
    exact mul_le_mul_of_nonneg_left (by dsimp only [L] at hL₁ ⊢; linarith) hK₀.le
  have hProd₀ : 0 ≤ primeProduct y.primesLE :=
    zero_le_one.trans (product_one_le _ fun _ => Nat.prime_of_mem_primesLE)
  have hScale : ((X : ℝ) + 1) ^ (1 / 8 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have hOne : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
    calc
      _ ≤ (2 * (X : ℝ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
        Real.mul_rpow (by norm_num) hx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
            (by norm_num : (1 / 8 : ℝ) ≤ 1))) (by positivity)
  have hP : (primeProduct y.primesLE) ^ 30 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := calc
    _ ≤ ((2 * K) * L) ^ 30 := pow_le_pow_left₀ hProd₀ hTop 30
    _ = A * L ^ 30 := by simp only [mul_pow, A]
    _ ≤ A * ((1 / (2 * A)) * ((X : ℝ) + 1) ^ (1 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hPowLog hA.le
    _ = (((X : ℝ) + 1) ^ (1 / 8 : ℝ)) / 2 := by field_simp [hA.ne']
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith only [hScale])
  have hD := density_cut_six R (Nat.zero_le y) hLocal
  have hV : 0 ≤ density R y := density_nonneg_local R y fun p hp => (hLocal p hp).2
  have hD' : 1 ≤ density R y * (primeProduct y.primesLE) ^ 30 := by
    simpa [density] using hD
  rw [Real.rpow_neg hx.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
  exact hD'.trans (mul_le_mul_of_nonneg_left hP hV)

theorem absorbed_rounding_six : AbsorbedRoundingSix := by
  unfold AbsorbedRoundingSix
  filter_upwards [eventually_density_floor, eventually_ge_atTop (2 : ℕ)] with X hFloor hX R y D hD hy hd hr
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hyX := hy.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  have hy₁ : (y : ℝ) ≤ (X : ℝ) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hy).trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hErr : ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hy₁ _).trans
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  calc
    _ ≤ (X : ℝ) ^ (1 / 8 : ℝ) := hErr
    _ ≤ (X : ℝ) ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
    _ = ((X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (X : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [show (X : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (1 - 1 / 4 : ℝ) by
        rw [Real.rpow_sub hx, Real.rpow_one]]
      rw [← Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left hx.le (Nat.cast_pos.mpr hD) hd)
      (hFloor R y hyX hr) (by positivity) (by positivity)

private theorem double_divisor_count_six (hProgression : UpperProgressionsSix) (R : (p : ℕ) → Finset (ZMod p)) (y X d e : ℕ) (A : Finset ℕ)
    (hr : ∀ p,p.Prime → (R p).card≤6 ∧ localMass R p≤4/5) (hA : A⊆sifted R y 0 X)
    (hd : 0<d) (he : 0<e) (ht : d*e≤X)
    (hcost : ((y^(8*(256+2)):ℕ):ℝ)^2≤(X:ℝ)/((d*e:ℕ):ℝ)*density R y) :
    ((A.filter (fun n => d∣n ∧ e∣n+2)).card:ℝ)≤17*((X:ℝ)/((d*e:ℕ):ℝ))*density R y*
      (d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3 := by
  let B := A.filter (fun n => d∣n ∧ e∣n+2)
  let l := d.lcm e
  let g := d.gcd e
  let V := density R y
  let D := (d*e:ℕ)
  have hV : 0≤V := density_nonneg_local R y (fun p hp => (hr p hp).2)
  have hD : 0<D := Nat.mul_pos hd he
  have hD' : (0:ℝ)<D := Nat.cast_pos.mpr hD
  have hl : 0<l := Nat.lcm_pos hd he
  have hl' : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have hld : l∣D := Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
  have hτ := (ChenSquareSample.RoughModel.tau_dvd hD hld).trans (ChenSquareSample.RoughModel.tau_mul_le hd he)
  have hτ' : (l.divisors.card:ℝ)^3≤(d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3 := by
    rw [←mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hτ) 3
  have htau : (1:ℝ)≤(l.divisors.card:ℝ)^3 := one_le_pow₀ (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hl))
  change (B.card:ℝ)≤17*((X:ℝ)/D)*V*(d.divisors.card:ℝ)^3*(e.divisors.card:ℝ)^3
  rcases B.eq_empty_or_nonempty with hz|hne
  · rw [hz,card_empty,Nat.cast_zero]; positivity
  obtain ⟨n₀,hn₀⟩ := hne
  obtain ⟨ha₀,hd₀,he₀⟩ := mem_filter.mp hn₀
  have hg₁ : g∣n₀ := (Nat.gcd_dvd_left ..).trans hd₀
  have hg₂ : g∣n₀+2 := (Nat.gcd_dvd_right ..).trans he₀
  have hg2 := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right hg₁).mp hg₂)
  have hsub : B⊆(sifted R y 0 X).filter (fun n => Nat.ModEq l n n₀) := by
    intro n hn
    obtain ⟨ha,hd',he'⟩ := mem_filter.mp hn
    have h₁ := hd'.modEq_zero_nat.trans hd₀.modEq_zero_nat.symm
    have h₂ := he'.modEq_zero_nat.trans he₀.modEq_zero_nat.symm
    exact mem_filter.mpr ⟨hA ha,Nat.mod_lcm h₁ (Nat.ModEq.add_right_cancel' 2 h₂)⟩
  have hsum := (Nat.cast_le.mpr (card_le_card hsub)).trans (hProgression R y X n₀ l hl hr)
  have hDX : (l:ℝ)≤X := Nat.cast_le.mpr ((Nat.le_of_dvd hD hld).trans ht)
  have h₁ : 1≤(X:ℝ)/l := (one_le_div hl').mpr hDX
  have hmul : (g:ℝ)*(l:ℝ)=D := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hg' : (g:ℝ)≤2 := by exact_mod_cast hg2
  have hratio : (X:ℝ)/l≤2*((X:ℝ)/D) := by
    rw [←mul_div_assoc,div_le_div_iff₀ hl' hD']
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg' hl'.le) (Nat.cast_nonneg X)
    rw [hmul] at hh
    linarith only [hh]
  have hhead : 4*((X:ℝ)/l+1)≤16*((X:ℝ)/D) := by linarith only [h₁,hratio]
  have hc := hcost.trans (le_mul_of_one_le_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD'.le) hV) htau)
  have hh := mul_le_mul_of_nonneg_right hhead (mul_nonneg hV (pow_nonneg (Nat.cast_nonneg (α:=ℝ) l.divisors.card) 3))
  have ht₃ : (B.card:ℝ)≤17*((X:ℝ)/D)*V*(l.divisors.card:ℝ)^3 := by
    change (B.card:ℝ)≤4*((X:ℝ)/l+1)*(V*(l.divisors.card:ℝ)^3)+_ at hsum
    change ((y^(8*(256+2)):ℕ):ℝ)^2≤((X:ℝ)/D)*V*(l.divisors.card:ℝ)^3 at hc
    linarith only [hsum,hc,hh]
  exact ht₃.trans ((mul_le_mul_of_nonneg_left hτ' (by positivity : 0≤17*((X:ℝ)/D)*V)).trans_eq (by ring))

private theorem rough_divisor_moment_six (hProgression : UpperProgressionsSix)
    (hRound : AbsorbedRoundingSix) (allowed : Finset ℕ)
    (hAllowed : ∀ p ∈ allowed, p.Prime) (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y : ℕ),y≤FareyBrun.cut X 131072 →
    (∀ p,p.Prime → (R p).card≤6 ∧ localMass R p≤4/5) → A⊆sifted R y 0 X →
    (∀ n ∈ A, 0 < n ∧ ∀ p ∈ y.primesLE, p ∉ allowed → ¬ p ∣ n ∧ ¬ p ∣ n + 2) →
    (∑ n ∈ A,(n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m)≤
      C * (X : ℝ) * density R y * (primeProduct (((X + 2).primesLE \ y.primesLE) ∪ allowed)) ^ D := by
  let k := 64*m
  obtain ⟨D,hE⟩ := divisor_euler_bound (k+3)
  let c := (2:ℝ)^k
  refine ⟨17*c^2,2*D,by dsimp only [c]; positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [hRound,ht.eventually_ge_atTop 2,eventually_ge_atTop (4:ℕ)] with X hround hpow hX R A y hy hr hA hrough
  let V := (X:ℝ)^(1/32:ℝ)
  let Y := ⌈V⌉₊
  let P := ((X + 2).primesLE \ y.primesLE) ∪ allowed
  let U := (Icc 1 (Y^2)).filter (fun d => d.primeFactors⊆P)
  let F := fun n : ℕ => (n.divisors.card:ℝ)^k
  let G := fun n : ℕ => (n.divisors.card:ℝ)^(k+3)/n
  let Ω := density R y
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 1≤(X:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hV : 2≤V := hpow
  have hY : 2≤Y := by exact_mod_cast hV.trans (Nat.le_ceil V)
  have hY' : (Y:ℝ)≤(X:ℝ)^(1/16:ℝ) := by
    have he : V^2=(X:ℝ)^(1/16:ℝ) := by dsimp only [V]; rw [←Real.rpow_mul_natCast hx.le]; norm_num
    rw [←he]
    nlinarith only [Nat.ceil_lt_add_one (show 0≤V by linarith only [hV]),hV,sq_nonneg (V-2)]
  have hlarge : X+2<Y^64 := by
    have he : V^64=(X:ℝ)^2 := by dsimp only [V]; rw [←Real.rpow_mul_natCast hx.le]; norm_num
    have hh := pow_le_pow_left₀ (show 0≤V by linarith only [hV]) (Nat.le_ceil V) 64
    rw [he] at hh
    have hx' : (X:ℝ)+2<(X:ℝ)^2 := by nlinarith only [show (4:ℝ)≤X by exact_mod_cast hX,sq_nonneg ((X:ℝ)-3)]
    have h' := hx'.trans_le hh
    exact_mod_cast h'
  have hends (d : ℕ) (hd : d∈U) := mem_Icc.mp (mem_filter.mp hd).1
  have hlev (d e : ℕ) (hd : d∈U) (he : e∈U) : ((d*e:ℕ):ℝ)≤(X:ℝ)^(1/4:ℝ) := by
    have h₀ := Nat.mul_le_mul (hends d hd).2 (hends e he).2
    have hh : d*e≤Y^4 := h₀.trans_eq (by ring)
    apply (Nat.cast_le.mpr hh).trans
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY' 4).trans_eq (by rw [←Real.rpow_mul_natCast hx.le];norm_num)
  have hC₀ : 0≤c := by dsimp only [c]; positivity
  have hΩ : 0≤Ω := density_nonneg_local R y (fun p hp => (hr p hp).2)
  have hs (n : ℕ) (hn : 0<n) (hbound : n≤X+2)
      (hr' : ∀ p ∈ y.primesLE, p ∉ allowed → ¬ p ∣ n) :
      (n.divisors.card:ℝ)^m≤c*∑ d ∈ U,if d∣n then F d else 0 := by
    have hp' : n.primeFactors⊆P := by
      intro p hp
      by_cases hAllowedP : p ∈ allowed
      · exact mem_union_right _ hAllowedP
      · exact mem_union_left _ (mem_sdiff.mpr
          ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hbound,
            Nat.prime_of_mem_primeFactors hp⟩,
          fun hh => hr' p hh hAllowedP (Nat.dvd_of_mem_primeFactors hp)⟩)
    have hh := short_divisor_sum hn hY (hbound.trans_lt hlarge) m
    change _≤c*(∑ d ∈ n.divisors.filter (fun d => d≤Y^2),F d) at hh
    rwa [ChenSquareSample.RoughModel.expand_short_divisors P n (Y^2) hn hp' F] at hh
  have hF (n : ℕ) : 0≤F n := pow_nonneg (Nat.cast_nonneg _) _
  have hpoint (n : ℕ) (hn : n∈A) :
      (n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m≤
        c^2*((∑ d ∈ U,if d∣n then F d else 0)*(∑ e ∈ U,if e∣n+2 then F e else 0)) := by
    have hnx := (mem_Icc.mp (mem_filter.mp (hA hn)).1).2
    obtain ⟨hn₀,hh⟩ := hrough n hn
    exact (mul_le_mul
      (hs n hn₀ (by omega) (fun p hp hnot => (hh p hp hnot).1))
      (hs (n + 2) (by omega) (by omega) (fun p hp hnot => (hh p hp hnot).2))
      (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hC₀ (sum_nonneg (fun d _ => by split_ifs <;> simp_all)))).trans_eq (by ring)
  have hb (d e : ℕ) (hd : d∈U) (he : e∈U) :
      (F d*F e)*((A.filter (fun n => d∣n ∧ e∣n+2)).card:ℝ)≤(17*(X:ℝ)*Ω)*(G d*G e) := by
    have hd' : 0<d := (hends d hd).1
    have he' : 0<e := (hends e he).1
    have hDX : d*e≤X := Nat.cast_le.mp ((hlev d e hd he).trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/4≤1)).trans_eq (Real.rpow_one _)))
    have hh := double_divisor_count_six hProgression R y X d e A hr hA hd' he' hDX
      (hround R y (d*e) (Nat.mul_pos hd' he') hy (hlev d e hd he) hr)
    apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (hF d) (hF e))).trans_eq
    simp only [F,G,Ω,pow_add,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    rcases mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    · exact hAllowed p h
  have hEuler := hE P U (Y^2) hP
    (fun d hd => ⟨(hends d hd).1,(hends d hd).2,(mem_filter.mp hd).2⟩)
  change (∑ d ∈ U,G d)≤primeProduct P^D at hEuler
  have hSum := sum_le_sum (s:=U) (fun d hd => sum_le_sum (s:=U) (fun e he => hb d e hd he))
  simp only [←mul_sum,←sum_mul] at hSum
  apply (sum_le_sum hpoint).trans
  rw [←mul_sum,ChenSquareSample.RoughModel.double_divisor_expand]
  have hsq := pow_le_pow_left₀ (sum_nonneg (fun d _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg d))) hEuler 2
  calc
    _ ≤ c^2*((17*(X:ℝ)*Ω)*((∑ d ∈ U,G d)^2)) := mul_le_mul_of_nonneg_left (hSum.trans_eq (by ring)) (sq_nonneg c)
    _ ≤ c^2*((17*(X:ℝ)*Ω)*(primeProduct P^D)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (by norm_num) hx.le) hΩ))
        (sq_nonneg c)
    _ = _ := by rw [←pow_mul (primeProduct P),Nat.mul_comm D 2]; change c^2*(17*(X:ℝ)*Ω*primeProduct P^(2*D))=17*c^2*(X:ℝ)*Ω*primeProduct P^(2*D); ring

private theorem primeProduct_union_le (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hS : ∀ p ∈ S, p.Prime) :
    primeProduct (P ∪ S) ≤ primeProduct P * primeProduct S := by
  have hI : 1 ≤ primeProduct (P ∩ S) := product_one_le _ fun p hp => hP p (mem_inter.mp hp).1
  have hU : 0 ≤ primeProduct (P ∪ S) := zero_le_one.trans (product_one_le _ fun p hp =>
    (mem_union.mp hp).elim (hP p) (hS p))
  calc
    _ ≤ primeProduct (P ∪ S) * primeProduct (P ∩ S) := le_mul_of_one_le_right hU hI
    _ = _ := by unfold primeProduct; rw [Finset.prod_union_inter]

/-- Finitely many permitted small primes affect the comparison constant and
    leave the same six-root density and progression rounding. -/
theorem relative_divisor_moment_six_allowing (allowed : Finset ℕ)
    (hAllowed : ∀ p ∈ allowed, p.Prime) (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y z : ℕ),
    y≤z → z≤FareyBrun.cut X 131072 →
    (∀ p,p.Prime → (R p).card≤6 ∧ localMass R p≤4/5) → A⊆sifted R y 0 X →
    (∀ n ∈ A, 0 < n ∧ ∀ p ∈ y.primesLE, p ∉ allowed → ¬ p ∣ n ∧ ¬ p ∣ n + 2) →
    (∑ n ∈ A,(n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m)≤
      C*(X:ℝ)*density R z*((1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)))^D := by
  obtain ⟨C,D,hC,hm⟩ :=
    rough_divisor_moment_six upper_progressions_six absorbed_rounding_six allowed hAllowed m
  obtain ⟨K,hK,hband⟩ := prime_product_band
  let fixedEuler := primeProduct allowed
  have hFixed : 0 < fixedEuler := zero_lt_one.trans_le (product_one_le _ hAllowed)
  refine ⟨C * K ^ (30 + D) * fixedEuler ^ D, 30 + D, by positivity, ?_⟩
  filter_upwards [hm,eventually_ge_atTop (2:ℕ)] with X hX hx R A y z hyz hz hr hA hn
  have hzX : z≤X := hz.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  let L := (1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1))
  have hden : 0≤1+Real.log ((y:ℝ)+1) := by
    have h := Real.log_nonneg (show 1≤(y:ℝ)+1 by linarith only [Nat.cast_nonneg (α:=ℝ) y])
    linarith only [h]
  have hL : 0≤L := div_nonneg (by have := Real.log_nonneg (show 1≤(X:ℝ)+3 by linarith only [Nat.cast_nonneg (α:=ℝ) X]); linarith) hden
  have h₁ := hband (X+2) y (by omega)
  have he : ((X+2:ℕ):ℝ)+1=(X:ℝ)+3 := by push_cast; ring
  rw [he,mul_div_assoc] at h₁
  have h₂ : primeProduct (z.primesLE\y.primesLE)≤K*L := by
    apply (hband z y hyz).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    apply div_le_div_of_nonneg_right _ hden
    have hg := Real.log_le_log (by positivity : 0<(z:ℝ)+1) (show (z:ℝ)+1≤(X:ℝ)+3 by linarith only [show (z:ℝ)≤X from Nat.cast_le.mpr hzX])
    linarith only [hg]
  have hprod (S : Finset ℕ) (hs : ∀ p ∈ S,p.Prime) : 0≤primeProduct S :=
    prod_nonneg (fun p hp => by
      have hh : (2:ℝ)≤p := Nat.ofNat_le_cast.mpr (hs p hp).two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hh])))
  have hp (w : ℕ) : 0≤primeProduct (w.primesLE\y.primesLE) :=
    hprod _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hUp :
      primeProduct (((X + 2).primesLE \ y.primesLE) ∪ allowed) ≤ K * L * fixedEuler :=
    (primeProduct_union_le _ _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
      hAllowed).trans (mul_le_mul_of_nonneg_right h₁ hFixed.le)
  have hUpNonneg : 0 ≤ primeProduct (((X + 2).primesLE \ y.primesLE) ∪ allowed) :=
    hprod _ fun p hp => (mem_union.mp hp).elim
      (fun h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1) (hAllowed p)
  have hV := density_nonneg_local R z (fun p hp => (hr p hp).2)
  have hd := (density_cut_six R hyz hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp z) h₂ 30) hV)
  apply (hX R A y (hyz.trans hz) hr hA hn).trans
  calc
    _ ≤ C * (X : ℝ) * (density R z * (K * L) ^ 30) * (K * L * fixedEuler) ^ D :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
        (pow_le_pow_left₀ hUpNonneg hUp D) (pow_nonneg hUpNonneg _) (by positivity)
    _ = _ := by dsimp only [L]; rw [pow_add,pow_add]; simp only [mul_pow]; ring

theorem relative_divisor_moment_six (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y z : ℕ),
    y≤z → z≤FareyBrun.cut X 131072 →
    (∀ p,p.Prime → (R p).card≤6 ∧ localMass R p≤4/5) → A⊆sifted R y 0 X →
    (∀ n ∈ A,0<n ∧ ∀ p ∈ y.primesLE,¬p∣n ∧ ¬p∣n+2) →
    (∑ n ∈ A,(n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m)≤
      C*(X:ℝ)*density R z*((1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)))^D := by
  obtain ⟨C, D, hC, hBounds⟩ := relative_divisor_moment_six_allowing ∅ (by simp) m
  refine ⟨C, D, hC, hBounds.mono ?_⟩
  intro X hX R A y z hyz hz hLocal hA hClean
  exact hX R A y z hyz hz hLocal hA fun n hn =>
    ⟨(hClean n hn).1, fun p hp _ => (hClean n hn).2 p hp⟩

/-- The signed selector error is paid by the absolute right residual, while
    each old debit keeps the exact selector. -/
theorem selector_transfer {ν₁ ν₂ m₁ m₂ u₁ u₂ v₁ v₂ f U : ℝ}
    (hν : 0 ≤ ν₂) (hm : 0 ≤ m₁) (hf : 0 ≤ f) (hU : f ≤ U)
    (h₁ : m₁ + u₁ - v₁ ≤ ν₁) (h₂ : m₂ + u₂ - v₂ ≤ ν₂) :
    m₁ * m₂ * f + u₁ * ν₂ * f + m₁ * u₂ * U -
      v₁ * ν₂ * f - m₁ * v₂ * f - m₁ * |u₂| * (U - f) ≤ ν₁ * ν₂ * f := by
  have hLeft := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hν hf)
  have hRight := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hm hf)
  have hGap := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_abs_self u₂) (sub_nonneg.mpr hU)) hm
  nlinarith only [hLeft, hRight, hGap]

#print axioms selector_transfer
#print axioms density_cut_six
#print axioms absorbed_rounding_six
#print axioms relative_divisor_moment_six_allowing
#print axioms relative_divisor_moment_six

end QuantRowsToJoint39Moment
