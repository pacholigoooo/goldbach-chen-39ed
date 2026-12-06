import Chen39FiveDilatedOmegaRelative
import Chen39CofactorPrimeBands

/-! A prime-divisor band on the actual left summand in the dilated branch. -/
namespace Chen39FiveDilatedPrimeBand

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedScale (long long_tendsto)
open Chen39FiveDilatedMoment (roots roots_local roots_local_eight)
open Chen39FiveDilatedMasks (roots_of_both)
open Chen39FiveDilatedGeometry (rightValue)
open Chen39FiveDilatedDensity (eventually_density_log_seven)
open Chen39FiveNormalized (restored)
open ChenEightAffineMoment39 (SingleResidue residue_positive_slope logRatio)
open Chen39CofactorPrimeBands (factorBand eventually_factor_band_reciprocal)
open scoped Classical BigOperators Topology

open private ChenEightAffineMoment39.divisor_row_count from ChenEightAffineMoment39
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenSquareSample.RoughModel.primes_eq ChenSquareSample.ChenMinor.tendsto_triple_nat
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

noncomputable def hitsLeft (A P : Finset ℕ) : Finset ℕ :=
  A.filter fun v => ∃ r ∈ P, r ∣ restored v

theorem upper_mem_band {z r : ℕ} {a b : ℝ} (hr : r ∈ factorBand z a b) :
    r.Prime ∧ r ≤ powerFloor z b := by
  obtain ⟨h,hr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hr).1
  exact ⟨hr,h⟩

theorem witnesses_subset_sifted {N S Y : ℕ} : witnesses N S Y ⊆ sifted (roots S) Y 0 (3*long N) := by
  intro v hv
  obtain ⟨hV,hU,_,_,hL,hR⟩ := mem_filter.mp hv
  obtain ⟨hv₀,hv₁⟩ := mem_Ioc.mp hV
  have hvS : v ≤ S := by have := (mem_Ioc.mp hU).1; omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by unfold long; omega⟩,?_⟩
  intro p hp
  exact roots_of_both (right := false) (by omega) hvS hL hR p (by rwa [← ChenSquareSample.RoughModel.primes_eq])

set_option maxHeartbeats 1000000 in
/-- A mark costs its prime reciprocal in the actual seven-root product.
Marks below `Y` have an empty fiber by the genuine left mask. -/
theorem marked_band_card {N S Y : ℕ} {A P : Finset ℕ} (hY : 7 ≤ Y)
    (hA : A ⊆ witnesses N S Y)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≤ 3*long N)
    (hErr : ∀ r ∈ P, (((Y^(8*(256+2)) : ℕ) : ℝ)^2) ≤
      (((3*long N : ℕ) : ℝ)/(r : ℝ))*density (roots S) Y) :
    ((hitsLeft A P).card : ℝ) ≤
      9*((3*long N : ℕ) : ℝ)*density (roots S) Y*(∑ r ∈ P,1/(r : ℝ)) := by
  let X := 3*long N
  let V := density (roots S) Y
  let R (r : ℕ) := A.filter (fun v => r ∣ restored v)
  have hV : 0 ≤ V := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  have hResidue : SingleResidue A restored := by
    apply residue_positive_slope (a := 5) (b := 0) (c := 2) (Or.inr rfl)
    intro v hv
    have hI := (mem_Ioc.mp (mem_filter.mp (hA hv)).1).1
    unfold restored
    omega
  have hOne (r : ℕ) (hr : r ∈ P) : ((R r).card : ℝ) ≤ 9*(X : ℝ)*V*(1/(r : ℝ)) := by
    obtain ⟨hPrime,hX⟩ := hP r hr
    by_cases hYr : r ≤ Y
    · have hEmpty : R r=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,h₀⟩ := mem_filter.mp hv
        have hL := (mem_filter.mp (hA hv)).2.2.2.2.1
        exact (hL r (Nat.mem_primesLE.mpr ⟨hYr,hPrime⟩)).2.2 h₀
      rw [hEmpty,card_empty,Nat.cast_zero]
      positivity
    have hC₅ : r.Coprime 5 := hPrime.coprime_iff_not_dvd.mpr fun hh =>
      (not_le_of_gt (by omega : 5 < r)) (Nat.le_of_dvd (by decide) hh)
    have hCP : r.Coprime (primorial Y) := hPrime.coprime_iff_not_dvd.mpr fun hh =>
      hYr (hPrime.dvd_primorial_iff.mp hh)
    exact (ChenEightAffineMoment39.divisor_row_count (roots S) restored A hPrime.pos hX hC₅ hCP
      (roots_local_eight S) (hA.trans witnesses_subset_sifted) hResidue (hErr r hr)).trans_eq (by ring)
  have hUnion : hitsLeft A P = P.biUnion R := by
    ext v
    simp only [hitsLeft,R,mem_filter,mem_biUnion]
    tauto
  calc
    _ ≤ ∑ r ∈ P, ((R r).card : ℝ) := by rw [hUnion]; exact_mod_cast card_biUnion_le (s := P) (t := R)
    _ ≤ ∑ r ∈ P, 9*(X : ℝ)*V*(1/(r : ℝ)) := sum_le_sum hOne
    _ = _ := by rw [mul_sum]

private theorem density_zoom :
    ∃ C : ℝ, 0 < C ∧ ∀ (S B Y w : ℕ) (ζ : ℝ), Y ≤ w → w ≤ B →
      2 ≤ Y → 0 < ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) →
        density (roots S) Y ≤ C*density (roots S) w*(1/ζ)^7 := by
  obtain ⟨C,hC,hFactor⟩ := ChenEightDensity39.density_cut_of_radius 7
  obtain ⟨K,hK,hProduct⟩ := prime_product_band
  have hK' := zero_lt_one.trans_le hK
  refine ⟨C*K^7,by positivity,?_⟩
  intro S B Y w ζ hYw hw hY hζ hζ₁ hLog
  have hBase : 0 ≤ primeProduct (w.primesLE \ Y.primesLE) := zero_le_one.trans
    (product_one_le _ fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hw' : (w : ℝ) ≤ B := Nat.cast_le.mpr hw
  have hLogw : Real.log ((w : ℝ)+1) ≤ Real.log ((B : ℝ)+3) :=
    Real.log_le_log (by positivity) (by linarith only [hw'])
  have hDen : 0 < 1+Real.log ((Y : ℝ)+1) := by
    have := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Y] : 1 ≤ (Y : ℝ)+1)
    linarith only [this]
  have hBand : primeProduct (w.primesLE \ Y.primesLE) ≤ K*(1/ζ) := calc
    _ ≤ K*((1+Real.log ((w : ℝ)+1))/(1+Real.log ((Y : ℝ)+1))) := by
      rw [← mul_div_assoc]
      exact hProduct w Y hYw
    _ ≤ K*logRatio B Y := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add le_rfl hLogw) hDen.le) hK'.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (full_log_ratio hζ hζ₁ (by omega) hLog) hK'.le
  have hV : 0 ≤ density (roots S) w := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  calc
    _ ≤ _ := hFactor (roots S) Y w hYw (roots_local S)
    _ ≤ C*density (roots S) w*(K*(1/ζ))^7 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hBase hBand 7) (mul_nonneg hC.le hV)
    _ = _ := by rw [mul_pow]; ring

set_option maxHeartbeats 1500000 in
/-- Uniform thin-band debit at the same anchor density as the true lower
bound. The physical target `5*S-1` is the scale of the marked band. -/
theorem eventual_thin_band :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b γ ε : ℝ}, 0 < a → a ≤ b → b ≤ 3/4 → 0 < γ →
      γ ≤ 1/33024 → 0 < ε → ∀ᶠ N : ℕ in atTop,
        ∀ (S w : ℕ) (ζ : ℝ) (A : Finset ℕ),
          let X := 3*long N
          let Y := powerFloor (3*N) γ
          5*N ≤ 2*S → 2*S ≤ 7*N → Y ≤ w → w ≤ X → 0 < ζ → ζ ≤ 1 →
          ζ*Real.log ((X : ℝ)+3) ≤ Real.log (Y : ℝ) → A ⊆ witnesses N S Y →
          ((hitsLeft A (factorBand (5*S-1) a b)).card : ℝ) ≤
            C*(N : ℝ)*density (roots S) w*(1/ζ)^7*((b-a)/a+ε) := by
  obtain ⟨C,hC,hZoom⟩ := density_zoom
  obtain ⟨A₀,hA₀,hDensity⟩ := eventually_density_log_seven
  refine ⟨162*C,by positivity,?_⟩
  intro a b γ ε ha hab hb hγ hγ' hε
  have hXinf := ChenSquareSample.ChenMinor.tendsto_triple_nat.comp long_tendsto
  have hY := ((tendsto_rpow_atTop hγ).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ChenSquareSample.ChenMinor.tendsto_triple_nat)).eventually_ge_atTop 7
  have hLog := hXinf.eventually (ChenPrescribedProgressions.log_power_le 7 (by norm_num : (0 : ℝ) < 1/8)
    (show 0 < A₀/2 by positivity))
  obtain ⟨k,hRec⟩ := eventually_atTop.mp (eventually_factor_band_reciprocal ha hab hε)
  filter_upwards [hY,hLog,long_tendsto.eventually hDensity,eventually_ge_atTop (max 16 (k+2))] with
    N hY hLog hDensity hN S w ζ A X Y hS hS' hYw hw hζ hζ₁ hYLog hA
  let t := 5*S-1
  let L := Real.log (X : ℝ)
  let V := density (roots S) w
  let VY := density (roots S) Y
  let P := factorBand t a b
  change L^7 ≤ A₀/2*(X : ℝ)^(1/8 : ℝ) at hLog
  have hN₁ : 16 ≤ N := (le_max_left ..).trans hN
  have hZ : (16 : ℝ) ≤ X := by exact_mod_cast (show 16 ≤ X by dsimp only [X,long]; omega)
  have hX₁ : 1 ≤ (X : ℝ) := (by norm_num : (1 : ℝ) ≤ 16).trans hZ
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hL : 0 < L := Real.log_pos ((by norm_num : (1 : ℝ) < 16).trans_le hZ)
  have hV : 0 ≤ V := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  have hVY : 0 ≤ VY := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  have hY₇ : 7 ≤ Y := Nat.le_floor hY
  have ht₀ : 1 ≤ t := by dsimp only [t]; omega
  have ht : (t : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast (show t ≤ 2*X by dsimp only [t,X,long]; omega)
  have hXn : (X : ℝ) ≤ 18*(N : ℝ) := by exact_mod_cast (show X ≤ 18*N by dsimp only [X,long]; omega)
  have hY' : (Y : ℝ) ≤ (X : ℝ)^γ := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by dsimp only [X,long]; omega)) hγ.le)
  have hPow : (((Y^(8*(256+2)) : ℕ) : ℝ)^2) ≤ (X : ℝ)^(1/8 : ℝ) := calc
    _ = (Y : ℝ)^4128 := by rw [Nat.cast_pow,← pow_mul]
    _ ≤ ((X : ℝ)^γ)^4128 := pow_le_pow_left₀ (Nat.cast_nonneg _) hY' 4128
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      apply Real.rpow_le_rpow_of_exponent_le hX₁
      norm_num only [Nat.cast_ofNat]
      linarith only [hγ']
  have hBand (r : ℕ) (hr : r ∈ P) : r.Prime ∧ (r : ℝ) ≤ 2*(X : ℝ)^(3/4 : ℝ) := by
    obtain ⟨hP,hB⟩ := upper_mem_band hr
    have hR := (Nat.cast_le.mpr hB).trans (Nat.floor_le (by positivity : 0 ≤ (t : ℝ)^b))
    refine ⟨hP,hR.trans ?_⟩
    calc
      _ ≤ ((t : ℝ))^(3/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ht₀) hb
      _ ≤ (2*(X : ℝ))^(3/4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hX₀.le]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3/4 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one 2)) (by positivity)
  have hMarks (r : ℕ) (hr : r ∈ P) : r.Prime ∧ r ≤ X := by
    obtain ⟨hP,hR⟩ := hBand r hr
    have hRoot : (2 : ℝ) ≤ (X : ℝ)^(1/4 : ℝ) := by
      have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hZ (by norm_num : (0 : ℝ) ≤ 1/4)
      have hconst : (16 : ℝ)^(1/4 : ℝ)=2 := by
        rw [show (16 : ℝ)=2^4 by norm_num,← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rwa [hconst] at hh
    have hR' : (r : ℝ) ≤ X := hR.trans (calc
      _ ≤ (X : ℝ)^(1/4 : ℝ)*(X : ℝ)^(3/4 : ℝ) := mul_le_mul_of_nonneg_right hRoot (by positivity)
      _ = _ := by rw [← Real.rpow_add hX₀]; norm_num)
    exact ⟨hP,Nat.cast_le.mp hR'⟩
  have hErr (r : ℕ) (hr : r ∈ P) : (((Y^(8*(256+2)) : ℕ) : ℝ)^2) ≤ (X : ℝ)/r*VY := by
    obtain ⟨hP,hR⟩ := hBand r hr
    have hDiv : (X : ℝ)^(1/4 : ℝ)/2 ≤ (X : ℝ)/r := calc
      _ = (X : ℝ)/(2*(X : ℝ)^(3/4 : ℝ)) := by
        have hh : (X : ℝ)/(X : ℝ)^(3/4 : ℝ) = (X : ℝ)^(1/4 : ℝ) := calc
          _ = (X : ℝ)^(1 : ℝ)/(X : ℝ)^(3/4 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hX₀]; norm_num
        rw [div_mul_eq_div_div_swap,hh]
      _ ≤ _ := div_le_div_of_nonneg_left hX₀.le (Nat.cast_pos.mpr hP.pos) hR
    have hd := hDensity S Y (hYw.trans hw)
    have hErr' : (X : ℝ)^(1/8 : ℝ) ≤ ((X : ℝ)^(1/4 : ℝ)/2)*(A₀/L^7) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hL 7)).mpr
      calc
        _ ≤ (X : ℝ)^(1/8 : ℝ)*(A₀/2*(X : ℝ)^(1/8 : ℝ)) := mul_le_mul_of_nonneg_left hLog (by positivity)
        _ = (A₀/2)*((X : ℝ)^(1/8 : ℝ)*(X : ℝ)^(1/8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hX₀,show (1/8 : ℝ)+1/8=1/4 by norm_num]; ring
    exact hPow.trans (hErr'.trans (mul_le_mul hDiv hd (by positivity) (by positivity)))
  have hK : k ≤ t := by dsimp only [t]; omega
  have hr := hRec t hK
  have hZoom' := hZoom S X Y w ζ hYw hw (by omega) hζ hζ₁ hYLog
  calc
    _ ≤ 9*(X : ℝ)*VY*(∑ r ∈ P,1/(r : ℝ)) := marked_band_card hY₇ hA hMarks hErr
    _ ≤ (9*(18*(N : ℝ)))*(C*V*(1/ζ)^7)*((b-a)/a+ε) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hXn (by norm_num)) hZoom' hVY (by positivity)) hr
        (sum_nonneg fun r _ => by positivity) (by positivity)
    _ = _ := by ring

#print axioms marked_band_card
#print axioms eventual_thin_band

end Chen39FiveDilatedPrimeBand
