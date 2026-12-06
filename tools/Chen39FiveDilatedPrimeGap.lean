import Chen39FiveDilatedPrimeBand

/-! Uniform gap between the largest and the geometric-mean left factor. -/
namespace Chen39FiveDilatedPrimeGap

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedScale (long)
open Chen39FiveDilatedMoment (roots)
open Chen39FiveDilatedPrimeBand (hitsLeft eventual_thin_band)
open Chen39FiveNormalized (restored)
open Chen39CofactorPrimeBands (factorBand)
open scoped Classical BigOperators Topology

noncomputable def lowExponent (j : ℕ) (δ : ℝ) : ℝ := 1/(j : ℝ)-δ
noncomputable def highExponent (j : ℕ) (δ : ℝ) : ℝ := 1/(j : ℝ)+δ

noncomputable def centeredBands (T K : ℕ) (δ : ℝ) : Finset ℕ :=
  (Icc 2 K).biUnion (fun j => factorBand T (lowExponent j δ) (highExponent j δ))

def separated (T p : ℕ) (δ : ℝ) : Prop :=
  1 < p.primeFactorsList.length →
    ∃ r : ℕ, r.Prime ∧ r∣p ∧ (T : ℝ)^(highExponent p.primeFactorsList.length δ) < (r : ℝ)

private theorem exponents {j K : ℕ} {δ : ℝ} (hK : 2 ≤ K) (hj : j ∈ Icc 2 K)
    (hδ : 0 < δ) (hδK : δ ≤ 1/(4*(K : ℝ))) :
    1/(2*(K : ℝ)) ≤ lowExponent j δ ∧ lowExponent j δ ≤ highExponent j δ ∧ highExponent j δ ≤ 3/4 := by
  obtain ⟨h₂,h₁⟩ := mem_Icc.mp hj
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj₂ : (2 : ℝ) ≤ j := by exact_mod_cast h₂
  have hjK : (j : ℝ) ≤ K := by exact_mod_cast h₁
  have hL := one_div_le_one_div_of_le (by linarith only [hj₂] : 0 < (j : ℝ)) hjK
  have hU := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hj₂
  have hK₂ : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hδU := hδK.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
    (by linarith only [hK₂]))
  have hBase : 1/(2*(K : ℝ)) = (1/(4*(K : ℝ)))*2 := by field_simp [hK₀.ne']; ring
  have hBase' : 1/(K : ℝ) = (1/(4*(K : ℝ)))*4 := by field_simp [hK₀.ne']
  unfold lowExponent highExponent
  refine ⟨?_,by linarith only [hδ],by linarith only [hU,hδU]⟩
  rw [hBase]
  rw [hBase'] at hL
  have hQ : 0 < 1/(4*(K : ℝ)) := by positivity
  linarith only [hL,hδK,hQ]

set_option maxHeartbeats 800000 in
theorem separation_of_no_band {T p K : ℕ} {δ : ℝ} (hT : 1 ≤ T) (hp : p ≠ 0)
    (hT₄ : T ≤ 4*p) (hK : 2 ≤ K) (hΩ : p.primeFactorsList.length ≤ K)
    (hδ : 0 < δ) (hδK : δ ≤ 1/(4*(K : ℝ))) (hGrow : (4 : ℝ) < (T : ℝ)^δ)
    (hNo : ¬ ∃ r ∈ centeredBands T K δ,r∣p) : separated T p δ := by
  intro hj
  let j := p.primeFactorsList.length
  let a := lowExponent j δ
  let b := highExponent j δ
  have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hT₀ : 0 < (T : ℝ) := zero_lt_one.trans_le hT'
  have hj' : j ∈ Icc 2 K := mem_Icc.mpr ⟨by omega,hΩ⟩
  have hj₀ : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 ≤ a := le_trans (by positivity : 0 ≤ 1/(2*(K : ℝ))) (exponents hK hj' hδ hδK).1
  by_contra hBad
  have hSmall (r : ℕ) (hr : r ∈ p.primeFactorsList) : r ≤ powerFloor T a := by
    have hP := Nat.prime_of_mem_primeFactorsList hr
    have hd := Nat.dvd_of_mem_primeFactorsList hr
    have hHigh : (r : ℝ) ≤ (T : ℝ)^b := le_of_not_gt fun hh => hBad ⟨r,hP,hd,hh⟩
    by_contra! hLow
    apply hNo
    refine ⟨r,mem_biUnion.mpr ⟨j,hj',mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hHigh,hP⟩,?_⟩⟩,hd⟩
    exact fun hh => (not_le_of_gt hLow) (Nat.mem_primesLE.mp hh).1
  have hProd : p ≤ (powerFloor T a)^j :=
    (Nat.prod_primeFactorsList hp).symm.le.trans (List.prod_le_pow_length _ _ hSmall)
  have hh : (p : ℝ) ≤ (T : ℝ)^((j : ℝ)*a) := calc
    _ ≤ ((powerFloor T a : ℕ) : ℝ)^j := by exact_mod_cast hProd
    _ ≤ ((T : ℝ)^a)^j := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg T),mul_comm a]
  have hD : δ ≤ (j : ℝ)*δ := le_mul_of_one_le_left hδ.le (Nat.one_le_cast.mpr (by omega))
  have hGrow' := hGrow.trans_le (Real.rpow_le_rpow_of_exponent_le hT' hD)
  have hSum : (j : ℝ)*a + (j : ℝ)*δ=1 := by dsimp only [a,lowExponent]; field_simp [hj₀.ne']; ring
  have hContr := calc
    (T : ℝ) ≤ 4*(p : ℝ) := by exact_mod_cast hT₄
    _ ≤ 4*(T : ℝ)^((j : ℝ)*a) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ < (T : ℝ)^((j : ℝ)*δ)*(T : ℝ)^((j : ℝ)*a) := mul_lt_mul_of_pos_right hGrow' (by positivity)
    _ = (T : ℝ) := by rw [mul_comm,← Real.rpow_add hT₀,hSum,Real.rpow_one]
  exact (lt_irrefl _ hContr)

set_option maxHeartbeats 2000000 in
/-- All centered bands from `2` through the cap can be removed at the
common seven-root density, with an explicit positive width in the proof. -/
theorem eventual_centered_loss {c γ ζ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hγ' : γ ≤ 1/33024)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) {K : ℕ} (hK : 2 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/(4*(K : ℝ)) ∧
      ∀ᶠ N : ℕ in atTop,
        ∀ (S w : ℕ) (A : Finset ℕ),
          let X := 3*long N
          let Y := powerFloor (3*N) γ
          5*N ≤ 2*S → 2*S ≤ 7*N → Y ≤ w → w ≤ X →
          ζ*Real.log ((X : ℝ)+3) ≤ Real.log (Y : ℝ) → A ⊆ witnesses N S Y →
          ((hitsLeft A (centeredBands (5*S-1) K δ)).card : ℝ) ≤ c*(N : ℝ)*density (roots S) w := by
  obtain ⟨C,hC,hBand⟩ := eventual_thin_band
  let B := C*(1/ζ)^7
  let J := Icc 2 K
  let δ := min (1/(4*(K : ℝ))) (c/(16*B*(K : ℝ)^2))
  let ε := 4*(K : ℝ)*δ
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδK : δ ≤ 1/(4*(K : ℝ)) := min_le_left ..
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨δ,hδ,hδK,?_⟩
  have hEach (j : ℕ) (hj : j ∈ J) := exponents hK hj hδ hδK
  have hAll := (Filter.eventually_all_finset J).mpr (fun j hj =>
    hBand ((by positivity : 0 < 1/(2*(K : ℝ))).trans_le (hEach j hj).1)
      (hEach j hj).2.1 (hEach j hj).2.2 hγ hγ' hε)
  filter_upwards [hAll] with N hAll S w A X Y hN₁ hN₂ hYw hw hLog hA
  let T := 5*S-1
  let V := density (roots S) w
  let A' (j : ℕ) := hitsLeft A (factorBand T (lowExponent j δ) (highExponent j δ))
  have hV : 0 ≤ V := (ChenEightDensity39.density_pos _ _ fun p hp => (Chen39FiveDilatedMoment.roots_local S p hp).2).le
  have hSum (j : ℕ) (hj : j ∈ J) : ((A' j).card : ℝ) ≤ (8*B*(K : ℝ)*δ)*((N : ℝ)*V) := by
    let a := lowExponent j δ
    let b := highExponent j δ
    have ha : 0 < a := (by positivity : 0 < 1/(2*(K : ℝ))).trans_le (hEach j hj).1
    have hOne : 1/a ≤ 2*(K : ℝ) := by
      apply (div_le_iff₀ ha).mpr
      exact (div_le_iff₀ (show 0 < 2*(K : ℝ) by positivity)).mp (hEach j hj).1 |>.trans_eq (mul_comm _ _)
    have hTot : (b-a)/a+ε ≤ 8*(K : ℝ)*δ := calc
      _ = (2*δ)*(1/a)+ε := by dsimp only [a,b,lowExponent,highExponent]; ring
      _ ≤ (2*δ)*(2*(K : ℝ))+ε := add_le_add (mul_le_mul_of_nonneg_left hOne (by positivity)) le_rfl
      _ = _ := by dsimp only [ε]; ring
    have hb := hAll j hj S w ζ A hN₁ hN₂ hYw hw hζ hζ' hLog hA
    exact (hb.trans (mul_le_mul_of_nonneg_left hTot (by positivity))).trans_eq (by dsimp only [B]; ring)
  have hUnion : hitsLeft A (centeredBands T K δ) = J.biUnion A' := by
    ext v
    simp only [hitsLeft,centeredBands,A',J,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hv,r,⟨j,hj,hr⟩,hd⟩
      exact ⟨j,hj,hv,r,hr,hd⟩
    · rintro ⟨j,hj,hv,r,hr,hd⟩
      exact ⟨hv,r,⟨j,hj,hr⟩,hd⟩
  have hJ : (J.card : ℝ) ≤ K := Nat.cast_le.mpr (by dsimp only [J]; rw [Nat.card_Icc]; omega)
  have hδ' : δ ≤ c/(16*B*(K : ℝ)^2) := min_le_right ..
  have hScalar : 8*B*(K : ℝ)^2*δ ≤ c := by
    calc
      _ ≤ (8*B*(K : ℝ)^2)*(c/(16*B*(K : ℝ)^2)) := mul_le_mul_of_nonneg_left hδ' (by positivity)
      _ = c/2 := by field_simp [hB.ne',hK₀.ne']; ring
      _ ≤ _ := by linarith only [hc]
  rw [hUnion]
  calc
    _ ≤ ∑ j ∈ J, ((A' j).card : ℝ) := by exact_mod_cast card_biUnion_le (s := J) (t := A')
    _ ≤ ∑ _j ∈ J, (8*B*(K : ℝ)*δ)*((N : ℝ)*V) := sum_le_sum hSum
    _ = (J.card : ℝ)*((8*B*(K : ℝ)*δ)*((N : ℝ)*V)) := by simp
    _ ≤ (K : ℝ)*((8*B*(K : ℝ)*δ)*((N : ℝ)*V)) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = (8*B*(K : ℝ)^2*δ)*((N : ℝ)*V) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hScalar (by positivity)).trans_eq (by ring)

#print axioms separation_of_no_band
#print axioms eventual_centered_loss

end Chen39FiveDilatedPrimeGap
