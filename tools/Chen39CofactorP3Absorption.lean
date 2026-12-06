import Chen39CofactorP4Supply
import Chen39CofactorP3Radii
import Chen39FixedCofactorSquarefree

/-! Uniform low-sieve and square-tail costs for the five-segment
Richert calculation, at its exact integer cutoffs. -/

namespace Chen39CofactorP3Absorption

open Finset Filter FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorP3Radii Chen39CofactorP4Hybrid Chen39CofactorP4Rank
open Chen39CofactorBVRows Chen39CofactorBVWeight ChenSquareTailLarge
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology Asymptotics
noncomputable section

open private Chen39CofactorP4Supply.rowLength Chen39CofactorP4Supply.totalError
  from Chen39CofactorP4Supply
open private Chen39CofactorRoughSupply.unitProduct Chen39CofactorRoughSupply.unitProduct_eq
  Chen39CofactorRoughSupply.unitProduct_nonneg Chen39CofactorRoughSupply.blockCount_le
  from Chen39CofactorRoughSupply
open private Chen39CofactorDensityScale.scaleLog from Chen39CofactorDensityScale
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree

def richertMain (X n K : ℕ) : ℝ :=
  Chen39CofactorP4Supply.rowLength X * Chen39CofactorRoughSupply.unitProduct n (lowCut X K) *
    bandDensity (lowCut X K) (lowerCut (richertBase X))

def rankGap (K : ℕ) : ℝ :=
  Real.exp (lowRankError K) - 1 + lowRankError K * Real.exp (lowRankError K)

theorem rankGap_isLittleO : rankGap =o[atTop] lowExponent := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_rank_gap_le_lowExponent hc] with K hK
  have he : 0 ≤ lowRankError K := by unfold lowRankError; positivity
  have heExp : 1 ≤ Real.exp (lowRankError K) := Real.one_le_exp_iff.mpr he
  have hNonneg : 0 ≤ rankGap K := sub_nonneg.mpr heExp |>.trans
    (le_add_of_nonneg_right (mul_nonneg he (Real.exp_pos _).le))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hNonneg,
    abs_of_pos (lowExponent_pos K)]
  exact hK.2

def highSquareDebit (X Z : ℕ) : ℝ :=
  Real.log (X : ℝ) * (largeSquareTail X 1 (Z-1)).card

/-- One prime log per shifted integer; the square divisor is at least Z. -/
theorem weighted_high_square_le {X Z : ℕ} (A : Finset ℕ)
    (hSize : ∀ u ∈ A, 0 < 5*u-2 ∧ 5*u-2 ≤ X)
    (hRough : ∀ u ∈ A, ∀ r : ℕ, r.Prime → r ∣ 5*u-2 → Z ≤ r) :
    (∑ u ∈ A.filter (fun u => ¬Squarefree (5*u-2)), bvPrimeWeight u) ≤ highSquareDebit X Z := by
  let S := A.filter (fun u => ¬Squarefree (5*u-2))
  have hCard : S.card ≤ (largeSquareTail X 1 (Z-1)).card := by
    apply card_le_card_of_injOn (fun u : ℕ => 5*u-2-1)
    · intro u hu
      obtain ⟨huA, huSq⟩ := mem_filter.mp hu
      obtain ⟨hPos,hHi⟩ := hSize u huA
      obtain ⟨r,hr,hd⟩ : ∃ r : ℕ, r.Prime ∧ r*r ∣ 5*u-2 := by
        simpa only [Nat.squarefree_iff_prime_squarefree,not_forall,not_not,exists_prop] using huSq
      have hR := hRough u huA r hr ((dvd_mul_right r r).trans hd)
      have hr₀ := hr.pos
      exact mem_filter.mpr ⟨mem_range.mpr (show 5*u-2-1<X+1 by omega),r,by omega,
        by rwa [pow_two,show 5*u-2-1+1=5*u-2 by omega]⟩
    · intro u hu v hv he
      have hU := (hSize u (mem_filter.mp hu).1).1
      have hV := (hSize v (mem_filter.mp hv).1).1
      change 5*u-2-1=5*v-2-1 at he
      omega
  change (∑ u ∈ S, bvPrimeWeight u) ≤ _
  calc
    _ ≤ ∑ _u ∈ S, Real.log (X : ℝ) := by
      apply sum_le_sum
      intro u hu
      have hTX := (hSize u (mem_filter.mp hu).1).2
      have huX : u ≤ X := by omega
      unfold bvPrimeWeight
      split_ifs with hp
      · exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr huX)
      · exact Real.log_natCast_nonneg _
    _ = Real.log (X : ℝ) * (S.card : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCard) (Real.log_natCast_nonneg X)

/-- The band density lower bound is linear in the low-cutoff exponent,
with a constant independent of the subsequently fixed rank K. -/
theorem eventually_richert_band_density :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∀ᶠ X : ℕ in atTop,
      c * lowExponent K ≤ bandDensity (lowCut X K) (lowerCut (richertBase X)) := by
  obtain ⟨c,hc,hTail⟩ := Chen39CofactorDensityScale.linearTail_lower
  refine ⟨c/3,by positivity,?_⟩
  intro K
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  filter_upwards [eventually_richert_radii K,hLog,eventually_ge_atTop (1:ℕ)] with X hRadii hL hX
  let y := lowCut X K
  let B := richertBase X
  let Z := lowerCut B
  let L := Real.log (X:ℝ)
  have hL₁ : 1 ≤ L := hL
  obtain ⟨hB,hy,hyB,_,hZX,_⟩ := hRadii
  have hBZ : B ≤ Z := by
    simpa only [Z,lowerCut,pow_one] using Nat.pow_le_pow_right (by omega : 0<B) (by decide : 1≤16)
  have hyZ : y ≤ Z-1 := by omega
  have hX₀ : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  have hLogY := Real.log_le_log (Real.rpow_pos_of_pos hX₀ (lowExponent K))
    (Nat.lt_floor_add_one ((X : ℝ) ^ lowExponent K)).le
  rw [Real.log_rpow hX₀] at hLogY
  change lowExponent K * L ≤ Real.log ((y:ℝ)+1) at hLogY
  have hLogZ : Chen39CofactorDensityScale.scaleLog (Z-1) ≤ 3*L := by
    have hC : ((Z-1:ℕ):ℝ)+1=(Z:ℝ) := by exact_mod_cast (by omega : Z-1+1=Z)
    unfold Chen39CofactorDensityScale.scaleLog
    rw [hC]
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<Z))
      (Nat.cast_le.mpr (hZX.trans (Nat.div_le_self X 6)))
    linarith only [h,hL₁,show L=Real.log (X:ℝ) from rfl]
  have hLogZ₀ : 0 < Chen39CofactorDensityScale.scaleLog (Z-1) := by
    unfold Chen39CofactorDensityScale.scaleLog
    exact add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hRatio : lowExponent K/3 ≤
      Chen39CofactorDensityScale.scaleLog y / Chen39CofactorDensityScale.scaleLog (Z-1) := by
    apply (le_div_iff₀ hLogZ₀).mpr
    have hNum : lowExponent K*L ≤ Chen39CofactorDensityScale.scaleLog y := by
      unfold Chen39CofactorDensityScale.scaleLog
      linarith only [hLogY]
    calc
      _ ≤ (lowExponent K/3)*(3*L) :=
        mul_le_mul_of_nonneg_left hLogZ (div_nonneg (lowExponent_pos K).le (by norm_num))
      _ = _ := by ring
      _ ≤ _ := hNum
  change (c/3)*lowExponent K ≤ bandDensity y Z
  rw [bandDensity_eq (by omega : 2≤y)]
  calc
    _ = c*(lowExponent K/3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hRatio hc.le).trans (hTail y (Z-1) (by omega) hyZ)

theorem high_square_debit_le {X : ℕ} (hX : 1 ≤ X) (hB : 2 ≤ richertBase X) :
    highSquareDebit X (lowerCut (richertBase X)) ≤
      Real.log (X:ℝ) * (4*(X:ℝ)^(1-4/27 : ℝ)) := by
  let Z := lowerCut (richertBase X)
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ : 2 ≤ Z := hB.trans (by
    simpa only [Z,lowerCut,pow_one] using
      Nat.pow_le_pow_right (by omega : 0<richertBase X) (by decide : 1≤16))
  have hPower : (X:ℝ)^(4/27 : ℝ) ≤ (Z:ℝ) := calc
    _ = ((X:ℝ)^(1/108 : ℝ)) ^ (16:ℕ) := by
      rw [← Real.rpow_mul_natCast hx.le]
      norm_num
    _ ≤ _ := by
      unfold Z lowerCut richertBase
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hDen : (X:ℝ)^(4/27 : ℝ)/2 ≤ (Z-1:ℕ) := calc
    _ ≤ (Z:ℝ)/2 := div_le_div_of_nonneg_right hPower (by norm_num)
    _ ≤ _ := by
      have hZCast : (2:ℝ) ≤ Z := by exact_mod_cast hZ
      rw [Nat.cast_sub (by omega : 1≤Z),Nat.cast_one]
      linarith only [hZCast]
  unfold highSquareDebit
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg X)
  apply (large_square_tail_card_le (by decide : 0<(1:ℕ)) (by omega : 0<Z-1)).trans
  calc
    _ ≤ (2*(X:ℝ))/((X:ℝ)^(4/27:ℝ)/2) :=
      div_le_div₀ (by positivity) (by
        have hX₁ : (1:ℝ)≤X := by exact_mod_cast hX
        push_cast
        linarith only [hX₁]) (by positivity) hDen
    _ = _ := by
      rw [Real.rpow_sub hx,Real.rpow_one]
      ring

private theorem eventually_richert_scales (K : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      let B := richertBase X
      let y := lowCut X K
      8 ≤ y ∧ y ≤ X ∧ B^36 ≤ X ∧ 2 ≤ B := by
  filter_upwards [eventually_richert_radii K,eventually_ge_atTop (1:ℕ)] with X hRad hX B y
  obtain ⟨hB,hy,hyB,_,hShort,hLevel⟩ := hRad
  have hBZ : B ≤ lowerCut B := by
    simpa only [lowerCut,pow_one] using Nat.pow_le_pow_right (by omega : 0<B) (by decide : 1≤16)
  have hyX := hyB.le.trans (hBZ.trans (hShort.trans (Nat.div_le_self X 6)))
  have hLow : lowerLevel B ≤ ⌊(X:ℝ)^(9/20:ℝ)⌋₊ :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<210*y^(8*(K+2)))).trans hLevel
  have hD : ⌊(X:ℝ)^(9/20:ℝ)⌋₊ ≤ X := by
    have hx : (1:ℝ)≤X := by exact_mod_cast hX
    have hPow := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (9/20:ℝ)≤1)
    rw [Real.rpow_one] at hPow
    exact Nat.floor_le_of_le hPow
  exact ⟨hy,hyX,(by
    exact (Nat.pow_le_pow_right (by omega : 0<B) (by decide : 36≤48)).trans (hLow.trans hD)),hB⟩

/-- Positive main term in the original six-root normalization.
The coefficient is independent of K and only the explicit κ² varies. -/
theorem eventually_richert_main_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      c * lowExponent K^2 * (X:ℝ) * density (rightRoots n) (lowCut X K) *
        Real.log (X:ℝ) ≤ richertMain X n K := by
  obtain ⟨cB,hcB,hBand⟩ := eventually_richert_band_density
  obtain ⟨cW,hcW,hWheel⟩ := Chen39CofactorDensityScale.wheel_primeProduct_lower
  refine ⟨cB*cW/11520,by positivity,?_⟩
  intro K
  filter_upwards [eventually_richert_scales K,hBand K,eventually_ge_atTop (480:ℕ)]
    with X hScales hBand hX n
  let y := lowCut X K
  let κ := lowExponent K
  let V := density (rightRoots n) y
  let V₀ := Chen39CofactorRoughSupply.unitProduct n y
  let H := Chen39CofactorP4Supply.rowLength X
  let L := Real.log (X:ℝ)
  let Vh := bandDensity y (lowerCut (richertBase X))
  obtain ⟨hy,_,_,_⟩ := hScales
  have hκ : 0<κ := lowExponent_pos K
  have hX₀ : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hH : (X:ℝ)/11520≤H := by
    unfold H Chen39CofactorP4Supply.rowLength
    linarith only [Chen39CofactorPrimeSieve.cofactor_window_length (X:=X) (by omega)]
  have hH₀ : 0≤H := (by positivity : 0≤(X:ℝ)/11520).trans hH
  have hV₀ : 0≤V₀ := Chen39CofactorRoughSupply.unitProduct_nonneg n y
  have hV : 0≤V := (Chen39CofactorCommonDensity.commonDensity_bounds n y).1
  have hVH : cB*κ≤Vh := hBand
  have hLogY := Real.log_le_log (Real.rpow_pos_of_pos hX₀ κ)
    (Nat.lt_floor_add_one ((X:ℝ)^κ)).le
  rw [Real.log_rpow hX₀] at hLogY
  change κ*L≤Real.log ((y:ℝ)+1) at hLogY
  have hProd : V*(cW*κ*L)≤V₀ := by
    have hW := hWheel y (by omega)
    have hC : cW*κ*L≤cW*Chen39CofactorDensityScale.scaleLog y := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hcW.le
      unfold Chen39CofactorDensityScale.scaleLog
      linarith only [hLogY]
    rw [show V₀=V*primeProduct (y.primesLE \ (7:ℕ).primesLE) from
      Chen39CofactorRoughSupply.unitProduct_eq n y]
    exact mul_le_mul_of_nonneg_left (hC.trans hW) hV
  change (cB*cW/11520)*κ^2*(X:ℝ)*V*L ≤ H*V₀*Vh
  calc
    _ = (((X:ℝ)/11520)*(V*(cW*κ*L)))*(cB*κ) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hH hProd (by unfold L; positivity) hH₀)
      hVH (by positivity) (mul_nonneg hH₀ hV₀)

set_option maxHeartbeats 3000000 in
/-- Rank is chosen before X. For every large enough fixed rank, the
full measured small-gap allowance, all six BV remainders, and the
square tail fit any specified positive fraction of the same main term. -/
theorem eventually_richert_debits {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      let y := lowCut X K
      let B := richertBase X
      let D := ⌊(X:ℝ)^(9/20:ℝ)⌋₊
      Chen39CofactorP4Supply.rowLength X * Chen39CofactorRoughSupply.unitProduct n y * rankGap K +
        (8+2*(blockCount y:ℝ))*Chen39CofactorP4Supply.totalError X (B^36) D +
        highSquareDebit X (lowerCut B) ≤ δ*richertMain X n K := by
  obtain ⟨cB,hcB,hBand⟩ := eventually_richert_band_density
  obtain ⟨cM,hcM,hMain⟩ := eventually_richert_main_lower
  obtain ⟨cV,hcV,hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  obtain ⟨C,hC,hBV⟩ := eventually_weighted_class_error 10
  have hRank := eventually_rank_gap_le_lowExponent (show 0<δ*cB/3 by positivity)
  filter_upwards [hRank] with K hRank
  let κ := lowExponent K
  have hκ : 0<κ := lowExponent_pos K
  let d := cV*cM*κ^2
  have hd : 0<d := by unfold d; positivity
  let ε := δ*d/3
  have hε : 0<ε := by unfold ε; positivity
  have hSq := Chen39FixedCofactorSquarefree.absorb (by norm_num : (0:ℝ)<4/27)
    (by norm_num : (0:ℝ)<4) hε
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_richert_scales K,hBand K,hMain K,hBV,hSq,eventually_ge_atTop (480:ℕ),
    hLog.eventually_ge_atTop 1,hLog.eventually_ge_atTop (16*C/ε)] with
    X hScales hBand hMain hBV hSq hX hLog1 hBig n y B D
  let V := density (rightRoots n) y
  let V₀ := Chen39CofactorRoughSupply.unitProduct n y
  let H := Chen39CofactorP4Supply.rowLength X
  let L := Real.log (X:ℝ)
  let J := Chen39CofactorP4Supply.totalError X (B^36) D
  let M := richertMain X n K
  let Vh := bandDensity y (lowerCut B)
  obtain ⟨hy,hyX,hB36,hB⟩ := hScales
  have hL₁ : 1≤L := hLog1
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hH : (X:ℝ)/11520≤H := by
    unfold H Chen39CofactorP4Supply.rowLength
    linarith only [Chen39CofactorPrimeSieve.cofactor_window_length (X:=X) (by omega)]
  have hH₀ : 0≤H := (by positivity : 0≤(X:ℝ)/11520).trans hH
  have hV₀ : 0≤V₀ := Chen39CofactorRoughSupply.unitProduct_nonneg n y
  have hVH : cB*κ≤Vh := hBand
  have hMass : d*(X:ℝ)/L^5≤M := calc
    _ = cM*κ^2*(X:ℝ)*(cV/L^6)*L := by
      unfold d
      rw [show (6:ℕ)=5+1 by decide,pow_add,pow_one]
      field_simp [hL.ne']
    _ ≤ cM*κ^2*(X:ℝ)*V*L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hDensity X n y (by omega) hyX hL₁) (by positivity)) hL.le
    _ ≤ _ := hMain n
  have hRank' : rankGap K ≤ δ/3*Vh := by
    change Real.exp (lowRankError K) - 1 + lowRankError K*Real.exp (lowRankError K) ≤ _
    exact (hRank.2.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hVH (by positivity))
  have hR : H*V₀*rankGap K≤δ/3*M := by
    exact (mul_le_mul_of_nonneg_left hRank' (mul_nonneg hH₀ hV₀)).trans_eq (by
      change H*V₀*(δ/3*Vh)=δ/3*(H*V₀*Vh)
      ring)
  have hBlocks : (blockCount y:ℝ) ≤ 4*L :=
    Chen39CofactorRoughSupply.blockCount_le (by omega) hyX hL₁
  have hJ : J≤C*(X:ℝ)/L^10 := hBV (B^36) hB36 210 (by decide)
  have hJ₀ : 0≤J := sum_nonneg (fun d _ => mul_nonneg (by positivity) (classError_nonneg ..))
  have hVL : 16*C≤ε*L^4 := by
    have h : 16*C/ε≤L := hBig
    have h' := (div_le_iff₀ hε).mp h
    have hPow : L≤L^4 := by
      conv_lhs => rw [← pow_one L]
      exact pow_le_pow_right₀ hL₁ (by decide)
    exact h'.trans ((mul_le_mul_of_nonneg_right hPow hε.le).trans_eq (mul_comm ..))
  have hBVdebit : (8+2*(blockCount y:ℝ))*J≤ε*(X:ℝ)/L^5 := calc
    _ ≤ (16*L)*(C*(X:ℝ)/L^10) :=
      mul_le_mul (by linarith only [hBlocks,hL₁]) hJ hJ₀ (by positivity)
    _ = (16*C)*((X:ℝ)/L^10)*L := by ring
    _ ≤ (ε*L^4)*((X:ℝ)/L^10)*L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVL (by positivity)) hL.le
    _ = _ := by
      rw [show (10:ℕ)=4+5+1 by decide,pow_add,pow_add,pow_one]
      field_simp [hL.ne']
  have hSquare : highSquareDebit X (lowerCut B)≤ε*(X:ℝ)/L^5 := calc
    _ ≤ L*(4*(X:ℝ)^(1-4/27 : ℝ)) := high_square_debit_le (by omega) hB
    _ ≤ L*(ε*(X:ℝ)/L^6) := mul_le_mul_of_nonneg_left hSq hL.le
    _ = _ := by
      rw [show (6:ℕ)=5+1 by decide,pow_add,pow_one]
      field_simp [hL.ne']
  have hMultiple : ε*(X:ℝ)/L^5≤δ/3*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hMass (show 0≤δ/3 by positivity))
    apply le_of_eq
    unfold ε
    ring
  change H*V₀*rankGap K+(8+2*(blockCount y:ℝ))*J+highSquareDebit X (lowerCut B)≤δ*M
  linarith only [hR,hBVdebit.trans hMultiple,hSquare.trans hMultiple]

/-- Direct relative interface, with the high-square tail still deducted. -/
theorem eventually_richert_absorb_with_square {m : ℝ} (hm : 0 < m) :
    ∀ᶠ K : ℕ in atTop, ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      let y := lowCut X K
      let B := richertBase X
      let D := ⌊(X:ℝ)^(9/20:ℝ)⌋₊
      c*(X:ℝ)*density (rightRoots n) y*Real.log (X:ℝ) ≤
        (m*bandDensity y (lowerCut B)-rankGap K)*
          (Chen39CofactorP4Supply.rowLength X*Chen39CofactorRoughSupply.unitProduct n y)-
          (8+2*(blockCount y:ℝ))*Chen39CofactorP4Supply.totalError X (B^36) D-
          highSquareDebit X (lowerCut B) := by
  obtain ⟨a,ha,hMain⟩ := eventually_richert_main_lower
  filter_upwards [eventually_richert_debits (half_pos hm)] with K hDebit
  let c := (m/2)*a*(lowExponent K)^2
  have hc : 0<c := by unfold c; exact mul_pos (mul_pos (half_pos hm) ha) (sq_pos_of_pos (lowExponent_pos K))
  refine ⟨c,hc,?_⟩
  filter_upwards [hMain K,hDebit] with X hMain hDebit n y B D
  let H₀ := Chen39CofactorP4Supply.rowLength X*Chen39CofactorRoughSupply.unitProduct n y
  let Vh := bandDensity y (lowerCut B)
  let J := (8+2*(blockCount y:ℝ))*Chen39CofactorP4Supply.totalError X (B^36) D
  let S := highSquareDebit X (lowerCut B)
  let M := richertMain X n K
  have hCosts : H₀*rankGap K+J+S ≤ m/2*M := hDebit n
  calc
    _ = (m/2)*(a*lowExponent K^2*(X:ℝ)*density (rightRoots n) y*Real.log (X:ℝ)) := by
      unfold c
      ring
    _ ≤ (m/2)*M := mul_le_mul_of_nonneg_left (hMain n) (half_pos hm).le
    _ = m*M-(m/2)*M := by ring
    _ ≤ m*M-(H₀*rankGap K+J+S) := sub_le_sub_left hCosts _
    _ = (m*Vh-rankGap K)*H₀-J-S := by
      change m*(H₀*Vh)-(H₀*rankGap K+J+S)=(m*Vh-rankGap K)*H₀-J-S
      ring

/-- Interface matching the BV absorption hypothesis of the P₃ closure. -/
theorem eventually_richert_absorb {m : ℝ} (hm : 0 < m) :
    ∀ᶠ K : ℕ in atTop, ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      let y := lowCut X K
      let B := richertBase X
      let D := ⌊(X:ℝ)^(9/20:ℝ)⌋₊
      let e := lowRankError K
      c*(X:ℝ)*density (rightRoots n) y*Real.log (X:ℝ) ≤
        (m*bandDensity y (lowerCut B)-(Real.exp e-1+e*Real.exp e))*
          (Chen39CofactorP4Supply.rowLength X*Chen39CofactorRoughSupply.unitProduct n y)-
          (8+2*(blockCount y:ℝ))*Chen39CofactorP4Supply.totalError X (B^36) D := by
  filter_upwards [eventually_richert_absorb_with_square hm] with K hK
  obtain ⟨c,hc,hK⟩ := hK
  refine ⟨c,hc,?_⟩
  filter_upwards [hK] with X hX n y B D e
  exact (hX n).trans (sub_le_self _ (by unfold highSquareDebit; positivity))

/-- Arithmetic handoff from a signed mass calculation with the measured
low-gap and BV terms to a positive mass after the square debit. -/
theorem retained_margin {mass main rate δ rank bv sq : ℝ}
    (hMass : rate*main-rank-bv ≤ mass) (hDebit : rank+bv+sq≤δ*main) :
    (rate-δ)*main ≤ mass-sq := by
  rw [sub_mul]
  linarith only [hMass,hDebit]

#print axioms weighted_high_square_le
#print axioms rankGap_isLittleO
#print axioms eventually_richert_band_density
#print axioms eventually_richert_main_lower
#print axioms high_square_debit_le
#print axioms eventually_richert_debits
#print axioms eventually_richert_absorb_with_square
#print axioms eventually_richert_absorb
#print axioms retained_margin

end
end Chen39CofactorP3Absorption
