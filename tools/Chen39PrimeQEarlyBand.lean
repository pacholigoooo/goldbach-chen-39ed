import Chen39PrimeQForwardP2
import Chen39P2MarkedPrimeLimit
import Chen39RosserFourBound

/-! A paid band of genuine divisors on the original prime-q carrier.
The row conditions and error estimates are those of the already compiled
forward sieve. Only the depth-four part of the marked sum is used.
-/

set_option autoImplicit false

namespace Chen39PrimeQEarlyBand

open Finset Filter GoldbachRoughFifth
open Chen39PrimeQForwardCrop Chen39PrimeQForwardMarked Chen39PrimeQForwardObserved
open Chen39PrimeQForwardSieve Chen39PrimeQReverseNormalize
open Chen39P2MarkerIntegerLevel Chen39P2MarkedPrimeLimit
open Chen39TripleSwitchBV (lowPrimes)
open Chen39ReverseFareyBrun Chen39CofactorP3Mertens
open Chen39CofactorP4Hybrid (bandDensity)
open Chen39P2ForwardObserved (amp_eq)
open Chen39RosserFourBound
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped Classical Topology Interval

noncomputable section

open private Chen39PrimeQForwardObserved.fwd_mark_le_upper
  Chen39PrimeQForwardObserved.fwd_prime_weight_nonnegative from Chen39PrimeQForwardObserved

def earlyPrimes (X : ℕ) : Finset ℕ := markedBand X (91/1000) (133/1000)

def excisedPrimes (X : ℕ) : Finset ℕ := markedBand X (91/1000) (921/10000)

def hasMark (R : Finset ℕ) (q : ℕ) : Prop := ∃ r ∈ R, r∣q+6

theorem early_subset_marks {X : ℕ} (hX : 1 ≤ (X:ℝ)) :
    earlyPrimes X ⊆ lowPrimes (markCut X) (markUpper X) := by
  intro r hr
  obtain ⟨hP,hL,hU⟩ := mem_markedBand.mp hr
  have hY := Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (133/1000:ℝ)≤1/3)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.ceil_le.mpr hL,Nat.lt_ceil.mpr (hU.trans_le hY)⟩,hP⟩

theorem excised_subset_early {X : ℕ} (hX : 1 ≤ (X:ℝ)) :
    excisedPrimes X ⊆ earlyPrimes X := by
  intro r hr
  obtain ⟨hP,hL,hU⟩ := mem_markedBand.mp hr
  exact mem_markedBand.mpr ⟨hP,hL,hU.trans_le
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (921/10000:ℝ)≤133/1000))⟩

private theorem early_depth_four {X r : ℕ} (hX : 1 < (X:ℝ)) (hr : r∈earlyPrimes X) :
    markDepth X r=4 := by
  have hCoord := (marked_log_coordinate_mem hX hr).2
  unfold markDepth
  apply min_eq_left
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<91/1000)).mpr
  linarith only [hCoord]

theorem eventually_excised_density :
    ∀ᶠ X : ℕ in atTop, (∑ r ∈ excisedPrimes X, progressionDensity r) ≤ 1/80 := by
  have hPNT := eventually_weighted_marked_reciprocal_le
    (a:=91/1000) (b:=921/10000) (ε:=1/10000) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) continuousOn_const (fun _ _ => by norm_num)
  filter_upwards [hPNT] with X hPNT
  have hI : (∫ h in (91/1000:ℝ)..921/10000, 1/h) =
      Real.log ((921/10000)/(91/1000)) :=
    integral_one_div_of_pos (by norm_num : (0:ℝ)<91/1000) (by norm_num)
  rw [hI] at hPNT
  have hLog := Real.log_le_sub_one_of_pos (show 0<(921/10000:ℝ)/(91/1000) by norm_num)
  calc
    _ = ∑ r ∈ excisedPrimes X, (1:ℝ)/((r:ℝ)-1) :=
      sum_congr rfl (fun _ hr => progressionDensity_prime (mem_markedBand.mp hr).1)
    _ ≤ _ := hPNT.trans (by linarith only [hLog])

theorem window_mass_upper {X : ℕ} (hX : 240000≤X) :
    windowMass X ≤ (10001/10000:ℝ)*(((X:ℝ)/24)/(1050:ℕ).totient) := by
  have h₁ : 40*(((7*(5*X)/40:ℕ):ℝ)) ≤ 7*(5*(X:ℝ)) := by
    exact_mod_cast (show 40*(7*(5*X)/40) ≤ 7*(5*X) by omega)
  have h₂ : 5*(X:ℝ) ≤ 6*(((5*X)/6:ℕ):ℝ)+6 := by
    exact_mod_cast (show 5*X ≤ 6*((5*X)/6)+6 by omega)
  have h₃ : (240000:ℝ)≤X := by exact_mod_cast hX
  unfold windowMass
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [h₁,h₂,h₃]) (Nat.cast_nonneg _)

private theorem band_error_nonneg (w z D : ℕ) (U : Finset ℕ) (a : ℕ→ℝ) (M : ℝ) :
    0 ≤ bandError w z D U a M := by
  unfold bandError
  exact sum_nonneg (fun _ _ => abs_nonneg _)

private theorem log_weight_union_le {F R : Finset ℕ} (hF : ∀ q ∈ F, q.Prime) :
    (∑ q ∈ F with hasMark R q, Real.log q) ≤
      ∑ r ∈ R, ∑ q ∈ F with r∣q+6, Real.log q := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro q hq
  have hLog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (hF q hq).one_lt.le)
  have hn (r : ℕ) : 0 ≤ if r∣q+6 then Real.log (q:ℝ) else 0 := by
    split_ifs <;> first | exact hLog | norm_num
  by_cases hb : hasMark R q
  · obtain ⟨r,hr,hd⟩ := hb
    rw [ite_eq_left (show hasMark R q from ⟨r,hr,hd⟩)]
    simpa only [ite_eq_left hd] using (single_le_sum (fun s _ => hn s) hr :
      (if r∣q+6 then Real.log (q:ℝ) else 0) ≤ ∑ s ∈ R, if s∣q+6 then Real.log q else 0)
  · rw [ite_eq_right hb]
    exact sum_nonneg (fun r _ => hn r)

set_option maxHeartbeats 2800000 in
/-- The actual full log fee of any chosen early labels is paid by one marked
row budget. The right-hand side allows a fixed arbitrary accuracy ε. -/
theorem eventually_early_mark_log_fee (K : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (n : ℕ) (F R : Finset ℕ),
      F ⊆ primeSet K X n → R ⊆ earlyPrimes X →
      (∑ r ∈ R,progressionDensity r) ≤ 1/80 →
      (∑ q ∈ F with hasMark R q, Real.log q) ≤
        (72/10000:ℝ)*Real.exp Real.eulerMascheroniConstant*mainUnit K X n+
          ε*(X:ℝ)/Real.log X^5 := by
  let G := Real.exp Real.eulerMascheroniConstant
  let δ := G/1000
  have hG : 0<G := Real.exp_pos _
  have hδ : 0<δ := by positivity
  obtain ⟨D₀,hSift⟩ := shifted_upper_by_depth hδ
  obtain ⟨C,hC,hBV⟩ := actual_marked_row_budget K 7
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_marked_level_ge D₀,hBV,shared_cut_eventually K,
    hLg.eventually_ge_atTop (max 1 (C/ε)),eventually_ge_atTop (240000:ℕ)] with
    X hD hBV hw hLg hX n F R hF hR hSum
  let w := sharedCut K X
  let Z := markCut X
  let Y := markUpper X
  let M := fwdModel X n K w
  let V := bandDensity w Z
  let W := fwdWeight n K w
  let L := Real.log (X:ℝ)
  let err (r : ℕ) :=
    bandError w Z (markLevel X r) ((forwardRow X n).filter (fun q => r∣q+6)) W
      (M*progressionDensity r)
  have hW : 2≤w := by omega
  have hX' : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hL₁ : 1≤L := (le_max_left ..).trans hLg
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hM : 0≤M := fwd_model_nonnegative (by omega) hW
  have hV : 0≤V := (bandDensity_pos w Z).le
  have hSub : R ⊆ lowPrimes Z Y := hR.trans (early_subset_marks hX'.le)
  have hPrime (q : ℕ) (hq : q∈F) : q.Prime := (true_shape (hF hq)).1
  have hFwdCap : suzukiContinuousUpperFactor 4 + δ ≤ (2877/5000:ℝ)*G := by
    have hh := source_upper_at_four
    rw [amp_eq] at hh
    dsimp only [δ,G] at *
    linarith only [hh]
  have hEach (r : ℕ) (hr : r∈R) :
      (∑ q ∈ F with r∣q+6, Real.log q) ≤
        M*progressionDensity r*((2877/5000:ℝ)*G*V) + err r := by
    obtain ⟨hBand,hP⟩ := mem_filter.mp (hSub hr)
    obtain ⟨hLo,hHi⟩ := mem_Ico.mp hBand
    have hf := early_depth_four hX' (hR hr)
    obtain ⟨hs₀,hs₁,hrLev,hrRoot,_⟩ := marked_integer_level X r (by omega) hLo hHi
    have hrD : 0≤progressionDensity r := by
      rw [progressionDensity_prime hP]
      exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hP.one_lt.le))
    have hPart :
        (∑ q ∈ F with r∣q+6, Real.log q) ≤
          ∑ q ∈ (forwardSifted X n w Z).filter (fun q => r∣q+6), bvPrimeWeight q := by
      calc
        _ = ∑ q ∈ F with r∣q+6, bvPrimeWeight q := by
          apply sum_congr rfl
          intro q hq
          rw [bvPrimeWeight,ite_eq_left (hPrime q (mem_filter.mp hq).1)]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun q hq => mem_filter.mpr
            ⟨(mem_filter.mp (hF (mem_filter.mp hq).1)).1,(mem_filter.mp hq).2⟩)
          (fun q _ _ => nonnegative_prime_weight q)
    have hRosser := hSift (markLevel X r) (hD r hLo hHi) (markDepth X r)
      hs₀ hs₁ w Z (markCut_ge_two (by omega)) hrLev hrRoot.symm
      ((forwardRow X n).filter (fun q => r∣q+6)) W (M*progressionDensity r)
      (Chen39PrimeQForwardObserved.fwd_prime_weight_nonnegative hW) (mul_nonneg hM hrD)
    calc
      _ ≤ _ := (hPart.trans (Chen39PrimeQForwardObserved.fwd_mark_le_upper (K:=K) hW)).trans hRosser
      _ ≤ _ := by
        rw [hf]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFwdCap hV)
          (mul_nonneg hM hrD)) le_rfl
  have hE : (∑ r ∈ R,err r) ≤ ε*(X:ℝ)/L^5 := by
    have hS : (∑ r ∈ R,err r) ≤ markedRowError X n K w Z Y (markLevel X) := by
      exact sum_le_sum_of_subset_of_nonneg hSub (fun r _ _ => band_error_nonneg ..)
    have hCL : C≤ ε*L^2 := by
      have h := (div_le_iff₀ hε).mp ((le_max_right (1:ℝ) (C/ε)).trans hLg)
      change C ≤ L*ε at h
      exact h.trans (by
        have hLpow : L≤L^2 := by nlinarith only [hL₁, mul_nonneg hL.le (sub_nonneg.mpr hL₁)]
        exact (mul_le_mul_of_nonneg_right hLpow hε.le).trans_eq (mul_comm _ _))
    calc
      _ ≤ C*(X:ℝ)/L^7 := hS.trans (hBV n)
      _ ≤ (ε*L^2)*(X:ℝ)/L^7 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (Nat.cast_nonneg X)) (by positivity)
      _ = _ := by field_simp [hL.ne']
  have hB : 0≤forwardFareyModel n K w := common_farey_model_nonneg n K w hW
  have hUpper : M*V ≤ (10001/10000:ℝ)*mainUnit K X n := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (window_mass_upper hX) hB) hV
    simpa only [M,V,Z,w,fwdModel,mainUnit,markCut,mul_assoc] using hm
  have hM0 : 0 ≤ mainUnit K X n := by
    change 0≤(((X:ℝ)/24)/(1050:ℕ).totient)*forwardFareyModel n K w*V
    exact mul_nonneg (mul_nonneg (by positivity) hB) hV
  calc
    _ ≤ ∑ r ∈ R, ∑ q ∈ F with r∣q+6, Real.log q := log_weight_union_le hPrime
    _ ≤ ∑ r ∈ R, (M*progressionDensity r*((2877/5000:ℝ)*G*V)+err r) := sum_le_sum hEach
    _ = ((2877/5000:ℝ)*G*(M*V))*(∑ r ∈ R,progressionDensity r)+∑ r ∈ R,err r := by
      rw [sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ ((2877/5000:ℝ)*G*((10001/10000:ℝ)*mainUnit K X n))*(1/80) + ε*(X:ℝ)/L^5 := by
      refine add_le_add ?_ hE
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hUpper (by positivity)
      · exact hSum
      · exact sum_nonneg (fun r hr => by
          have hP := (mem_markedBand.mp (hR hr)).1
          rw [progressionDensity_prime hP]
          exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hP.one_lt.le)))
      · exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) hM0)
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      calc
        _ = (((2877/5000:ℝ)*(10001/10000)*(1/80))*G)*mainUnit K X n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hG.le) hM0

end

end Chen39PrimeQEarlyBand

#print axioms Chen39PrimeQEarlyBand.eventually_excised_density
#print axioms Chen39PrimeQEarlyBand.eventually_early_mark_log_fee

