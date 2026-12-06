import Chen39PrimeQReverseRows

/-! The unconditional reverse error on translated prime rows. -/

namespace Chen39PrimeQReverseBudget

open Finset Filter OAI.LargePrimeGaps
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV Chen39TripleBVApplication Chen39TripleBVAssembly
open Chen39TripleBVCompression
open Chen39TripleBVSecondMoment Chen39TripleBVStockChange
open Chen39TripleBVHighBudget Chen39TripleBVLowBudget
open Chen39PrimeQReverseRows
open scoped Classical Topology
noncomputable section

private theorem weighted_cauchy {ι : Type*} (H : Finset ι) (r E : ι → ℝ)
    (hE : ∀ h ∈ H, 0 ≤ E h) :
    (∑ h ∈ H, r h * E h) ≤ Real.sqrt (∑ h ∈ H, E h) *
      Real.sqrt (∑ h ∈ H, (r h)^2 * E h) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt H (fun h => Real.sqrt (E h))
    (fun h => r h * Real.sqrt (E h))
  have h₁ : (∑ h ∈ H, Real.sqrt (E h)^2) = ∑ h ∈ H, E h :=
    sum_congr rfl (fun h hh => Real.sq_sqrt (hE h hh))
  have h₂ : (∑ h ∈ H, (r h * Real.sqrt (E h))^2) = ∑ h ∈ H, (r h)^2 * E h := by
    apply sum_congr rfl
    intro h hh
    rw [mul_pow, Real.sq_sqrt (hE h hh)]
  have h₃ : (∑ h ∈ H, Real.sqrt (E h) * (r h * Real.sqrt (E h))) = ∑ h ∈ H, r h * E h := by
    apply sum_congr rfl
    intro h hh
    calc
      _ = r h * Real.sqrt (E h)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hE h hh)]
  rw [h₁,h₂,h₃] at h
  exact h

private theorem clipped_error {P X Z Y n b w : ℕ} {root : ℕ → ℕ} (hX : 480 ≤ X)
    (hb : b < 1050) (hbUnit : b.Coprime 1050)
    (Rows : Finset SieveRow) (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hMod : ∀ q ∈ Rows.image rowModulus, 0 < q ∧ q ≤ X)
    (hroot : ∀ R ∈ Rows, ∀ p ∈ R.2, root p < p ∧ root p ≠ 0)
    (coef : SieveRow → ℝ) (hCoef : ∀ R ∈ Rows, |coef R| ≤ 1)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hFirst : (∑ q ∈ Rows.image rowModulus, conductorEnvelope P X Z Y q) ≤
      C₁*(X:ℝ)/Real.log X^(39:ℝ))
    (hSecond : (∑ q ∈ Rows.image rowModulus,
      ((5:ℝ)^smallFactorCount w q)^2 * (2*(X:ℝ)/(q.totient:ℝ))) ≤
        C₂*(X:ℝ)*Real.log X^(25:ℝ)) :
    |∑ R ∈ Rows, coef R * ∑ a ∈ classes n b root R, switchError X Z Y (rowModulus R) a| ≤
      Real.sqrt (C₁*C₂) * (X:ℝ) / Real.log X^(7:ℝ) := by
  let H := Rows.image rowModulus
  let cap (q : ℕ) := 2*(X:ℝ)/(q.totient:ℝ)
  let E (q : ℕ) := min (conductorEnvelope P X Z Y q) (cap q)
  have hE (q : ℕ) : 0 ≤ E q :=
    le_min (conductorEnvelope_nonneg P X Z Y q) (by dsimp [cap]; positivity)
  have hErr : ∀ q ∈ H, ∀ a < q, a.Coprime q → |switchError X Z Y q a| ≤ E q := by
    intro q hq a _ ha
    exact le_min (conductorEnvelope_bounds_class hX (hMod q hq).1 ha)
      (abs_switchError_le_two_div_totient hX Z Y (hMod q hq).1 (hMod q hq).2)
  have hS₁ : (∑ q ∈ H, E q) ≤ C₁*(X:ℝ)/Real.log X^(39:ℝ) :=
    (sum_le_sum fun q _ => min_le_left (conductorEnvelope P X Z Y q) (cap q)).trans hFirst
  have hS₂ : (∑ q ∈ H, ((5:ℝ)^smallFactorCount w q)^2*E q) ≤
      C₂*(X:ℝ)*Real.log X^(25:ℝ) :=
    (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
      (min_le_right (conductorEnvelope P X Z Y q) _) (by positivity)).trans hSecond
  let L := Real.log (X:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  refine (abs_weighted_classes_le (n:=n) hb hbUnit Rows hRows hroot coef hCoef
    (switchError X Z Y) E (fun q _ => hE q) hErr).trans ?_
  refine (weighted_cauchy H (fun q => (5:ℝ)^smallFactorCount w q) E
    (fun q _ => hE q)).trans ?_
  calc
    _ ≤ Real.sqrt (C₁*(X:ℝ)/L^(39:ℝ))*Real.sqrt (C₂*(X:ℝ)*L^(25:ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hS₁) (Real.sqrt_le_sqrt hS₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity)]
      have hPow : L^(39:ℝ) = (L^(7:ℝ))^2 * L^(25:ℝ) := by
        rw [show (39:ℝ) = 7*2+25 by norm_num, Real.rpow_add hL,
          show (7:ℝ)*2 = 7*((2:ℕ):ℝ) by norm_num, Real.rpow_mul_natCast hL.le]
      rw [hPow, show C₁*(X:ℝ)/((L^(7:ℝ))^2*L^(25:ℝ))*(C₂*(X:ℝ)*L^(25:ℝ))
        = C₁*C₂*((X:ℝ)/L^(7:ℝ))^2 by
          field_simp [(Real.rpow_pos_of_pos hL (7:ℝ)).ne',
            (Real.rpow_pos_of_pos hL (25:ℝ)).ne']]
      rw [Real.sqrt_mul (mul_nonneg hC₁ hC₂), Real.sqrt_sq (by positivity), ← mul_div_assoc]

/-- Full-centered signed remainder on the literal switched stock.
There is no restriction on how the target, reduced wheel class, high roots,
or allowed signed rows move with X. The lowest factor threshold may be
any Z at least a fixed positive power of X. -/
theorem actual_remainder_small (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊;
      ∀ Z n b w D₁ D₂ : ℕ, (X:ℝ)^a ≤ Z → b < 1050 → b.Coprime 1050 → w < Y →
        (D₁:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) → (D₂:ℝ) ≤ (X:ℝ)^(249/500:ℝ) →
        ∀ (root : ℕ → ℕ) (Rows : Finset SieveRow),
        (∀ R ∈ Rows, rowSupported w R) →
        (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
        (∀ R ∈ Rows, ∀ p ∈ R.2, p < Y ∧ root p < p ∧ root p ≠ 0) →
        ∀ coef : SieveRow → ℝ, (∀ R ∈ Rows, |coef R| ≤ 1) →
        |∑ R ∈ Rows, coef R * remFull X Z Y n b root R| ≤
          ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  obtain ⟨Cₕ,hCₕ,hHigh⟩ := high_stock_budget_eventually 39 (by norm_num)
  obtain ⟨Cₗ,hCₗ,hLow⟩ := low_window_bv_eventually 39 45 2 (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Cₘ,hCₘ,hMoment⟩ := actual_secondMoment_eventually
  let C := Real.sqrt ((Cₕ+Cₗ/2)*(2*Cₘ))
  have hCenter := signed_full_center_change_small a (ε/2) ha (half_pos hε)
  have hCut := high_cutoff_eventually (η := 1/4) (by norm_num) (by norm_num)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hYgrow := (tendsto_rpow_atTop (show 0 < (1/3:ℝ) by norm_num)).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  filter_upwards [hHigh,hLow,hMoment,hCenter,hCut,hYgrow.eventually_ge_atTop (8:ℝ),
    hLog.eventually_ge_atTop (C/(ε/2)),eventually_ge_atTop (480:ℕ)]
    with X hHX hLX hMX hCX hCutX hYgrowX hLogX hX
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  dsimp only
  intro Z n b w D₁ D₂ hZ hb hbUnit hw hD₁ hD₂ root Rows hRows hSize hR coef hCoef
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hYX : Y ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (1/3:ℝ)≤1 by norm_num))
  have hY₇ : 7 < Y := by
    have h : (8:ℝ) ≤ Y := hYgrowX.trans (Nat.le_ceil _)
    have hh : 8 ≤ Y := by exact_mod_cast h
    omega
  obtain ⟨P,Q,hP,hQX,hQ,hH⟩ := hHX
  let mods := Rows.image rowModulus
  have hRange : mods ⊆ Icc 1 Q :=
    actual_moduli_in_range Rows hRows hSize hD₁ hD₂ hQ (by omega)
  have hMod : ∀ q ∈ mods, 0 < q ∧ q ≤ X := fun q hq =>
    ⟨(mem_Icc.mp (hRange hq)).1, (mem_Icc.mp (hRange hq)).2.trans hQX⟩
  have hHC := high_primes_coprime_actual_moduli (X:=X) Rows hRows
    (fun R hRow p hp => (hR R hRow p hp).1) hw hY₇
  obtain ⟨_,hLU,hUX⟩ := switch_endpoints hX
  rw [show (39:ℝ)+6=45 by norm_num] at hP
  have hL := hLX P Z Y (lowerShift X) (upperShift X) Q hP hCutX hLU hUX hQX mods hRange hHC
  have hH' (u : ℕ) (hu : u ∈ ({lowerShift X,upperShift X}:Finset ℕ)) :
      (∑ q ∈ Icc 1 Q, Chen39TripleBVPrimitive.highStockAbs P u
        (pairedStock Z Y X * highPrimeStock Y X) q / (q.totient:ℝ)) ≤
          Cₕ*(X:ℝ)/Real.log X^(39:ℝ) := by
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hH Z Y _ hCutX (hLU.trans hUX)
    · exact hH Z Y _ hCutX hUX
  have hFirst : (∑ q ∈ mods, conductorEnvelope P X Z Y q) ≤
      (Cₕ+Cₗ/2)*(X:ℝ)/Real.log X^(39:ℝ) := by
    exact (conductorEnvelope_sum_le mods hRange hH' hL).trans_eq (by ring)
  have hM := hMX w Rows hRows (fun R hRow p hp => by
    rcases mem_union.mp hp with hp|hp
    · exact (((hRows R hRow).1 p hp).2.2.trans hw.le).trans hYX
    · exact ((hR R hRow p hp).1.le).trans hYX)
  have hSecond : (∑ q ∈ mods, ((5:ℝ)^smallFactorCount w q)^2 *
      (2*(X:ℝ)/(q.totient:ℝ))) ≤ (2*Cₘ)*(X:ℝ)*Real.log X^(25:ℝ) := by
    calc
      _ = 2*(X:ℝ)*actualSecondMoment Rows w := by
        unfold actualSecondMoment
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        rw [pow_two, ← mul_pow, show (5:ℝ)*5=25 by norm_num]
        ring
      _ ≤ 2*(X:ℝ)*(Cₘ*Real.log X^(25:ℝ)) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by ring
  have hBase := clipped_error (n:=n) hX hb hbUnit Rows hRows hMod
    (fun R hr p hp => (hR R hr p hp).2) coef hCoef
    (by positivity : 0≤Cₕ+Cₗ/2) (by positivity : 0≤2*Cₘ) hFirst hSecond
  have hCorr := hCX Z Y n w hZ Rows hRows
    (fun R hR => (hMod _ (mem_image_of_mem rowModulus hR)).2) hHC coef hCoef
  let L := Real.log (X:ℝ)
  have hLpos : 0 < L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  change C/(ε/2) ≤ L at hLogX
  have hConst : C ≤ (ε/2)*L := by
    simpa only [mul_comm] using (div_le_iff₀ (half_pos hε)).mp hLogX
  have hAbsorb : C*(X:ℝ)/L^(7:ℝ) ≤ (ε/2)*(X:ℝ)/L^(6:ℝ) := by
    rw [show (7:ℝ)=6+1 by norm_num,Real.rpow_add hLpos,Real.rpow_one,← div_div]
    apply (div_le_iff₀ hLpos).mpr
    calc
      _ ≤ (ε/2*L)*(X:ℝ)/L^(6:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hConst (by positivity))
          (Real.rpow_nonneg hLpos.le (6:ℝ))
      _ = _ := by ring
  have hSum : (∑ R ∈ Rows, coef R * remFull X Z Y n b root R) =
      (∑ R ∈ Rows, coef R * ∑ x ∈ classes n b root R, switchError X Z Y (rowModulus R) x) -
      (∑ R ∈ Rows, coef R * centerCorrection X Z Y n R) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro R hRow
    rw [remFull_eq (hRows R hRow) hb (fun p hp => (hR R hRow p hp).2.1),mul_sub]
  rw [hSum]
  refine (abs_sub_le _ 0 _).trans ?_
  simpa only [sub_zero,zero_sub,abs_neg] using
    ((add_le_add (hBase.trans hAbsorb) hCorr).trans_eq (by ring))

#print axioms actual_remainder_small

end
end Chen39PrimeQReverseBudget
