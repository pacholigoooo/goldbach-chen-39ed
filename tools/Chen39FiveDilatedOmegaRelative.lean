import Chen39FiveDilatedOmega
import Chen39FiveDilatedFinal
import Chen39FiveDilatedDensity

/-! Squarefree and factor-count restrictions at the common seven-root density. -/
namespace Chen39FiveDilatedOmegaRelative

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedMasks Chen39FiveDilatedScale
open Chen39FiveDilatedSquareTails (sevenProduct failure_card_le)
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedMoment (roots)
open Chen39FiveDilatedDensity Chen39FiveDilatedOmega
open Chen39FiveNormalized (restored)
open QuantRowsToJoint39Auxiliary (maskExponent savingExponent)
open QuantRowsToJoint39Omega (logFactorCap)
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenSquareSample.ChenMinor.tendsto_triple_nat from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 1500000 in
private theorem normalized_square_loss {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ S w : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → w ≤ 3*long N →
      let Y := powerFloor (3*N) γ
      (((witnesses N S Y).filter (fun v => ¬ Squarefree (sevenProduct S v))).card : ℝ) ≤
        a*(N : ℝ)*density (roots S) w := by
  let η := min γ 1/2
  let C := 70+392/η
  have hη : 0 < η := half_pos (lt_min hγ zero_lt_one)
  have hηγ : η ≤ γ/2 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hη₁ : η ≤ 1 := (half_le_self (lt_min hγ zero_lt_one).le).trans (min_le_right ..)
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨A,hA,hD⟩ := eventually_density_log_seven
  have hBinf := ChenSquareSample.ChenMinor.tendsto_triple_nat.comp long_tendsto
  have hNinf : Tendsto (fun N : ℕ => 4*N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with N hN
    omega
  have hR := ((tendsto_rpow_atTop hη).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hNinf)).eventually_ge_atTop 65
  have hLog := hBinf.eventually (ChenPrescribedProgressions.log_power_le 7 hη (show 0 < a*A/(18*C) by positivity))
  filter_upwards [hR,hLog,long_tendsto.eventually hD,eventually_ge_atTop (100 : ℕ)] with N hR hLog hD hN
  intro S w hs₁ hs₂ hw Y
  let U := witnesses N S Y
  let B := 3*long N
  let L := Real.log (B : ℝ)
  change L^7 ≤ a*A/(18*C)*(B : ℝ)^η at hLog
  change (65 : ℝ) ≤ ((4*N : ℕ) : ℝ)^η at hR
  have hB : (4*N : ℕ) ≤ B := by dsimp only [B,long]; omega
  have hB' : (B : ℝ) ≤ 18*(N : ℝ) := by exact_mod_cast (show B ≤ 18*N by dsimp only [B,long]; omega)
  have hB₀ : 0 < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B,long]; omega)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp only [B,long]; omega))
  have hCut : powerFloor (4*N) η ≤ Y := by
    unfold Y powerFloor
    apply Nat.floor_mono
    have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
    have hRoot : Real.sqrt ((4*N : ℕ) : ℝ) ≤ ((3*N : ℕ) : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      push_cast
      exact ⟨by positivity,by nlinarith only [mul_nonneg (sub_nonneg.mpr hN') (Nat.cast_nonneg (α := ℝ) N),hN']⟩
    calc
      _ ≤ ((4*N : ℕ) : ℝ)^(γ/2) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hηγ
      _ = (Real.sqrt ((4*N : ℕ) : ℝ))^γ := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _),show (1/2 : ℝ)*γ=γ/2 by ring]
      _ ≤ _ := Real.rpow_le_rpow (Real.sqrt_nonneg _) hRoot hγ.le
  have hPos (v : ℕ) (hv : v ∈ U) : 0 < v ∧ 0 < S-v := by
    obtain ⟨hV,hU,_⟩ := mem_filter.mp hv
    exact ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hV).1,(Nat.zero_le _).trans_lt (mem_Ioc.mp hU).1⟩
  have hForms (i : Fin 7) (v : ℕ) (hv : v ∈ U) :
      0 < Chen39FiveDilatedSquareTails.forms S i v ∧ Chen39FiveDilatedSquareTails.forms S i v ≤ 4*(4*N) ∧
        Clean (powerFloor (4*N) η) (Chen39FiveDilatedSquareTails.forms S i v) := by
    obtain ⟨hV,hU,_,_,hCL,hCR⟩ := mem_filter.mp hv
    obtain ⟨hV₀,hV₁⟩ := mem_Ioc.mp hV
    obtain ⟨hU₀,hU₁⟩ := mem_Ioc.mp hU
    have hBounds : 0 < Chen39FiveDilatedSquareTails.forms S i v ∧
        Chen39FiveDilatedSquareTails.forms S i v ≤ 4*(4*N) := by
      fin_cases i <;> simp [Chen39FiveDilatedSquareTails.forms,restored,rightValue] <;> omega
    refine ⟨hBounds.1,hBounds.2,?_⟩
    intro p hp
    obtain ⟨h₀,h₁,h₂⟩ := clean_mono hCut hCL p hp
    obtain ⟨h₃,h₄,h₅,h₆⟩ := clean_mono hCut hCR p hp
    fin_cases i <;> simpa [Chen39FiveDilatedSquareTails.forms]
  have hTail := failure_card_le (X := 4*N) (by omega : 120 ≤ S) (by omega : S ≤ 4*N) hη hR hPos hForms
  have hLoss : C*(B : ℝ)^(1-η) ≤ a*(N : ℝ)*(A/L^7) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hL 7)).mpr
    calc
      C*(B : ℝ)^(1-η)*L^7 ≤ C*(B : ℝ)^(1-η)*(a*A/(18*C)*(B : ℝ)^η) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = (a*A/18)*((B : ℝ)^(1-η)*(B : ℝ)^η) := by field_simp [hC.ne']
      _ = (a*A/18)*(B : ℝ) := by rw [← Real.rpow_add hB₀,sub_add_cancel,Real.rpow_one]
      _ ≤ (a*A/18)*(18*(N : ℝ)) := mul_le_mul_of_nonneg_left hB' (by positivity)
      _ = _ := by ring
  exact hTail.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hB)
    (sub_nonneg.mpr hη₁)) hC.le).trans (hLoss.trans (mul_le_mul_of_nonneg_left (hD S w hw) (by positivity))))

private theorem rank_alpha_small {Q : ℕ} (hQ : 128 ≤ Q) :
    0 < rankAlpha Q ∧ rankAlpha Q ≤ 1 ∧ 2*rankAlpha Q ≤ 1/131072 := by
  have hx : (128 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hx₀ : 0 < (Q : ℝ) := (by norm_num : (0 : ℝ) < 128).trans_le hx
  have hCube : (128 : ℝ)^3 ≤ (Q : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hα : rankAlpha Q ≤ 1/(128 : ℝ)^3 := by
    unfold rankAlpha
    exact one_div_le_one_div_of_le (by norm_num) hCube
  exact ⟨by unfold rankAlpha; positivity,hα.trans (by norm_num),by linarith only [hα,show (1 : ℝ)/128^3=1/2097152 by norm_num]⟩

set_option maxHeartbeats 2000000 in
theorem physical_rank_counts :
    ∃ (c₀ A : ℝ) (j D K₀ : ℕ), 0 < c₀ ∧ 0 < A ∧
      ∀ᶠ Q : ℕ in atTop,
        let γ := maskExponent (rankAlpha Q) Q j
        let ρ := savingExponent (rankAlpha Q)/4
        let K := logFactorCap K₀ D Q
        let P := (c₀*rankAlpha Q^2)^2
        1 ≤ Q ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
          ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S∉E →
            let Y := powerFloor (3*N) γ
            let B := 3*long N
            let w := smallCut B Q
            let U := (witnesses N S Y).filter (fun v => Squarefree (sevenProduct S v) ∧
              markedFactors (restored v) (rightValue (S-v)) < K)
            (P/53760)*(N : ℝ)*density (roots S) w ≤ (U.card : ℝ) ∧
            (P*A/53760)*(N : ℝ)/Real.log (B : ℝ)^7 ≤ (U.card : ℝ) := by
  obtain ⟨c₀,A₁,j,hc₀,hA₁,hRanks⟩ := Chen39FiveDilatedFinal.double_count_at_ranks
  obtain ⟨C,D,hC,hOmega⟩ := eventual_factor_tail
  obtain ⟨A,hA,hDensity⟩ := eventually_density_log_seven
  obtain ⟨K₀,hCap⟩ := logarithmic_cap_pays hC hc₀ (show (0 : ℝ) < 1/107520 by norm_num) D j
  refine ⟨c₀,A,j,D,K₀,hc₀,hA,?_⟩
  filter_upwards [hRanks,eventually_ge_atTop (128 : ℕ)] with Q hQ hQ₁
  obtain ⟨hQ₂,hγ,hρ,hρ₁,hMain⟩ := hQ
  let γ := maskExponent (rankAlpha Q) Q j
  let ζ := γ/8
  let K := logFactorCap K₀ D Q
  let P := (c₀*rankAlpha Q^2)^2
  have hα := rank_alpha_small hQ₁
  have hP : 0 < P := pow_pos (mul_pos hc₀ (pow_pos hα.1 2)) 2
  have hSquare := normalized_square_loss (by positivity : 0 < P/107520) hγ
  have hMask := simultaneous_masks hα.1 hα.2.1 Q j
  have hSeven := ((tendsto_rpow_atTop hγ).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ChenSquareSample.ChenMinor.tendsto_triple_nat)).eventually_ge_atTop 7
  refine ⟨hQ₂,hγ,hρ,hρ₁,?_⟩
  filter_upwards [hMain,hSquare,hMask,hOmega,hSeven,long_tendsto.eventually hDensity] with N hN hSquare hMask hOmega hSeven hDensity
  obtain ⟨E,hE,hCounts⟩ := hN
  refine ⟨E,hE,?_⟩
  intro S hL hU hS hG Y B w U
  let V := density (roots S) w
  have hw : w ≤ FareyBrun.cut B 131072 := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by dsimp only [B,long]; omega)) hα.2.2
  have hwB : w ≤ B := hw.trans (by
    apply Nat.floor_le_of_le
    change (B : ℝ)^(1/(131072 : ℝ)) ≤ B
    exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by dsimp only [B,long]; omega))
      (by norm_num : (1 : ℝ)/131072 ≤ 1)).trans_eq (Real.rpow_one _))
  have hV := hDensity S w hwB
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ A/Real.log (B : ℝ)^7).trans hV
  let F := (witnesses N S Y).filter (fun v => Squarefree (sevenProduct S v))
  let J := F.filter (fun v => K ≤ markedFactors (restored v) (rightValue (S-v)))
  let I := (witnesses N S Y).filter (fun v => ¬ Squarefree (sevenProduct S v))
  have ha : (P/26880)*(N : ℝ)*V ≤ ((witnesses N S Y).card : ℝ) := (hCounts S hL hU hS hG).1
  have hi : (I.card : ℝ) ≤ (P/107520)*(N : ℝ)*V := hSquare S w hL hU hwB
  obtain ⟨_,hYL,hLR,hζ,hζ₁,hLog,_⟩ := hMask
  have hSeven' : 7 ≤ Y := Nat.le_floor hSeven
  have hj : (J.card : ℝ) ≤ (P/107520)*(N : ℝ)*V := by
    apply (hOmega S Y w K ζ F hS hSeven' (hYL.trans hLR) hw hζ hζ₁ hLog (filter_subset ..)
      (fun v hv => (mem_filter.mp hv).2)).trans
    have hPay : C*(1/ζ)^D ≤ (P/107520)*(2 : ℝ)^K := (hCap Q (by omega)).trans_eq (by dsimp only [K,P]; ring)
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^K)).mpr
    calc
      _ = (C*(1/ζ)^D)*((N : ℝ)*V) := by ring
      _ ≤ ((P/107520)*(2 : ℝ)^K)*((N : ℝ)*V) := mul_le_mul_of_nonneg_right hPay (by positivity)
      _ = _ := by ring
  have hPart₁ : (F.card : ℝ)+(I.card : ℝ)=((witnesses N S Y).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := witnesses N S Y) (fun v => Squarefree (sevenProduct S v))
  have hPart₂ : (U.card : ℝ)+(J.card : ℝ)=(F.card : ℝ) := by
    have hEq : U = F.filter (fun v => markedFactors (restored v) (rightValue (S-v)) < K) := by
      ext v
      constructor
      · intro hv
        obtain ⟨hv,hS,hK⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hS⟩,hK⟩
      · intro hv
        obtain ⟨hv,hK⟩ := mem_filter.mp hv
        obtain ⟨hv,hS⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hv,hS,hK⟩
    rw [hEq]
    have hCards := card_filter_add_card_filter_not (s := F) (fun v => markedFactors (restored v) (rightValue (S-v)) < K)
    rw [← Nat.cast_add]
    exact (congrArg (fun n : ℕ => (n : ℝ)) (by simpa only [J,not_lt] using hCards))
  have hRel : (P/53760)*(N : ℝ)*V ≤ (U.card : ℝ) := by linarith only [ha,hi,hj,hPart₁,hPart₂]
  refine ⟨hRel,?_⟩
  exact (show P*A/53760*(N : ℝ)/Real.log (B : ℝ)^7=(P/53760*(N : ℝ))*(A/Real.log (B : ℝ)^7) by ring).le.trans
    ((mul_le_mul_of_nonneg_left hV (by positivity)).trans hRel)

#print axioms physical_rank_counts

end Chen39FiveDilatedOmegaRelative
