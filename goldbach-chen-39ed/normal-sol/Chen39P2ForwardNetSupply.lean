import Chen39P2SwitchApplication
import Chen39ReverseFareyBrun
import Chen39CofactorDensityScale

/-! The single remaining forward estimate that suffices for the true P₂ fiber. -/

namespace Chen39P2ForwardNetSupply

open Finset Filter Chen39P2SwitchApplication Chen39P2SwitchMass
open Chen39ReverseFareyBrun Chen39ReverseBlockWeights
open Chen39CofactorP4Hybrid Chen39CofactorP3Mertens Chen39CofactorDensityScale
open Chen39CofactorChenCore Chen39CofactorCommonDensity Chen39AffineP2Transfer
open ChenSquareSample.RoughModel
open scoped Classical Topology

open private Chen39CofactorDensityScale.scaleLog Chen39CofactorDensityScale.scaleLog_pos
  from Chen39CofactorDensityScale
open private Chen39CofactorRoughSupply.unitProduct Chen39CofactorRoughSupply.unitProduct_eq
  Chen39CofactorRoughSupply.good_wheel Chen39CofactorRoughSupply.roots from Chen39CofactorRoughSupply
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree

noncomputable def main (K X n : ℕ) : ℝ :=
  let w := sharedCut K X
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  (2 * Real.exp Real.eulerMascheroniConstant) *
    (windowUnit X * forwardFareyModel n K w * bandDensity w Z)

/-- This is the signed estimate on the actual forward carrier. It
contains the true prime and exact roughness filters from the start. -/
def ForwardNetInput (K : ℕ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X,
    let w := sharedCut K X
    let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
    let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
    (21 / 400) * main K X n ≤ forwardNet X n w Z Y

private theorem small_density_eq_unitProduct (n w : ℕ) :
    smallSiftDensity n w = Chen39CofactorRoughSupply.unitProduct n w := by
  unfold smallSiftDensity Chen39CofactorRoughSupply.unitProduct
  rw [Chen39CofactorRoughSupply.good_wheel]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hPrime, h₇, _⟩ := mem_smallPrimes.mp hp
  exact congrArg (1 - ·) (same_local_mass n hPrime h₇)

private theorem window_unit_lower {X : ℕ} (hX : 480 ≤ X) :
    (X : ℝ) / (50400 * Real.log (X : ℝ)) ≤ windowUnit X := by
  let L := Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hXr : (480 : ℝ) ≤ X := by exact_mod_cast hX
  have hA : 6 * ((X / 6 : ℕ) : ℝ) ≤ X := by exact_mod_cast (show 6 * (X / 6) ≤ X by omega)
  have hB : (7 : ℝ) * X ≤ 40 * (((7 * X / 40 : ℕ) : ℝ) + 1) := by
    exact_mod_cast (show 7 * X ≤ 40 * (7 * X / 40 + 1) by omega)
  have hLen : (X : ℝ) / 240 ≤ (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) := by
    linarith only [hXr, hA, hB]
  have hPhi : (0 : ℝ) < (210 : ℕ).totient := by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 210)
  have hPhi' : ((210 : ℕ).totient : ℝ) ≤ 210 := by exact_mod_cast Nat.totient_le 210
  calc
    _ = ((X : ℝ) / 240) / (210 * L) := by dsimp only [L]; ring
    _ ≤ ((X : ℝ) / 240) / ((210 : ℕ).totient * L) := by
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos hPhi hL)
        (mul_le_mul_of_nonneg_right hPhi' hL.le)
    _ ≤ _ := div_le_div_of_nonneg_right hLen (mul_pos hPhi hL).le

theorem main_ge_common_density (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      c * (X : ℝ) * commonDensity n (sharedCut K X) ≤ main K X n := by
  let β := lowExponent K / 5
  let E := 2 * Real.exp Real.eulerMascheroniConstant
  have hβ : 0 < β := div_pos (lowExponent_pos K) (by norm_num)
  obtain ⟨cP, hcP, hP⟩ := wheel_primeProduct_lower
  obtain ⟨cT, hcT, hT⟩ := linearTail_lower
  refine ⟨E * cP * cT * β ^ 2 / 151200, by positivity, ?_⟩
  have hLg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [shared_cut_eventually K, hLg.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (480 : ℕ)] with X hW hLog hX n
  let w := sharedCut K X
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  let L := Real.log (X : ℝ)
  let V := commonDensity n w
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hw : 7 ≤ w := hW.1
  have hwZ : w < Z := hW.2.1.trans_le
    (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)))
  have hZX : Z ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (91 / 1000 : ℝ) ≤ 1 by norm_num))
  have hWlog : β * L ≤ Chen39CofactorDensityScale.scaleLog w := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hXp β) (Nat.lt_floor_add_one ((X : ℝ) ^ β)).le
    rw [Real.log_rpow hXp] at h
    unfold Chen39CofactorDensityScale.scaleLog
    change β * L ≤ 1 + Real.log ((w : ℝ) + 1)
    change β * L ≤ Real.log ((w : ℝ) + 1) at h
    linarith only [h]
  have hZlog : Chen39CofactorDensityScale.scaleLog (Z - 1) ≤ 3 * L := by
    have hN : Z - 1 + 1 ≤ 2 * X := by omega
    have h' : ((Z - 1 : ℕ) : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast hN
    have h := Real.log_le_log (by positivity : 0 < ((Z - 1 : ℕ) : ℝ) + 1) h'
    rw [Real.log_mul (by norm_num) hXp.ne'] at h
    unfold Chen39CofactorDensityScale.scaleLog
    change 1 + Real.log (((Z - 1 : ℕ) : ℝ) + 1) ≤ _
    have hLog' : 1 ≤ L := hLog
    linarith only [h, hLog', Real.log_two_lt_d9]
  have hDensity : (cT * β / 3) ≤ bandDensity w Z := by
    have hRatio : β / 3 ≤ Chen39CofactorDensityScale.scaleLog w /
        Chen39CofactorDensityScale.scaleLog (Z - 1) := by
      apply (le_div_iff₀ (Chen39CofactorDensityScale.scaleLog_pos _)).mpr
      calc
        _ ≤ (β / 3) * (3 * L) := mul_le_mul_of_nonneg_left hZlog (by positivity)
        _ = β * L := by ring
        _ ≤ _ := hWlog
    rw [bandDensity_eq (by omega : 2 ≤ w)]
    calc
      cT * β / 3 = cT * (β / 3) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hRatio hcT.le).trans (hT w (Z - 1) hw (by omega))
  have hModel : V * (cP * (β * L)) ≤ forwardFareyModel n K w := by
    have hPi := (show cP * (β * L) ≤ cP * Chen39CofactorDensityScale.scaleLog w by
      exact mul_le_mul_of_nonneg_left hWlog hcP.le).trans (hP w hw)
    have hNorm := mul_le_mul_of_nonneg_left hPi hV
    change _ ≤ commonDensity n w * _ at hNorm
    rw [commonDensity, ← Chen39CofactorRoughSupply.unitProduct_eq, ← small_density_eq_unitProduct] at hNorm
    exact hNorm.trans (common_farey_model_bounds n K w (by omega)).1
  have hWindow := window_unit_lower hX
  have hMNonneg : 0 ≤ windowUnit X := (by positivity : 0 ≤ (X : ℝ) / (50400 * L)).trans hWindow
  have hModelNonneg : 0 ≤ forwardFareyModel n K w := common_farey_model_nonneg n K w (by omega)
  have hE : 0 ≤ E := by positivity
  calc
    _ = E * (((X : ℝ) / (50400 * L)) * (V * (cP * (β * L))) * (cT * β / 3)) := by
      field_simp [hL.ne']
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hE
      exact mul_le_mul (mul_le_mul hWindow hModel (by positivity) hMNonneg) hDensity
        (by positivity) (mul_nonneg hMNonneg hModelNonneg)

theorem p2_supply_of_forward_net (K : ℕ) (hNet : ForwardNetInput K) :
    RelativeRoughSupply (lowExponent K / 5) hardTargets p2Right := by
  let β := lowExponent K / 5
  have hβ : 0 < β := div_pos (lowExponent_pos K) (by norm_num)
  obtain ⟨c, hc, hMain⟩ := main_ge_common_density K
  obtain ⟨cV, hcV, hV⟩ := commonDensity_inverse_log_lower
  let ε := c * cV / 1000
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hAbs := Chen39FixedCofactorSquarefree.absorb hβ (by norm_num : (0 : ℝ) < 18)
    (show 0 < c * cV / 2000 by positivity)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hWgrow := (tendsto_rpow_atTop hβ).comp hNat
  have hGap := (tendsto_rpow_atTop (show 0 < (158 / 1000 : ℝ) by norm_num)).comp hNat
  refine ⟨c / 1000, by positivity, ?_⟩
  filter_upwards [hNet, hMain, roughFiber_ge_of_forward_net ε hε, shared_cut_eventually K,
    hAbs, hLog.eventually_ge_atTop (1 : ℝ), hWgrow.eventually_ge_atTop (8 : ℝ),
    hGap.eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (480 : ℕ)] with
    X hNetX hMainX hCount hW hAbsX hLogX hWgrowX hGapX hX n hn
  let w := sharedCut K X
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
  let L := Real.log (X : ℝ)
  let V := commonDensity n w
  have hXr : (480 : ℝ) ≤ X := by exact_mod_cast hX
  have hXp : (0 : ℝ) < X := by linarith
  have hX₁ : (1 : ℝ) ≤ X := by linarith
  have hL : 0 < L := zero_lt_one.trans_le (show 1 ≤ L from hLogX)
  have hw : 8 ≤ w := Nat.le_floor (show (8 : ℝ) ≤ (X : ℝ) ^ β from hWgrowX)
  have hwZ : w < Z := hW.2.1.trans_le
    (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num)))
  have hZX : Z ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hX₁ (show (91 / 1000 : ℝ) ≤ 1 by norm_num))
  have hZS : Z ≤ S := by
    apply Nat.le_floor
    have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg hXp.le (91 / 1000 : ℝ))).le
    have hXP : 1 ≤ (X : ℝ) ^ (91 / 1000 : ℝ) := Real.one_le_rpow hX₁ (by norm_num)
    calc
      (Z : ℝ) ≤ (X : ℝ) ^ (91 / 1000 : ℝ) + 1 := hceil
      _ ≤ 2 * (X : ℝ) ^ (91 / 1000 : ℝ) := by linarith
      _ ≤ (X : ℝ) ^ (158 / 1000 : ℝ) * (X : ℝ) ^ (91 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hGapX (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [← Real.rpow_add hXp]; norm_num
  have hS : S ≤ X / 6 := by
    have hF : (S : ℝ) ≤ Real.sqrt (X : ℝ) := (Nat.floor_le (Real.rpow_nonneg hXp.le _)).trans
      (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
    have hSix : (6 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h := Real.sqrt_le_sqrt (show (36 : ℝ) ≤ X by linarith)
      norm_num at h
      exact h
    have hBound : (S : ℝ) * 6 ≤ X := calc
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul hF hSix (by norm_num) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.mul_self_sqrt hXp.le]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by exact_mod_cast hBound)
  have hw2 : 2 ≤ w := by omega
  let A := fareyUpper K w hw2
  have hA := fareyUpper_is_upper K w hw2
  have hModel : 0 ≤ smallModel n A := by
    change 0 ≤ smallModel n (fareyUpper K w hw2)
    rw [small_model_eq_forward]
    exact common_farey_model_nonneg n K w hw2
  have hFin := hCount n hn w (fareyLevel K w) hw hwZ hZS hS hW.2.2.2 A hA hModel
  have hNetAt := hNetX n hn
  change (21 / 400) * main K X n ≤ forwardNet X n w Z Y at hNetAt
  have hNet' : (21 / 400) * (2 * Real.exp Real.eulerMascheroniConstant *
      (windowUnit X * smallModel n A * bandDensity w Z)) ≤ forwardNet X n w Z Y := by
    dsimp only [A]
    rw [small_model_eq_forward]
    exact hNetAt
  have hFin := hFin hNet'
  dsimp only [A] at hFin
  rw [small_model_eq_forward, Real.rpow_ofNat] at hFin
  change (1 / 500) * main K X n - (ε / 2) * (X : ℝ) / L ^ 6 -
    (Chen39FixedCofactorSquarefree.rightBad (2 * X) w).card ≤ _ at hFin
  have hVBound : cV / L ^ 6 ≤ V := hV X n w (by omega) (hwZ.le.trans hZX) hLogX
  have hSmallSquared : (2 : ℝ) ≤ (X : ℝ) ^ β := by
    linarith only [show (8 : ℝ) ≤ (X : ℝ) ^ β from hWgrowX]
  have hSq := Chen39FixedCofactorSquarefree.right_bad_card (by omega : 120 ≤ X) hSmallSquared
  have hBudget : (c * cV / 2000) * (X : ℝ) / L ^ 6 ≤ (c / 2000) * (X : ℝ) * V := by
    calc
      _ = ((c / 2000) * (X : ℝ)) * (cV / L ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVBound (by positivity)
  have hBad : ((Chen39FixedCofactorSquarefree.rightBad (2 * X) w).card : ℝ) ≤ (c / 2000) * (X : ℝ) * V :=
    (hSq.trans hAbsX).trans hBudget
  have hErr : (ε / 2) * (X : ℝ) / L ^ 6 ≤ (c / 2000) * (X : ℝ) * V := by
    calc
      _ = (c * cV / 2000) * (X : ℝ) / L ^ 6 := by dsimp only [ε]; ring
      _ ≤ _ := hBudget
  have hM := hMainX n
  change (c / 1000) * (X : ℝ) * V ≤ ((roughFiber X n w (p2Right X w)).card : ℝ)
  linarith only [hFin, hBad, hErr, hM]

#print axioms main_ge_common_density
#print axioms p2_supply_of_forward_net

end Chen39P2ForwardNetSupply
