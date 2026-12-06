import Chen39P2SwitchFiber
import Chen39P2SwitchMass
import Chen39ReverseBlockWeights
import Chen39SwitchDensityRatio
import Chen39CofactorP3Mertens

/-! Substitution of the certified main stock into the actual reversed debit. -/

namespace Chen39P2SwitchApplication

open Finset Filter Chen39P2SwitchDebit Chen39P2SwitchFiber Chen39P2SwitchMass
open Chen39CofactorPrimeSieve Chen39CofactorRoughTransfer Chen39CofactorChenCore
open Chen39CofactorP4Hybrid Chen39CofactorP3Mertens
open Chen39LinearSieveAudit (bandPrimes mem_bandPrimes)
open Chen39TripleSwitch (lowerShift upperShift sevenClass)
open Chen39TripleBVAssembly (switchStockWeight)
open Chen39ReverseBlockWeights
open scoped Classical Topology

theorem exact_reverse_debit_le_stock {X n w Z Z₀ Y S : ℕ} (hX : 480 ≤ X)
    (hn : n ∈ hardTargets X) (hw : 8 ≤ w) (hwS : w < S) (hS : S ≤ X / 6) (hZ : Z₀ ≤ Z) :
    ((reverseDebit Y (forwardCarrier X n w Z) (squarefreeKeep X w)).card : ℝ) ≤
      ∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z₀ Y t := by
  let U := forwardCarrier X n w Z
  have hWindow (u : ℕ) (hu : u ∈ U) : u ∈ cofactorWindow X :=
    (mem_rough_prime_cofactors.mp (mem_filter.mp hu).1).1
  have hPhysical (u : ℕ) (hu : u ∈ U) :=
    cofactor_physical hX (mem_filter.mp hn).1 (hWindow u hu)
  have hShift (u : ℕ) (hu : u ∈ U) : switchValue u = rightOf u + 6 := by
    have hEq := (hPhysical u hu).2.2.2.1
    unfold switchValue
    omega
  have hHigh (u : ℕ) (hu : u ∈ U) (r : ℕ) (hr : r ∈ (switchValue u).primeFactors) :
      Z₀ ≤ r := by
    obtain ⟨_, _, _, _, _, _, hq₆, _, _⟩ := mem_rough_prime_cofactors.mp (mem_filter.mp hu).1
    obtain ⟨hrp, hrD, htNe⟩ := Nat.mem_primeFactors.mp hr
    exact hZ.trans (rough_of_small_and_band (y := w) (z := Z) (t := switchValue u) (by omega)
      (by rwa [hShift u hu]) (mem_filter.mp hu).2.2 r
        ((Nat.mem_primeFactorsList htNe).mpr ⟨hrp, hrD⟩))
  have hKeep (u : ℕ) (hu : u ∈ U) :
      0 < u ∧ switchValue u ∈ Ioc (lowerShift X) (upperShift X) ∧
        literalReverseKeep n w S (switchValue u) := by
    obtain ⟨huLo, huHi⟩ := mem_Ioc.mp (hWindow u hu)
    obtain ⟨_, _, huP, _, hq₀, hq₂, hq₆, hp₀, hp₂⟩ :=
      mem_rough_prime_cofactors.mp (mem_filter.mp hu).1
    have hMod := (mem_filter.mp hu).2.1
    have hClass : sevenClass n < 210 := by unfold sevenClass; split <;> decide
    have hMod' : u ≡ sevenClass n [MOD 210] := by
      change u % 210 = sevenClass n % 210
      rwa [Nat.mod_eq_of_lt hClass]
    have ht5 : switchValue u + 2 = 5 * u := by unfold switchValue; omega
    have hqN := (hPhysical u hu).1
    have ht₆ : 6 ≤ switchValue u := by rw [hShift u hu]; omega
    have htN : switchValue u ≤ n + 6 := by rw [hShift u hu]; omega
    have hQ : switchValue u - 6 = rightOf u := by rw [hShift u hu]; omega
    have hP : n + 6 - switchValue u = n - rightOf u := by rw [hShift u hu]; omega
    refine ⟨by omega, mem_Ioc.mpr ⟨?_, ?_⟩,
      literal_keep_of_prime_cofactor ht5 ht₆ htN huP hwS (hS.trans huLo.le) hMod' ?_⟩
    · unfold switchValue lowerShift
      omega
    · unfold switchValue upperShift
      omega
    · intro p hp
      have h := mem_smallPrimes.mp hp
      have hmem : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨h.2.2, h.1⟩
      rw [hQ, hP, hShift u hu]
      exact ⟨hq₆ p hmem, hq₀ p hmem, hq₂ p hmem, hp₀ p hmem, hp₂ p hmem⟩
  have hSf (u : ℕ) (hu : u ∈ U) (hsf : squarefreeKeep X w u) : Squarefree (switchValue u) := by
    obtain ⟨_, huW, huP, _, hq₀, hq₂, hq₆, _, _⟩ :=
      mem_rough_prime_cofactors.mp (mem_filter.mp hu).1
    obtain ⟨_, hqI, _, hEq, _⟩ := hPhysical u hu
    obtain ⟨hqL, hqU⟩ := mem_Ioc.mp hqI
    have hAll := Chen39FixedCofactorSquarefree.right_squarefree
      ((Nat.zero_le _).trans_lt hqL) (show rightOf u ≤ 2 * X by omega)
      hw le_rfl hq₀ hq₂ hq₆ huW huP hEq hsf
    rw [hShift u hu]
    apply hAll.squarefree_of_dvd
    unfold Chen39OneSidedSquarefree.rightProduct
    exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  exact reverseDebit_card_le_stock U (squarefreeKeep X w) _ hKeep hHigh hSf
    (Chen39TripleSwitchBV.switch_endpoints hX).2.2

theorem largeSiftDensity_eq_bandDensity {w S : ℕ} (hw : 8 ≤ w) :
    largeSiftDensity w S = bandDensity w S := by
  have hP : largePrimes w S = bandPrimes w S := by
    ext p
    rw [mem_largePrimes, mem_bandPrimes, max_eq_right (by omega : 2 ≤ w)]
    constructor
    · rintro ⟨hp, _, hwp, hpS⟩
      exact ⟨hp, hwp, hpS⟩
    · rintro ⟨hp, hwp, hpS⟩
      exact ⟨hp, by omega, hwp, hpS⟩
  rw [largeSiftDensity, bandDensity, hP]
  apply prod_congr rfl
  intro p hp
  rw [GoldbachRoughFifth.progressionDensity_prime (mem_bandPrimes.mp hp).1]

/-- The reversal of the literal forward debit, in the common forward
prime-window unit, with the certified full stock already substituted. -/
theorem actual_reverse_debit_le_common_main (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
      ∀ n ∈ hardTargets X, ∀ w D : ℕ,
      8 ≤ w → w < Z → Z ≤ S → S ≤ X / 6 → (D : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      ∀ A : BlockWeight (smallPrimes w) D, UpperBlock A → 0 ≤ smallModel n A →
      ((reverseDebit Y (forwardCarrier X n w Z) (squarefreeKeep X w)).card : ℝ) ≤
        (11 / 20) * windowUnit X * smallModel n A *
          ((Real.exp Real.eulerMascheroniConstant + η) *
            ((91 / 249 + η) * bandDensity w Z)) +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  have hRows := actual_reverse_stock_upper_rosser_two ε η hε hη
  have hRatio := Chen39SwitchDensityRatio.eventually_bandDensity_le_mul
    (a := 91 / 1000) (c := 249 / 1000) (by norm_num) (by norm_num) hη
  filter_upwards [hRows, actual_stock_le_common_window, hRatio,
    eventually_ge_atTop (480 : ℕ)] with X hRowsX hStock hRatioX hX
  let Z₀ := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
  have hXZ : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hZ : Z₀ ≤ Z := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hXZ (by norm_num))
  dsimp only
  intro n hn w D hw hwZ hZS hS hD A hA hM
  have hwS := hwZ.trans_le hZS
  have hMain := hRowsX n w D hwS hD A hA hM
  have hd := hRatioX w Z S (by omega) hwZ hZS le_rfl le_rfl
  rw [show (91 / 1000 : ℝ) / (249 / 1000 : ℝ) = 91 / 249 by norm_num] at hd
  have hStockNonneg : 0 ≤ Chen39TripleBVStockChange.fullStock X Z₀ Y / (1050 : ℕ).totient := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    unfold Chen39TripleBVStockChange.fullStock switchStockWeight
    exact sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by norm_num)
  have hUnitNonneg : 0 ≤ (11 / 20) * windowUnit X := hStockNonneg.trans hStock
  have hFactor : 0 ≤ Real.exp Real.eulerMascheroniConstant + η := by positivity
  refine (exact_reverse_debit_le_stock hX hn hw hwS hS hZ).trans (hMain.trans ?_)
  rw [largeSiftDensity_eq_bandDensity hw]
  refine add_le_add ?_ le_rfl
  exact mul_le_mul (mul_le_mul_of_nonneg_right hStock hM) (mul_le_mul_of_nonneg_left hd hFactor)
    (mul_nonneg hFactor (bandDensity_pos w S).le) (mul_nonneg hUnitNonneg hM)

noncomputable def forwardNet (X n w Z Y : ℕ) : ℝ :=
  let U := forwardCarrier X n w Z
  (∑ u ∈ U, forwardWeight X u) - markedTotal Z Y U (forwardWeight X) / 2

private theorem window_unit_nonneg {X : ℕ} (hX : 480 ≤ X) : 0 ≤ windowUnit X := by
  have hAB : X / 6 ≤ 7 * X / 40 := by omega
  unfold windowUnit
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg X))

private theorem reverse_coefficient {E η : ℝ} (hE : 0 < E) (hη : 0 < η)
    (hη₁ : η ≤ 1 / 10000) (hηE : η ≤ E / 10000) :
    (11 / 20) * ((E + η) * (91 / 249 + η)) ≤ (101 / 1000) * (2 * E) := by
  have hF : E + η ≤ (1 + 1 / 10000) * E := by linarith
  have hG : (91 / 249 : ℝ) + η ≤ 91 / 249 + 1 / 10000 := add_le_add le_rfl hη₁
  have hp := mul_le_mul hF hG (by positivity) (by positivity)
  calc
    _ ≤ (11 / 20) * (((1 + 1 / 10000) * E) * (91 / 249 + 1 / 10000)) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ _ := by nlinarith only [hE.le]

/-- After the actual reversal, a single forward signed main-term lower
bound remains. The finite right squarefree cost is still displayed. -/
theorem roughFiber_ge_of_forward_net (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
      ∀ n ∈ hardTargets X, ∀ w D : ℕ,
      8 ≤ w → w < Z → Z ≤ S → S ≤ X / 6 → (D : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      ∀ A : BlockWeight (smallPrimes w) D, UpperBlock A → 0 ≤ smallModel n A →
      let P := (2 * Real.exp Real.eulerMascheroniConstant) *
        (windowUnit X * smallModel n A * bandDensity w Z)
      (21 / 400) * P ≤ forwardNet X n w Z Y →
      (1 / 500) * P - (ε / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) -
        (Chen39FixedCofactorSquarefree.rightBad (2 * X) w).card ≤
        ((roughFiber X n w (Chen39AffineP2Transfer.p2Right X w)).card : ℝ) := by
  let E := Real.exp Real.eulerMascheroniConstant
  let η := min 1 E / 10000
  have he : 0 < E := Real.exp_pos _
  have hη : 0 < η := div_pos (lt_min zero_lt_one he) (by norm_num)
  have hη₁ : η ≤ 1 / 10000 := div_le_div_of_nonneg_right (min_le_left 1 E) (by norm_num)
  have hηE : η ≤ E / 10000 := div_le_div_of_nonneg_right (min_le_right 1 E) (by norm_num)
  filter_upwards [actual_reverse_debit_le_common_main ε η hε hη,
    eventually_ge_atTop (480 : ℕ)] with X hReverse hX
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXZ : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hZ : 1 ≤ Z := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hXpos _)
  have hZY : Z ≤ Y := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hXZ (by norm_num))
  have hCube : X ≤ Y ^ 3 := by
    have h₁ : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_mul_natCast hXpos.le]
      norm_num
    have h₂ := pow_le_pow_left₀ (Real.rpow_nonneg hXpos.le (1 / 3 : ℝ))
      (Nat.le_ceil ((X : ℝ) ^ (1 / 3 : ℝ))) 3
    rw [h₁] at h₂
    exact_mod_cast h₂
  dsimp only
  intro n hn w D hw hwZ hZS hS hD A hA hM hNet
  have hRaw := hReverse n hn w D hw hwZ hZS hS hD A hA hM
  have hC := reverse_coefficient he hη hη₁ hηE
  let P := 2 * E * (windowUnit X * smallModel n A * bandDensity w Z)
  have hPos : 0 ≤ windowUnit X * smallModel n A * bandDensity w Z :=
    mul_nonneg (mul_nonneg (window_unit_nonneg hX) hM) (bandDensity_pos w Z).le
  have hMain : (11 / 20) * windowUnit X * smallModel n A *
      ((E + η) * ((91 / 249 + η) * bandDensity w Z)) ≤ (101 / 1000) * P := by
    calc
      _ = (11 / 20) * ((E + η) * (91 / 249 + η)) *
          (windowUnit X * smallModel n A * bandDensity w Z) := by ring
      _ ≤ ((101 / 1000) * (2 * E)) * (windowUnit X * smallModel n A * bandDensity w Z) :=
        mul_le_mul_of_nonneg_right hC hPos
      _ = _ := by dsimp only [P]; ring
  have hD' := hRaw.trans (add_le_add hMain le_rfl)
  have hCount := roughFiber_ge_switch_debits hX hn hw hZ hZY hCube
  let F := forwardNet X n w Z Y
  let T : ℝ := (reverseDebit Y (forwardCarrier X n w Z) (squarefreeKeep X w)).card
  let bad : ℝ := (Chen39FixedCofactorSquarefree.rightBad (2 * X) w).card
  let err := ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ)
  have hF : (21 / 400) * P ≤ F := hNet
  have hT : T ≤ (101 / 1000) * P + err := hD'
  have hCount' : F - T / 2 - bad ≤
      ((roughFiber X n w (Chen39AffineP2Transfer.p2Right X w)).card : ℝ) := hCount
  change (1 / 500) * P - (ε / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) - bad ≤ _
  rw [show (ε / 2) * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) = err / 2 by dsimp only [err]; ring]
  linarith only [hF, hT, hCount']

#print axioms exact_reverse_debit_le_stock
#print axioms actual_reverse_debit_le_common_main
#print axioms roughFiber_ge_of_forward_net

end Chen39P2SwitchApplication
