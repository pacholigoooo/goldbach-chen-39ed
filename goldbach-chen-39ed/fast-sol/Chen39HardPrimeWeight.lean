import ChenAllBandAsymptotic
import ChenAllBandLabels

namespace Chen39HardPrimeWeight

open Finset Filter ChenAllBandLabels Chen39SmallCofactorRows Chen39CofactorCommonDensity
open Chen39SymmetricSquareSieve (lambdaTwo)
open ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut (Clean)
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_upper
  from Chen39SymmetricSquareSieve
open private ChenSquareTailLittleO.eventually_log_pow_le_rpow from ChenSquareTailLittleO
open private Chen39CofactorCommonDensity.eventually_log_near_X from Chen39CofactorCommonDensity

noncomputable def hardPrimeWeight (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q => (q + 6).Prime), lambdaTwo (q + 6) * lambdaTwo (q + 8)

private theorem retained_five_eq (n w : ℕ) : retained n w 5 = commonDensity n w := by
  rw [retained, commonDensity, density, prod_filter]
  apply prod_congr rfl
  intro p hp
  by_cases h : p ∣ 5
  · have hPrime := Nat.prime_of_mem_primesLE hp
    have hp5 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hPrime.ne_one
    simp [hp5, rightRoots, localMass]
  · simp [h]

private theorem hard_prime_pointwise {X n q w : ℕ}
    (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (h : Chen39SmallCofactorCandidates.CandidateData X n q w)
    (h6 : (q + 6).Prime) (h8 : lambdaTwo (q + 8) ≠ 0) :
    q ∈ tagRow n w 1 5 ∧
      lambdaTwo (q + 6) * lambdaTwo (q + 8) ≤
        4 * Real.log 5 * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 := by
  have hSixLarge : w < q + 6 :=
    (show w ≤ w ^ 2 by simpa [pow_two] using Nat.mul_le_mul_left w (show 1 ≤ w by omega)).trans_lt h.square_cut
  have h6clean : Clean w (q + 6) := by
    intro ℓ hℓ hDiv
    obtain ⟨hℓw, hℓp⟩ := Nat.mem_primesLE.mp hℓ
    exact hSixLarge.not_ge (((Nat.dvd_prime h6).mp hDiv).resolve_left hℓp.ne_one ▸ hℓw)
  have h5mem : 5 ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  obtain ⟨hp, hp₂, hq, hq₂⟩ := h.anchor_clean
  have hFive : 5 ∣ q + 8 := ChenForcedFiveLambdaTwo.forced_five_of_clean_neighbours
    (Nat.sub_add_cancel h.le_target) hn (hp 5 h5mem) (hp₂ 5 h5mem) (hq 5 h5mem) (hq₂ 5 h5mem) (h6clean 5 h5mem)
  have h8pos := lt_of_le_of_ne (Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 8)) h8.symm
  let s := allCoFactorTag w (q + 8)
  obtain ⟨hs, _, hsClean, hsBound⟩ := mem_allCoFactorTag (w := w) h.le_target (by
    have := h.square_cut
    omega) h.shift_squarefree.2 h8pos
  change s ∈ tags w at hs
  change ∀ ℓ ∈ w.primesLE, ¬ℓ ∣ s → ¬ℓ ∣ q + 8 at hsClean
  change lambdaTwo (q + 8) ≤ 2 * Real.log ((n + 8 : ℕ) : ℝ) * tagWeight (n + 8) s at hsBound
  have hDiv : 5 ∣ s := by
    by_contra hNot
    exact hsClean 5 h5mem hNot hFive
  have hEq : s = 5 := by
    rcases mem_insert.mp hs with hOne | hPrime
    · simp [hOne] at hDiv
    · exact ((Nat.dvd_prime (Nat.prime_of_mem_primesLE hPrime)).mp hDiv).resolve_left (by decide) |>.symm
  rw [hEq] at hsClean hsBound
  constructor
  · apply mem_tagRow h.le_target (one_dvd _) hFive
    intro ℓ hℓ _ hNot
    exact ⟨hq ℓ hℓ, hq₂ ℓ hℓ, h6clean ℓ hℓ, hsClean ℓ hℓ (by simpa only [one_mul] using hNot),
      hp ℓ hℓ, hp₂ ℓ hℓ⟩
  · have hLeft := Chen39SymmetricSquareSieve.lambdaTwo_upper (show q + 6 ≤ n + 8 from by
      have := h.le_target
      omega)
    rw [tagWeight, ite_eq_right (by decide : (5 : ℕ) ≠ 1), Nat.cast_ofNat] at hsBound
    apply (mul_le_mul hLeft hsBound h8pos.le (by positivity)).trans_eq
    ring

/-- The forced small factor costs one power of the logarithm on the
genuine prime part of either hard residue. -/
theorem hard_prime_weight_le {X n w : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4) (hw : 5 ≤ w)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Chen39SmallCofactorCandidates.CandidateData X n q w) :
    let V := commonDensity n w
    let B := Real.log ((n + 8 : ℕ) : ℝ)
    hardPrimeWeight S ≤ 4 * Real.log 5 * B ^ 3 * (4 * (n : ℝ) * V / 5 + (4 * V + (w : ℝ) ^ 4128)) := by
  intro V B
  let T := S.filter (fun q => (q + 6).Prime)
  let H := T.filter (fun q => lambdaTwo (q + 8) ≠ 0)
  let W (q : ℕ) := lambdaTwo (q + 6) * lambdaTwo (q + 8)
  let M := 4 * Real.log 5 * B ^ 3
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    (pow_nonneg (Real.log_natCast_nonneg _) _)
  have hAt (q : ℕ) (hq : q ∈ H) : q ∈ tagRow n w 1 5 ∧ W q ≤ M := by
    obtain ⟨hT, hRight⟩ := mem_filter.mp hq
    obtain ⟨hqS, hPrime⟩ := mem_filter.mp hT
    exact hard_prime_pointwise hn hw (hS q hqS) hPrime hRight
  have hCard : H.card ≤ (tagRow n w 1 5).card := card_le_card fun q hq => (hAt q hq).1
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hProd : retained n w (1 * 5) ≤ V := by rw [one_mul, retained_five_eq]
  have hRow := tagged_row_upper hV (by decide : 0 < 1) (by decide : 0 < 5) (by decide) hProd
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul] at hRow
  have hSame : ∑ q ∈ H, W q = ∑ q ∈ T, W q := by
    refine sum_subset (filter_subset _ _) (fun q hq hNQ => ?_)
    have hZero : lambdaTwo (q + 8) = 0 := by
      by_contra hNZ
      exact hNQ (mem_filter.mpr ⟨hq, hNZ⟩)
    simp [W, hZero]
  change ∑ q ∈ T, W q ≤ _
  rw [← hSame]
  calc
    _ ≤ ∑ _q ∈ H, M := sum_le_sum fun q hq => (hAt q hq).2
    _ = M * (H.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hCard).trans hRow) hM

/-- On the hard targets, any positive lower bound for the genuine prime
part must allow the forced-five loss of one logarithm. -/
theorem eventually_physical_hard_prime_weight_le {β α : ℝ}
    (hβ : 0 < β) (hα : 0 < α) (hξ : α ≤ min (β / 2) (1 / 8192)) (hExp : 4128 * α < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ ChenPowerRows.window X, n % 5 = 1 ∨ n % 5 = 4 → ∀ z : ℕ,
      let w := ⌊(X : ℝ) ^ α⌋₊
      ∀ S : Finset ℕ, S ⊆ ChenNearRightProductSquarefree.productSquarefreeAnchored X z n β →
        hardPrimeWeight S ≤ 24 * Real.log 5 * (X : ℝ) * commonDensity n w * Real.log (X : ℝ) ^ 3 := by
  obtain ⟨c, hc, hCommon⟩ := commonDensity_inverse_log_lower
  let d : ℝ := 1 - 4128 * α
  have hd : 0 < d := sub_pos.mpr hExp
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hW := (tendsto_rpow_atTop hα).comp hCast
  have hPow := ChenSquareTailLittleO.eventually_log_pow_le_rpow hCast 6 hd hc
  filter_upwards [eventually_ge_atTop (120 : ℕ), hLog.eventually_ge_atTop 1,
    hW.eventually_ge_atTop (5 : ℝ), hPow, Chen39CofactorCommonDensity.eventually_log_near_X]
    with X hX hℓ₁ hPower hDecay hNear n hn hn5 z w S hS
  obtain ⟨_, hN⟩ := mem_Icc.mp (mem_filter.mp hn).1
  let x : ℝ := X
  let ℓ := Real.log x
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  let V := commonDensity n w
  let E := (w : ℝ) ^ 4128
  change 1 ≤ ℓ at hℓ₁
  change ℓ ^ 6 ≤ c * x ^ d at hDecay
  have hx₄ : 4 ≤ x := by change (4 : ℝ) ≤ X; exact_mod_cast (show 4 ≤ X by omega)
  have hx : 0 < x := by linarith only [hx₄]
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hℓ₁
  have hV : 0 ≤ V := (commonDensity_bounds n w).1
  have hWall : (w : ℝ) ≤ x ^ α := Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hw5 : 5 ≤ w := Nat.le_floor hPower
  have hwX : w ≤ X := by
    have hα₁ : α ≤ (1 : ℝ) := hξ.trans ((min_le_right ..).trans (by norm_num))
    have hCmp := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith only [hx₄]) hα₁
    rw [Real.rpow_one] at hCmp
    exact Nat.cast_le.mp (hWall.trans hCmp)
  have hDensity : c / ℓ ^ 6 ≤ V := hCommon X n w (by omega) hwX hℓ₁
  have hError : E ≤ x * V := by
    have hPowerOut : x ^ (4128 * α) * ℓ ^ 6 ≤ c * x := by
      refine (mul_le_mul_of_nonneg_left hDecay (by positivity : 0 ≤ x ^ (4128 * α))).trans_eq ?_
      calc
        _ = c * (x ^ (4128 * α) * x ^ d) := by ring
        _ = _ := by rw [← Real.rpow_add hx, show 4128 * α + d = 1 by dsimp only [d]; ring, Real.rpow_one]
    calc
      _ ≤ (x ^ α) ^ 4128 := pow_le_pow_left₀ (Nat.cast_nonneg _) hWall _
      _ = x ^ (4128 * α) := by rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, mul_comm α]
      _ ≤ c * x / ℓ ^ 6 := (le_div_iff₀ (pow_pos hℓ _)).mpr hPowerOut
      _ = x * (c / ℓ ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDensity hx.le
  have hB : B ^ 3 ≤ (3 / 2 : ℝ) * ℓ ^ 3 := by
    calc
      _ ≤ ((11 / 10 : ℝ) * ℓ) ^ 3 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (hNear n hN) _
      _ = ((11 / 10 : ℝ) ^ 3) * ℓ ^ 3 := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hℓ.le _)
  have hnR : (n : ℝ) ≤ 2 * x := by change (n : ℝ) ≤ 2 * (X : ℝ); exact_mod_cast hN
  have hCount : 4 * (n : ℝ) * V / 5 + (4 * V + E) ≤ 4 * x * V := by
    have hNV := mul_le_mul_of_nonneg_right hnR hV
    have hXV := mul_le_mul_of_nonneg_right hx₄ hV
    linarith only [hError, hNV, hXV, mul_nonneg hx.le hV]
  have hFinite := hard_prime_weight_le hn5 hw5 S (fun _ hq =>
    Chen39SmallCofactorCandidates.mem_candidate hX hβ hξ (hS hq))
  change hardPrimeWeight S ≤ 4 * Real.log 5 * B ^ 3 * (4 * (n : ℝ) * V / 5 + (4 * V + E)) at hFinite
  have hLog5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
  have hB₀ : 0 ≤ B := Real.log_natCast_nonneg _
  have hE : 0 ≤ E := pow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ _ := hFinite
    _ ≤ 4 * Real.log 5 * ((3 / 2 : ℝ) * ℓ ^ 3) * (4 * x * V) := by gcongr
    _ = _ := by change _ = 24 * Real.log 5 * x * V * ℓ ^ 3; ring

#print axioms hard_prime_weight_le
#print axioms eventually_physical_hard_prime_weight_le

end Chen39HardPrimeWeight
