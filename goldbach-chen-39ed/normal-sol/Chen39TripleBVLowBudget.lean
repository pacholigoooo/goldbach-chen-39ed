import Chen39TripleBVApplication

namespace Chen39TripleBVLowBudget

open Finset Filter Chen39TripleSwitchBV Chen39TripleBVPrimitive Chen39TripleBVApplication
open OAI.LargePrimeGaps
open scoped Classical Topology

private theorem log_lower_of_power {x a η : ℝ} (hx : 0 < x) (ha : x ^ η ≤ a) :
    η * Real.log x ≤ Real.log a := by
  rw [← Real.log_rpow hx η]
  exact Real.log_le_log (Real.rpow_pos_of_pos hx _) ha

private theorem harmonic_nonnegative (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  by_cases hn : n = 0
  · simp [hn, harmonic]
  · exact_mod_cast (harmonic_pos hn).le

/-- The profile sum preserves both integer product endpoints. The square-root
error on a live row is bounded by its upper endpoint divided by `X^(η/2)`. -/
theorem profile_budget_le_harmonic {X Y L U : ℕ} {C E η : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hη : 0 < η)
    (hLog : 1 ≤ Real.log (X : ℝ)) (hηLog : 1 ≤ η * Real.log (X : ℝ))
    (hY : (X : ℝ) ^ η ≤ ((Y - 1 : ℕ) : ℝ)) (hUX : U ≤ X)
    (hAbsorb : Real.log (X : ℝ) ^ E ≤ (X : ℝ) ^ (η / 2)) :
    (∑ m ∈ Icc 1 U, let a := max (Y - 1) (L / m)
      let b := U / m
      if a < b then
        (2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-E)) +
          2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ)) / Real.log (a + 1 : ℕ)
      else 0) ≤
      (2 * (C * η ^ (-E) + η⁻¹)) * Real.log (X : ℝ) ^ (-E) *
        (U : ℝ) * (harmonic U : ℝ) := by
  let x : ℝ := X
  let ℓ := Real.log x
  let R := 2 * (C * η ^ (-E) + η⁻¹) * ℓ ^ (-E)
  have hx0 : 0 < x := by
    by_contra! h
    have hz : x = 0 := le_antisymm h (Nat.cast_nonneg _)
    have hh : 1 ≤ Real.log x := hLog
    rw [hz, Real.log_zero] at hh
    norm_num at hh
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLog
  have hXpow := Real.rpow_pos_of_pos hx0 (η / 2)
  have hℓpow := Real.rpow_pos_of_pos hℓ E
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hC (Real.rpow_nonneg hη.le _))
        (inv_nonneg.mpr hη.le))) (Real.rpow_nonneg hℓ.le _)
  have hRow (m : ℕ) (hm : m ∈ Icc 1 U) :
      (let a := max (Y - 1) (L / m)
       let b := U / m
       if a < b then
         (2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-E)) +
           2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ)) / Real.log (a + 1 : ℕ)
       else 0) ≤ R * ((U : ℝ) * (m : ℝ)⁻¹) := by
    let a := max (Y - 1) (L / m)
    let b := U / m
    change (if a < b then _ else _) ≤ _
    by_cases hab : a < b
    · rw [ite_eq_left hab, add_div]
      have ha : x ^ η ≤ (a : ℝ) :=
        hY.trans (by exact_mod_cast (le_max_left (Y - 1) (L / m)))
      have ha0 := (Real.rpow_pos_of_pos hx0 η).trans_le ha
      have haLog : η * ℓ ≤ Real.log (a : ℝ) := log_lower_of_power hx0 ha
      have haLog0 : 0 < Real.log (a : ℝ) :=
        zero_lt_one.trans_le (hηLog.trans haLog)
      have hden : η * ℓ ≤ Real.log (a + 1 : ℕ) :=
        haLog.trans (Real.log_le_log ha0 (by exact_mod_cast (Nat.le_succ a)))
      have hden1 : 1 ≤ Real.log (a + 1 : ℕ) := hηLog.trans hden
      have hbX : (b : ℝ) ≤ x := by
        change ((U / m : ℕ) : ℝ) ≤ (X : ℝ)
        exact_mod_cast (Nat.div_le_self U m).trans hUX
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have hbLog := Real.log_nonneg hb1
      have hbLogX : Real.log (b : ℝ) ≤ ℓ :=
        Real.log_le_log (zero_lt_one.trans_le hb1) hbX
      have hRatio : Real.log (b : ℝ) / Real.log (a + 1 : ℕ) ≤ η⁻¹ := by
        apply (div_le_iff₀ (zero_lt_one.trans_le hden1)).mpr
        calc
          _ ≤ ℓ := hbLogX
          _ = η⁻¹ * (η * ℓ) := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hden (inv_nonneg.mpr hη.le)
      have hLogPower : Real.log (a : ℝ) ^ (-E) ≤ η ^ (-E) * ℓ ^ (-E) := by
        rw [← Real.mul_rpow hη.le hℓ.le, Real.rpow_neg haLog0.le,
          Real.rpow_neg (mul_nonneg hη.le hℓ.le)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hη hℓ) _)
          (Real.rpow_le_rpow (mul_nonneg hη.le hℓ.le) haLog hE)
      have hSqrtGe : x ^ (η / 2) ≤ Real.sqrt (b : ℝ) := by
        rw [Real.sqrt_eq_rpow, show η / 2 = η * (1 / 2) by ring, Real.rpow_mul hx0.le]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _)
          (ha.trans (by exact_mod_cast hab.le)) (by norm_num)
      have hSqrt : Real.sqrt (b : ℝ) ≤ (b : ℝ) * ℓ ^ (-E) := by
        calc
          Real.sqrt (b : ℝ) ≤ (b : ℝ) / x ^ (η / 2) := by
            apply (le_div_iff₀ hXpow).mpr
            exact (mul_le_mul_of_nonneg_left hSqrtGe (Real.sqrt_nonneg _)).trans_eq
              (Real.mul_self_sqrt (Nat.cast_nonneg _))
          _ ≤ _ := by
            rw [div_eq_mul_inv, Real.rpow_neg hℓ.le]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hℓpow hAbsorb) (Nat.cast_nonneg _)
      have hMain :
          2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-E)) / Real.log (a + 1 : ℕ) ≤
            2 * (C * (b : ℝ) * (η ^ (-E) * ℓ ^ (-E))) := by
        have hCb : 0 ≤ C * (b : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
        have hnum : 0 ≤ 2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-E)) :=
          mul_nonneg (by norm_num) (mul_nonneg hCb (Real.rpow_nonneg haLog0.le _))
        exact (div_le_self hnum hden1).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogPower hCb) (by norm_num))
      have hCorrection :
          2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ) / Real.log (a + 1 : ℕ) ≤
            2 * ((b : ℝ) * ℓ ^ (-E)) * η⁻¹ := by
        rw [mul_div_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hSqrt (by norm_num)) hRatio
          (div_nonneg hbLog (zero_lt_one.trans_le hden1).le) (by positivity)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
      have hbDiv : (b : ℝ) ≤ (U : ℝ) * (m : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hm0).mpr (by exact_mod_cast Nat.div_mul_le_self U m)
      exact (add_le_add hMain hCorrection).trans
        ((show _ = R * (b : ℝ) by dsimp [R]; ring).le.trans
          (mul_le_mul_of_nonneg_left hbDiv hR))
    · rw [ite_eq_right hab]
      positivity
  calc
    _ ≤ ∑ m ∈ Icc 1 U, R * ((U : ℝ) * (m : ℝ)⁻¹) := sum_le_sum hRow
    _ = R * (U : ℝ) * (harmonic U : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

/-- Low-conductor contribution on the sieve moduli, with the two exact
product endpoints and the high-prime coprimality hypothesis kept explicit. -/
theorem low_window_bv_eventually (A B K η : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hK : 0 < K) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ P Z Y L U Q : ℕ,
        (P : ℝ) ≤ K * Real.log (X : ℝ) ^ B →
        (X : ℝ) ^ η ≤ ((Y - 1 : ℕ) : ℝ) →
        L ≤ U → U ≤ X → Q ≤ X →
        ∀ mods : Finset ℕ, mods ⊆ Icc 1 Q →
          (∀ q ∈ mods, ∀ v ∈ highPrimes Y X, v.Coprime q) →
          (∑ q ∈ mods, lowWindowAbs P Z Y X L U q / (q.totient : ℝ)) ≤
            C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  let E := A + B + 3
  let H := B + 1
  have hE : 0 < E := by dsimp [E]; linarith
  have hH : 0 < H := by dsimp [H]; linarith
  obtain ⟨C₀, hC₀, X₀, hX₀, hSW⟩ := high_prime_product_low_conductor E H hE hH
  let R := 2 * (C₀ * η ^ (-E) + η⁻¹)
  have hR : 0 < R := by
    dsimp [R]
    exact mul_pos (by norm_num)
      (add_pos_of_nonneg_of_pos (mul_nonneg hC₀.le (Real.rpow_nonneg hη.le _)) (inv_pos.mpr hη))
  let D := 8 * K * R
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  let threshold := max 1 (max η⁻¹ (K / η ^ H))
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hBigLog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop threshold
  have hBigY := ((tendsto_rpow_atTop hη).comp hcast).eventually_ge_atTop X₀
  have hBigCorrection : ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ^ E ≤ (X : ℝ) ^ (η / 2) :=
    hcast.eventually (eventually_log_rpow_le_rpow E (show 0 < η / 2 by positivity))
  filter_upwards [hBigLog, hBigY, hBigCorrection, eventually_ge_atTop (2 : ℕ)] with
    X hLogs hY₀ hAbsorb hX
  intro P Z Y L U Q hP hY hLU hUX hQX mods hMods hCoprime
  let ℓ := Real.log (X : ℝ)
  have hLog : 1 ≤ ℓ := (le_max_left _ _).trans hLogs
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLog
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hηLog : 1 ≤ η * ℓ := by
    have h := (le_max_left η⁻¹ (K / η ^ H)).trans ((le_max_right 1 _).trans hLogs)
    have hh := mul_le_mul_of_nonneg_left h hη.le
    rwa [mul_inv_cancel₀ hη.ne'] at hh
  have hKLog : K ≤ η ^ H * ℓ := by
    have h := (le_max_right η⁻¹ (K / η ^ H)).trans ((le_max_right 1 _).trans hLogs)
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hη _)).mp h).trans_eq (mul_comm _ _)
  have hLogPow : ℓ * ℓ ^ B = ℓ ^ H := by
    calc
      _ = ℓ ^ (1 : ℝ) * ℓ ^ B := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hℓ]; congr 1; dsimp [H]; ring
  have hPLog (a : ℕ) (ha : (X : ℝ) ^ η ≤ (a : ℝ)) :
      (P : ℝ) ≤ Real.log (a : ℝ) ^ H := by
    calc
      _ ≤ K * ℓ ^ B := hP
      _ ≤ (η ^ H * ℓ) * ℓ ^ B := mul_le_mul_of_nonneg_right hKLog (Real.rpow_nonneg hℓ.le _)
      _ = (η * ℓ) ^ H := by rw [Real.mul_rpow hη.le hℓ.le, mul_assoc, hLogPow]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hη.le hℓ.le) (log_lower_of_power hx0 ha) hH.le
  let M := R * ℓ ^ (-E) * (X : ℝ) * (2 * ℓ)
  have hMR : 0 ≤ R * ℓ ^ (-E) := mul_nonneg hR.le (Real.rpow_nonneg hℓ.le _)
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (mul_nonneg hMR (Nat.cast_nonneg _)) (by positivity)
  have hCharacters (q : ℕ) (hq : q ∈ mods) (χ : DirichletCharacter ℂ q)
      (hχ : χ ≠ 1) (hCond : χ.conductor ≤ P) :
      ‖windowCharacterSum (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U χ‖ ≤ M := by
    have : NeZero q := ⟨by have := (mem_Icc.mp (hMods hq)).1; omega⟩
    have hd1 : 1 < χ.conductor := by
      have hz := χ.conductor_ne_zero
      have ho : χ.conductor ≠ 1 := fun he =>
        hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he)
      omega
    rw [switch_character_eq_primitive_profile Z Y X L U hLU χ (hCoprime q hq)]
    let f := coprimeCut (q / χ.conductor) (pairedStock Z Y X)
    have hf (m : ℕ) : |f m| ≤ 1 := by
      change |if m.Coprime (q / χ.conductor) then pairedStock Z Y X m else 0| ≤ 1
      split
      · exact pairedStock_bound Z Y X m
      · norm_num
    have hRows (m : ℕ) (_ : m ∈ Icc 1 U) :
        let a := max (Y - 1) (L / m)
        a < U / m → X₀ ≤ (a : ℝ) ∧ (χ.conductor : ℝ) ≤ Real.log (a : ℝ) ^ H := by
      intro a _
      have ha : (X : ℝ) ^ η ≤ (a : ℝ) :=
        hY.trans (by exact_mod_cast (le_max_left (Y - 1) (L / m)))
      exact ⟨hY₀.trans ha, (by exact_mod_cast hCond : (χ.conductor : ℝ) ≤ P).trans (hPLog a ha)⟩
    exact (hSW Y X L U χ.conductor hLU hUX hd1 f hf hRows χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive).trans ((profile_budget_le_harmonic hC₀.le hE.le hη
        hLog hηLog hY hUX hAbsorb).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hUX) hMR)
          (harmonic_le_twice_log hUX hLog) (harmonic_nonnegative U)
          (mul_nonneg hMR (Nat.cast_nonneg _))))
  have hModuli := low_window_all_moduli_le hM mods hMods hCharacters
  have hHarmQ : (harmonic Q : ℝ) ^ 2 ≤ (2 * ℓ) ^ 2 :=
    pow_le_pow_left₀ (harmonic_nonnegative Q) (harmonic_le_twice_log hQX hLog) 2
  have hExp : ℓ ^ (-E) * ℓ ^ B * ℓ ^ (3 : ℕ) = ℓ ^ (-A) := by
    rw [← Real.rpow_natCast ℓ 3, ← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
    congr 1
    dsimp [E]
    ring
  calc
    _ ≤ M * (P : ℝ) * (harmonic Q : ℝ) ^ 2 := hModuli
    _ ≤ M * (K * ℓ ^ B) * (2 * ℓ) ^ 2 := mul_le_mul
      (mul_le_mul_of_nonneg_left hP hM) hHarmQ (sq_nonneg _) (by positivity)
    _ = D * (X : ℝ) / ℓ ^ A := by
      calc
        _ = D * (X : ℝ) * (ℓ ^ (-E) * ℓ ^ B * ℓ ^ (3 : ℕ)) := by
          dsimp only [D, M]
          ring
        _ = _ := by rw [hExp, Real.rpow_neg hℓ.le, ← div_eq_mul_inv]

/-- The exact ceiling cutoff leaves any fixed power below one third available
as a lower bound for the lower endpoint of a live prime profile. -/
theorem high_cutoff_eventually {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 3) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ η ≤
      ((⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1 : ℕ) : ℝ) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hRatio := ((tendsto_rpow_atTop (sub_pos.mpr hη')).comp hcast).eventually_ge_atTop 2
  filter_upwards [hRatio, eventually_ge_atTop (1 : ℕ)] with X hRatio hX
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hLeft : 1 ≤ (X : ℝ) ^ η := Real.one_le_rpow hX₁ hη.le
  have hGain : (X : ℝ) ^ η + 1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (X : ℝ) ^ η * 2 := by linarith
      _ ≤ (X : ℝ) ^ η * (X : ℝ) ^ (1 / 3 - η) :=
        mul_le_mul_of_nonneg_left hRatio (Real.rpow_nonneg hX₀.le _)
      _ = _ := by rw [← Real.rpow_add hX₀]; congr 1; ring
  have hCeil := Nat.le_ceil ((X : ℝ) ^ (1 / 3 : ℝ))
  have hCeil₁ : 1 ≤ ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊ : ℕ) from by
      exact (by linarith : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ)).trans hCeil)
  rw [Nat.cast_sub hCeil₁, Nat.cast_one]
  linarith only [hGain, hCeil]

#print axioms profile_budget_le_harmonic
#print axioms low_window_bv_eventually
#print axioms high_cutoff_eventually

end Chen39TripleBVLowBudget
