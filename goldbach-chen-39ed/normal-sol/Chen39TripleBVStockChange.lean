import Chen39TripleBVAssembly
import Chen39TripleBVSecondMoment

/-! The cost of replacing the coprime reverse center by the full switched stock. -/

namespace Chen39TripleBVStockChange

open Finset Filter Chen39TripleSwitch Chen39TripleSwitchBV Chen39TripleBVAssembly
open Chen39TripleBVCompression Chen39TripleBVSecondMoment
open scoped Classical Topology

noncomputable def fullStock (X Z Y : ℕ) : ℝ :=
  ∑ t ∈ Ioc (lowerShift X) (upperShift X), switchStockWeight X Z Y t

noncomputable def coprimeStock (X Z Y h : ℕ) : ℝ :=
  ∑ t ∈ (Ioc (lowerShift X) (upperShift X)).filter (fun t => t.Coprime h), switchStockWeight X Z Y t

noncomputable def stockDefect (X Z Y h : ℕ) : ℝ := fullStock X Z Y - coprimeStock X Z Y h

theorem switchStockWeight_eq_multiplicity (X Z Y t : ℕ) :
    switchStockWeight X Z Y t = (pointMultiplicity Z Y X t : ℝ) / 2 := by
  unfold switchStockWeight pointMultiplicity
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem switch_weight_nonneg (X Z Y t : ℕ) : 0 ≤ switchStockWeight X Z Y t := by
  rw [switchStockWeight_eq_multiplicity]
  positivity

private theorem switch_weight_le_one (X Z Y t : ℕ) : switchStockWeight X Z Y t ≤ 1 := by
  rw [switchStockWeight_eq_multiplicity]
  apply (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast pointMultiplicity_le_two Z Y X t

theorem stockDefect_eq_bad (X Z Y h : ℕ) :
    stockDefect X Z Y h = ∑ t ∈ Ioc (lowerShift X) (upperShift X) with ¬ t.Coprime h,
      switchStockWeight X Z Y t := by
  unfold stockDefect fullStock coprimeStock
  have h := sum_filter_add_sum_filter_not (Ioc (lowerShift X) (upperShift X))
    (fun t => t.Coprime h) (switchStockWeight X Z Y)
  linarith

theorem stockDefect_nonneg (X Z Y h : ℕ) : 0 ≤ stockDefect X Z Y h := by
  rw [stockDefect_eq_bad]
  exact sum_nonneg (fun t _ => switch_weight_nonneg X Z Y t)

private theorem active_bad_has_low_divisor {X Z Y h t : ℕ} (hh : 0 < h)
    (hHigh : ∀ p ∈ highPrimes Y X, p.Coprime h) (hNot : ¬t.Coprime h)
    (ht : 0 < switchStockWeight X Z Y t) :
    ∃ r ∈ h.primeFactors.filter (Z ≤ ·), r ∣ t := by
  have hM : 0 < pointMultiplicity Z Y X t := by
    rw [switchStockWeight_eq_multiplicity] at ht
    have ht' := (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp ht
    rw [zero_mul] at ht'
    exact_mod_cast ht'
  obtain ⟨x, hx⟩ := card_pos.mp hM
  obtain ⟨hBox, hT⟩ := mem_filter.mp hx
  obtain ⟨hRS, hV⟩ := mem_product.mp hBox
  obtain ⟨hR, hS⟩ := mem_product.mp hRS
  obtain ⟨hRI, hPrime⟩ := mem_filter.mp hR
  have hBad : ¬x.1.1.Coprime h := fun hG => hNot (by
    rw [← hT, value, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨hG, hHigh x.1.2 hS⟩, hHigh x.2 hV⟩)
  have hd : x.1.1 ∣ h := by
    by_contra hd
    exact hBad (hPrime.coprime_iff_not_dvd.mpr hd)
  have htD : x.1.1 ∣ t := hT ▸ (dvd_mul_right x.1.1 x.1.2).trans (dvd_mul_right _ x.2)
  exact ⟨x.1.1, mem_filter.mpr ⟨hPrime.mem_primeFactors hd hh.ne', (mem_Ico.mp hRI).1⟩, htD⟩

private theorem card_multiples_Ioc_le (X r : ℕ) (hr : 0 < r) :
    ((Ioc 0 X).filter (r ∣ ·)).card ≤ X / r := by
  let S := (Ioc 0 X).filter (r ∣ ·)
  have hInj : Set.InjOn (fun t : ℕ => t / r) (↑S : Set ℕ) := by
    intro u hu v hv he
    change u / r = v / r at he
    have hu' := Nat.mul_div_cancel' (mem_filter.mp hu).2
    have hv' := Nat.mul_div_cancel' (mem_filter.mp hv).2
    exact hu'.symm.trans ((congrArg (r * ·) he).trans hv')
  have hSub : S.image (· / r) ⊆ Icc 1 (X / r) := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    obtain ⟨hT, hd⟩ := mem_filter.mp ht
    obtain ⟨hT₀, hTX⟩ := mem_Ioc.mp hT
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hT₀ hd) hr, Nat.div_le_div_right hTX⟩
  have h := card_le_card hSub
  rw [card_image_of_injOn hInj, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h

/-- For the true box, each large prime dividing the modulus admits at most `X/Z` bad product values. -/
theorem stockDefect_le_low_divisors {X Z Y h : ℕ} (hX : 480 ≤ X) (hZ : 0 < Z) (hh : 0 < h)
    (hHigh : ∀ p ∈ highPrimes Y X, p.Coprime h) :
    stockDefect X Z Y h ≤ (h.primeFactors.filter (Z ≤ ·)).card * ((X / Z : ℕ) : ℝ) := by
  let I := Ioc (lowerShift X) (upperShift X)
  let Bad := (I.filter (fun t => ¬ t.Coprime h)).filter (fun t => 0 < switchStockWeight X Z Y t)
  let P := h.primeFactors.filter (Z ≤ ·)
  let multiples (p : ℕ) := (Ioc 0 X).filter (p ∣ ·)
  have hUpper := (switch_endpoints hX).2.2
  have hCover : Bad ⊆ P.biUnion multiples := by
    intro t ht
    obtain ⟨htBad, htPos⟩ := mem_filter.mp ht
    obtain ⟨htI, htN⟩ := mem_filter.mp htBad
    obtain ⟨p, hp, hpt⟩ := active_bad_has_low_divisor hh hHigh htN htPos
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp htI).1, (mem_Ioc.mp htI).2.trans hUpper⟩, hpt⟩⟩
  have hCard : Bad.card ≤ P.card * (X / Z) := by
    calc
      _ ≤ (P.biUnion multiples).card := card_le_card hCover
      _ ≤ ∑ p ∈ P, (multiples p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, X / Z := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpF, hpZ⟩ := mem_filter.mp hp
        exact (card_multiples_Ioc_le X p (Nat.prime_of_mem_primeFactors hpF).pos).trans
          (Nat.div_le_div_left hpZ hZ)
      _ = _ := by simp
  rw [stockDefect_eq_bad]
  change (∑ t ∈ I with ¬ t.Coprime h, switchStockWeight X Z Y t) ≤ _
  calc
    _ = ∑ t ∈ Bad, switchStockWeight X Z Y t := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht htNot
      exact le_antisymm (le_of_not_gt (fun hp => htNot (mem_filter.mpr ⟨ht, hp⟩)))
        (switch_weight_nonneg X Z Y t)
    _ ≤ (Bad.card : ℝ) := by
      calc
        _ ≤ ∑ _t ∈ Bad, (1 : ℝ) := sum_le_sum (fun t _ => switch_weight_le_one X Z Y t)
        _ = _ := by simp
    _ ≤ _ := by exact_mod_cast hCard

noncomputable def centerCorrection (X Z Y n : ℕ) (R : SieveRow) : ℝ :=
    (rowResidues n R).card * (stockDefect X Z Y (rowModulus R) / (rowModulus R).totient)

noncomputable def rowFullStockRemainder (X Z Y n : ℕ) (R : SieveRow) : ℝ :=
  (∑ t ∈ Ioc (lowerShift X) (upperShift X) with rowCondition n R t, switchStockWeight X Z Y t) -
    (rowResidues n R).card * (fullStock X Z Y / (rowModulus R).totient)

theorem rowFullStockRemainder_eq (X Z Y n : ℕ) (R : SieveRow) :
    rowFullStockRemainder X Z Y n R = rowStockRemainder X Z Y n R - centerCorrection X Z Y n R := by
  unfold rowFullStockRemainder rowStockRemainder centerCorrection stockDefect coprimeStock
  rw [sub_div]
  ring

theorem signed_full_row_remainder_le (X Z Y n : ℕ) (Rows : Finset SieveRow)
    (weight : SieveRow → ℝ) :
    |∑ R ∈ Rows, weight R * rowFullStockRemainder X Z Y n R| ≤
      |∑ R ∈ Rows, weight R * rowStockRemainder X Z Y n R| +
        |∑ R ∈ Rows, weight R * centerCorrection X Z Y n R| := by
  simp_rw [rowFullStockRemainder_eq, mul_sub]
  rw [sum_sub_distrib]
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
    (∑ R ∈ Rows, weight R * rowStockRemainder X Z Y n R) 0
    (∑ R ∈ Rows, weight R * centerCorrection X Z Y n R)

private theorem large_prime_divisor_count {X Z h : ℕ} {γ : ℝ} (hX : 1 < X) (hγ : 0 < γ)
    (hZ : (X : ℝ) ^ γ ≤ Z) (hh : 0 < h) (hhX : h ≤ X) :
    ((h.primeFactors.filter (Z ≤ ·)).card : ℝ) ≤ 1 / γ := by
  let P := h.primeFactors.filter (Z ≤ ·)
  have hProd : Z ^ P.card ≤ h := by
    have h₁ : Z ^ P.card ≤ ∏ p ∈ P, p := by
      rw [← prod_const]
      exact prod_le_prod (fun p hp => (mem_filter.mp hp).2)
    have hd : (∏ p ∈ P, p) ∣ h :=
      (prod_dvd_prod_of_subset _ _ id (filter_subset (Z ≤ ·) h.primeFactors)).trans
        (Nat.prod_primeFactors_dvd h)
    exact h₁.trans (Nat.le_of_dvd hh hd)
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast hX
  have hGold : ((X : ℝ) ^ γ) ^ P.card ≤ (X : ℝ) ^ (1 : ℝ) := by
    have hx := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg X) γ) hZ P.card
    rw [Real.rpow_one]
    exact hx.trans (by exact_mod_cast hProd.trans hhX)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)] at hGold
  have hK := (Real.rpow_le_rpow_left_iff hX₁).mp hGold
  exact (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hK)

theorem stockDefect_le_cutoff {X Z Y h : ℕ} {γ : ℝ} (hX : 480 ≤ X) (hγ : 0 < γ)
    (hZ : (X : ℝ) ^ γ ≤ Z) (hh : 0 < h) (hhX : h ≤ X)
    (hHigh : ∀ p ∈ highPrimes Y X, p.Coprime h) :
    stockDefect X Z Y h ≤ (1 / γ) * ((X : ℝ) / Z) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hZpos : 0 < (Z : ℝ) := (Real.rpow_pos_of_pos hXpos γ).trans_le hZ
  have hZn : 0 < Z := by exact_mod_cast hZpos
  have hFloor : ((X / Z : ℕ) : ℝ) ≤ (X : ℝ) / Z :=
    (le_div_iff₀ hZpos).mpr (by exact_mod_cast Nat.div_mul_le_self X Z)
  exact (stockDefect_le_low_divisors hX hZn hh hHigh).trans
    (mul_le_mul (large_prime_divisor_count (by omega) hγ hZ hh hhX) hFloor
      (Nat.cast_nonneg _) (one_div_nonneg.mpr hγ.le))

private theorem row_modulus_pos {w : ℕ} {R : SieveRow} (hR : rowSupported w R) :
    0 < rowModulus R :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Finset.prod_pos (fun p hp => (hR.1 p hp).1.pos)))
    (Finset.prod_pos (fun p hp => (hR.2 p hp).1.pos))

open private Chen39TripleBVCompression.small_row_recovered from Chen39TripleBVCompression

/-- Summation over arbitrary signed CRT weights, using just the actual Euler second moment. -/
theorem signed_full_center_change_le {X Z Y n w : ℕ} {γ : ℝ}
    (hX : 480 ≤ X) (hγ : 0 < γ) (hZ : (X : ℝ) ^ γ ≤ Z)
    (Rows : Finset SieveRow) (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hMod : ∀ R ∈ Rows, rowModulus R ≤ X)
    (hHigh : ∀ h ∈ Rows.image rowModulus, ∀ p ∈ highPrimes Y X, p.Coprime h)
    (weight : SieveRow → ℝ) (hWeight : ∀ R ∈ Rows, |weight R| ≤ 1) :
    |∑ R ∈ Rows, weight R * centerCorrection X Z Y n R| ≤
      ((1 / γ) * ((X : ℝ) / Z)) * actualSecondMoment Rows w := by
  unfold actualSecondMoment
  rw [← row_sum_consolidated Rows hRows, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R hR => ?_)
  let h := rowModulus R
  have hA : 0 ≤ stockDefect X Z Y h := stockDefect_nonneg _ _ _ _
  have hb := stockDefect_le_cutoff hX hγ hZ (row_modulus_pos (hRows R hR)) (hMod R hR)
    (hHigh h (mem_image_of_mem rowModulus hR))
  have hφ : 0 ≤ (h.totient : ℝ) := Nat.cast_nonneg _
  have hp : ((rowResidues n R).card : ℝ) ≤ (25 : ℝ) ^ smallFactorCount w h := by
    have hD : smallFactorCount w h = R.1.card :=
      congrArg Finset.card (Chen39TripleBVCompression.small_row_recovered (hRows R hR))
    rw [hD]
    exact (show ((rowResidues n R).card : ℝ) ≤ (5 : ℝ) ^ R.1.card by
      exact_mod_cast rowResidues_card_le (n := n) (hRows R hR)).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have hNonneg : 0 ≤ stockDefect X Z Y h / (h.totient : ℝ) := div_nonneg hA hφ
  have hCard : 0 ≤ ((rowResidues n R).card : ℝ) := Nat.cast_nonneg _
  dsimp only [centerCorrection]
  rw [abs_mul, abs_mul, abs_of_nonneg hCard, abs_of_nonneg hNonneg]
  calc
    _ ≤ ((rowResidues n R).card : ℝ) * (stockDefect X Z Y h / (h.totient : ℝ)) := by
      simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hWeight R hR)
        (mul_nonneg hCard hNonneg)
    _ ≤ (25 : ℝ) ^ smallFactorCount w h * (((1 / γ) * ((X : ℝ) / Z)) / (h.totient : ℝ)) :=
      mul_le_mul hp (div_le_div_of_nonneg_right hb hφ) hNonneg (by positivity)
    _ = _ := by ring

private theorem row_primes_le_modulus {w : ℕ} {R : SieveRow} (hR : rowSupported w R)
    {p : ℕ} (hp : p ∈ R.1 ∪ R.2) : p ≤ rowModulus R := by
  apply Nat.le_of_dvd (row_modulus_pos hR)
  rcases mem_union.mp hp with hp | hp
  · exact (dvd_prod_of_mem id hp).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  · exact (dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)

/-- Uniform little-o of `X / log(X)^6` for replacing the center in all signed reverse rows. -/
theorem signed_full_center_change_small (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Z Y n w : ℕ, (X : ℝ) ^ γ ≤ Z →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, rowModulus R ≤ X) →
      (∀ h ∈ Rows.image rowModulus, ∀ p ∈ highPrimes Y X, p.Coprime h) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * centerCorrection X Z Y n R| ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  obtain ⟨C, hC, hMoment⟩ := actual_secondMoment_eventually
  have hConst : 0 < ε * γ / C := by positivity
  have hSmall := (isLittleO_log_rpow_rpow_atTop (31 : ℝ) hγ).bound hConst
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hMoment, hNat.eventually hSmall, eventually_ge_atTop (480 : ℕ)] with X hM hlog hX
  intro Z Y n w hZ Rows hRows hMod hHigh weight hWeight
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hZpos : 0 < (Z : ℝ) := (Real.rpow_pos_of_pos hXpos γ).trans_le hZ
  let L := Real.log (X : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLogZ : L ^ (31 : ℝ) ≤ (ε * γ / C) * Z := by
    have hLog : L ^ (31 : ℝ) ≤ (ε * γ / C) * (X : ℝ) ^ γ := by
      simpa only [L, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hXpos.le γ),
        abs_of_nonneg (Real.rpow_nonneg hL.le (31 : ℝ))] using hlog
    exact hLog.trans (mul_le_mul_of_nonneg_left hZ hConst.le)
  have hLogProd : C * (L ^ (25 : ℝ) * L ^ (6 : ℝ)) ≤ ε * γ * Z := by
    rw [← Real.rpow_add hL, show (25 : ℝ) + 6 = 31 by norm_num]
    calc
      _ ≤ C * ((ε * γ / C) * Z) := mul_le_mul_of_nonneg_left hLogZ hC.le
      _ = _ := by field_simp [hC.ne']
  refine (signed_full_center_change_le hX hγ hZ Rows hRows hMod hHigh weight hWeight).trans ?_
  calc
    _ ≤ ((1 / γ) * ((X : ℝ) / Z)) * (C * L ^ (25 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hM w Rows hRows (fun R hR p hp => (row_primes_le_modulus (hRows R hR) hp).trans (hMod R hR))
    _ ≤ _ := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hL (6 : ℝ))).mpr
      change ((1 / γ) * ((X : ℝ) / Z)) * (C * L ^ (25 : ℝ)) * L ^ (6 : ℝ) ≤ ε * X
      calc
        _ = ((X : ℝ) / (γ * Z)) * (C * (L ^ (25 : ℝ) * L ^ (6 : ℝ))) := by ring
        _ ≤ ((X : ℝ) / (γ * Z)) * (ε * γ * Z) :=
          mul_le_mul_of_nonneg_left hLogProd (by positivity)
        _ = _ := by field_simp [hγ.ne', hZpos.ne']

#print axioms switchStockWeight_eq_multiplicity
#print axioms stockDefect_le_low_divisors
#print axioms rowFullStockRemainder_eq
#print axioms signed_full_row_remainder_le
#print axioms stockDefect_le_cutoff
#print axioms signed_full_center_change_le
#print axioms signed_full_center_change_small

end Chen39TripleBVStockChange
