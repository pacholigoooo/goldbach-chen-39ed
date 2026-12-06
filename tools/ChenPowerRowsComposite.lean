import ChenPowerRows

/-!
# Genuine Chen representations with a prescribed composite right shift

An admissible row can be refined so that the same genuine right summand has a
specified proper divisor at shift six. The old residues are preserved.
-/

namespace ChenPowerRowsComposite

open ChenPowerRows ChenSquareSample Finset Filter
open scoped Classical Topology

private theorem coprime_congr {m a b : ℕ} (hab : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hab.gcd_eq]

private theorem coprime_of_dvd_add {r a b : ℕ} (hAdd : r ∣ a + b) (hb : b.Coprime r) :
    a.Coprime r := by
  have ha := Nat.gcd_dvd_left a r
  have hr := Nat.gcd_dvd_right a r
  have hab := (Nat.dvd_add_right ha).mp (hr.trans hAdd)
  exact Nat.dvd_one.mp (hb.gcd_eq_one ▸ Nat.dvd_gcd hab hr)

theorem refine_row_forced_divisor {d n a b r : ℕ} (hd : 0 < d) (hr : 7 ≤ r)
    (hdr : d.Coprime r) (h6 : (6 : ℕ).Coprime r) (h4 : (4 : ℕ).Coprime r)
    (hn6 : (n + 6).Coprime r) (hn8 : (n + 8).Coprime r)
    (hRow : admissible d n a b) :
    ∃ A B : ℕ, admissible (d * r ^ 2) n A B ∧ A % d = a ∧ B % d = b ∧
      ∀ p q : ℕ, p % (d * r ^ 2) = A → q % (d * r ^ 2) = B →
        p % d = a ∧ q % d = b ∧ r ∣ q + 6 ∧ r < q + 6 := by
  obtain ⟨ha, hb, hRowC, hRowSum⟩ := hRow
  let R := r ^ 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hrR : r ∣ R := by dsimp only [R]; exact dvd_pow_self r (by decide)
  have hdrR : d.Coprime R := hdr.pow_right 2
  let b₂ := 2 * r - 6
  let a₂ := n + R - b₂
  let A := Nat.chineseRemainder hdrR a a₂
  let B := Nat.chineseRemainder hdrR b b₂
  have hb₂ : b₂ < R := by
    have hr' : 2 * r < r ^ 2 := by
      simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right (show 2 < r by omega) (show 0 < r by omega)
    exact (Nat.sub_le _ _).trans_lt hr'
  have hb₂six : b₂ + 6 = 2 * r := by dsimp only [b₂]; omega
  have hab₂ : a₂ + b₂ = n + R := Nat.sub_add_cancel (by omega)
  have hSum₁ : (A : ℕ) + B ≡ n [MOD d] :=
    (A.prop.1.add B.prop.1).trans (show n ≡ a + b [MOD d] from hRowSum).symm
  have hSum₂ : (A : ℕ) + B ≡ n [MOD R] := by
    apply (A.prop.2.add B.prop.2).trans
    rw [hab₂]
    exact Nat.add_mod_right n R
  have hSum := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mp ⟨hSum₁, hSum₂⟩
  have hB6R : (B : ℕ) + 6 ≡ 0 [MOD r] := by
    apply ((B.prop.2.of_dvd hrR).add_right 6).trans
    rw [hb₂six]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r 2)
  have hAr : (A : ℕ) ≡ n + 6 [MOD r] := by
    calc
      (A : ℕ) ≡ (A : ℕ) + ((B : ℕ) + 6) [MOD r] := by
        simpa only [add_zero] using (hB6R.symm.add_left (A : ℕ))
      _ ≡ n + 6 [MOD r] := by
        rw [← add_assoc]
        exact (hSum₂.of_dvd hrR).add_right 6
  have hA₁ : (A : ℕ) % d = a := Eq.trans A.prop.1 (Nat.mod_eq_of_lt ha)
  have hB₁ : (B : ℕ) % d = b := Eq.trans B.prop.1 (Nat.mod_eq_of_lt hb)
  have hC₁ : Nat.Coprime ((A : ℕ) * (A + 2) * B * (B + 2)) d :=
    (coprime_congr (((A.prop.1.mul (A.prop.1.add_right 2)).mul B.prop.1).mul
      (B.prop.1.add_right 2))).2 hRowC
  have hC₂ : Nat.Coprime ((A : ℕ) * (A + 2) * B * (B + 2)) R := by
    have hBr := Nat.modEq_zero_iff_dvd.mp hB6R
    have hB₄ : r ∣ ((B : ℕ) + 2) + 4 := by simpa only [add_assoc] using hBr
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(coprime_congr hAr).2 hn6,
      (coprime_congr (hAr.add_right 2)).2 (by simpa only [add_assoc] using hn8)⟩,
      coprime_of_dvd_add hBr h6⟩, coprime_of_dvd_add hB₄ h4⟩
  refine ⟨A, B, ⟨Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne',
    Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne',
    Nat.coprime_mul_iff_right.mpr ⟨hC₁, hC₂⟩, hSum.symm⟩, hA₁, hB₁, ?_⟩
  intro p q hp hq
  have hpm : p ≡ (A : ℕ) [MOD d * R] :=
    hp.trans (Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne')).symm
  have hqm : q ≡ (B : ℕ) [MOD d * R] :=
    hq.trans (Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne')).symm
  obtain ⟨hpd, _⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mpr hpm
  obtain ⟨hqd, hqR⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mpr hqm
  have hValid : q % R = b₂ := Eq.trans (hqR.trans B.prop.2) (Nat.mod_eq_of_lt hb₂)
  have hq6 : q + 6 ≡ 0 [MOD r] := ((hqR.of_dvd hrR).add_right 6).trans hB6R
  have hqBig : b₂ ≤ q := hValid ▸ Nat.mod_le _ _
  exact ⟨Eq.trans hpd hA₁, Eq.trans hqd hB₁, Nat.modEq_zero_iff_dvd.mp hq6, by omega⟩

/-- A hit in the refined row is a genuine old-row representation whose right
    shift by six is composite and contains the prescribed divisor. -/
theorem exists_forced_composite {X d n a b r : ℕ} (hd : 0 < d) (hr : 7 ≤ r)
    (hdr : d.Coprime r) (h6 : (6 : ℕ).Coprime r) (h4 : (4 : ℕ).Coprime r)
    (hn6 : (n + 6).Coprime r) (hn8 : (n + 8).Coprime r)
    (hWin : n ∈ window X) (hGood : n ∉ badTargets X (d * r ^ 2))
    (hRow : admissible d n a b) :
    ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b ∧
      r ∣ q + 6 ∧ r < q + 6 ∧ ¬ (q + 6).Prime := by
  obtain ⟨A, B, hAB, _, _, hBack⟩ := refine_row_forced_divisor hd hr hdr h6 h4 hn6 hn8 hRow
  obtain ⟨p, q, hp, hq, hSum, hpAB, hqAB⟩ := represents_of_not_mem_badTargets hWin hGood hAB
  obtain ⟨hpOld, hqOld, hDiv, hLt⟩ := hBack p q hpAB hqAB
  exact ⟨p, q, hp, hq, hSum, hpOld, hqOld, hDiv, hLt, Nat.not_prime_of_dvd_of_lt hDiv (by omega) hLt⟩

private def multiplesOnWindow (X r s : ℕ) : Finset ℕ :=
  (window X).filter (fun n => r ∣ n + s)

private theorem card_multiplesOnWindow (X r s : ℕ) (hs : s ≤ 8) :
    (multiplesOnWindow X r s).card ≤ (2 * X + 8) / r + 1 := by
  rw [← card_range ((2 * X + 8) / r + 1)]
  apply card_le_card_of_injOn (fun n => (n + s) / r)
  · intro n hn
    have hWin := (mem_filter.mp hn).1
    have hHi := (mem_Icc.mp (mem_filter.mp hWin).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro n hn n' hn' he
    have hEq := congrArg (fun m : ℕ => m * r) he
    change (n + s) / r * r = (n' + s) / r * r at hEq
    rw [Nat.div_mul_cancel (mem_filter.mp hn).2, Nat.div_mul_cancel (mem_filter.mp hn').2] at hEq
    omega

private theorem eventually_rpow_large {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X : ℝ) ^ α :=
  ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C

private theorem power_modulus_fits {X d r : ℕ} {ρ θ : ℝ} (hx : 0 < (X : ℝ))
    (hd : (d : ℝ) ≤ (X : ℝ) ^ ρ) (hr : (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ))
    (hGap : 4 ≤ (X : ℝ) ^ (θ - 5 * ρ)) :
    (↑(d * r ^ 2) : ℝ) ≤ (X : ℝ) ^ θ := by
  push_cast
  calc
    _ ≤ (X : ℝ) ^ ρ * (2 * (X : ℝ) ^ (2 * ρ)) ^ (2 : ℕ) := by
      gcongr
    _ = 4 * (X : ℝ) ^ (5 * ρ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc
        _ = 4 * ((X : ℝ) ^ ρ * (X : ℝ) ^ (2 * ρ * (2 : ℕ))) := by norm_num; ring
        _ = _ := by rw [← Real.rpow_add hx]; congr 2; push_cast; ring
    _ ≤ (X : ℝ) ^ (θ - 5 * ρ) * (X : ℝ) ^ (5 * ρ) :=
      mul_le_mul_of_nonneg_right hGap (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem fraction_le_power {x y ρ : ℝ} (hx : 0 < x) (hx1 : 1 ≤ x)
    (hρ : 0 ≤ ρ) (hy : x ^ (2 * ρ) ≤ y) :
    x / y ≤ x ^ (1 - ρ) := by
  have hY : 0 < y := (Real.rpow_pos_of_pos hx _).trans_le hy
  apply (div_le_iff₀ hY).2
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ x ^ (1 + ρ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = x ^ (1 - ρ) * x ^ (2 * ρ) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

private theorem card_multiples_power {X r s : ℕ} {ρ : ℝ} (hX : 8 ≤ X) (hs : s ≤ 8)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hr : (X : ℝ) ^ (2 * ρ) ≤ r) :
    ((multiplesOnWindow X r s).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - ρ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hrPos : 0 < (r : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hr
  have hU' : 2 * X + 8 ≤ 3 * X := by omega
  have hU : ((2 * X + 8 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
    have hUC : (((2 * X + 8 : ℕ) : ℝ)) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hU'
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hUC
  have hDiv : (X : ℝ) / (r : ℝ) ≤ (X : ℝ) ^ (1 - ρ) := fraction_le_power hx hx1 hρ.le hr
  have hOne : 1 ≤ (X : ℝ) ^ (1 - ρ) := Real.one_le_rpow hx1 (by linarith)
  have hCardNat := card_multiplesOnWindow X r s hs
  have hCardR : ((multiplesOnWindow X r s).card : ℝ) ≤ ((↑((2 * X + 8) / r + 1 : ℕ)) : ℝ) :=
    Nat.cast_le.mpr hCardNat
  have hCastDiv : ((↑((2 * X + 8) / r : ℕ)) : ℝ) ≤ ((2 * X + 8 : ℕ) : ℝ) / (r : ℝ) :=
    Nat.cast_div_le
  calc
    _ ≤ (↑((2 * X + 8) / r : ℕ) : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hCardR
    _ ≤ ((2 * X + 8 : ℕ) : ℝ) / r + 1 := add_le_add hCastDiv le_rfl
    _ ≤ 3 * (X : ℝ) / r + 1 := add_le_add (div_le_div_of_nonneg_right hU hrPos.le) le_rfl
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith only [hDiv, hOne]

set_option maxHeartbeats 600000 in
/-- For almost every target in the actual window, every admissible row up to a
    fixed positive power of the scale admits a genuinely represented right
    summand whose shift by six has a specified growing proper prime divisor. -/
theorem eventually_forced_composite_in_every_row :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ (X : ℝ) ^ (2 * ρ) < (r : ℝ) ∧
        (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ) ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ 12 * (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ window X, n ∉ E →
            ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ ρ → ∀ a b : ℕ,
              admissible d n a b →
                ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b ∧
                  r ∣ q + 6 ∧ r < q + 6 ∧ ¬ (q + 6).Prime := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hShared⟩ := eventually_shared_bad_targets_power
  let ρ := min (θ / 8) (δ / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρθ : ρ ≤ θ / 8 := min_le_left _ _
  have hρδ : ρ ≤ δ / 4 := min_le_right _ _
  have hρ₁ : ρ < 1 := by linarith
  have hGap : 0 < θ - 5 * ρ := by linarith
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  filter_upwards [hShared, eventually_ge_atTop (8 : ℕ), eventually_rpow_large (by positivity : 0 < 2 * ρ) 7,
    eventually_rpow_large hGap 4] with X hSharedX hX hR hFit
  obtain ⟨B, hB, hRows⟩ := hSharedX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  let H := ⌊(X : ℝ) ^ (2 * ρ)⌋₊
  have hH : 1 ≤ H := Nat.le_floor (show (1 : ℝ) ≤ (X : ℝ) ^ (2 * ρ) by linarith)
  obtain ⟨r, hr, hHr, hrH⟩ := Nat.bertrand H (by omega)
  have hCastR : (H : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hHr)
  have hRp : (X : ℝ) ^ (2 * ρ) < r := by
    exact (Nat.lt_floor_add_one ((X : ℝ) ^ (2 * ρ))).trans_le hCastR
  have hRup : (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ) := by
    have hrH' : (r : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hrH
    exact hrH'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have hr₇ : 7 ≤ r := by
    exact_mod_cast hR.trans hRp.le
  let E := B ∪ (multiplesOnWindow X r 6 ∪ multiplesOnWindow X r 8)
  refine ⟨r, hr, hr₇, hRp, hRup, E, ?_, ?_⟩
  · have hNat : E.card ≤ B.card + (multiplesOnWindow X r 6).card + (multiplesOnWindow X r 8).card := calc
      _ ≤ B.card + (multiplesOnWindow X r 6 ∪ multiplesOnWindow X r 8).card := card_union_le _ _
      _ ≤ _ := by
        have h := card_union_le (multiplesOnWindow X r 6) (multiplesOnWindow X r 8)
        omega
    have hE : (E.card : ℝ) ≤ (B.card : ℝ) + (multiplesOnWindow X r 6).card +
        (multiplesOnWindow X r 8).card := by exact_mod_cast hNat
    have hB' := hB.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (show 1 - δ ≤ 1 - ρ by linarith)) (by norm_num))
    have h6 := card_multiples_power (s := 6) hX (by decide) hρ hρ₁.le hRp.le
    have h8 := card_multiples_power (s := 8) hX (by decide) hρ hρ₁.le hRp.le
    linarith only [hE, hB', h6, h8]
  · intro n hn hNo d hd hdX a b hRow
    have hdR : (d : ℝ) < r :=
      (hdX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))).trans_lt hRp
    have hN6 : ¬ r ∣ n + 6 := fun hn₆ =>
      hNo (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn, hn₆⟩)))
    have hN8 : ¬ r ∣ n + 8 := fun hn₈ =>
      hNo (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn, hn₈⟩)))
    have hC (j : ℕ) (hj : 0 < j) (hjr : j < r) : j.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hjr) (Nat.le_of_dvd hj h)).symm
    have hDN : 1 ≤ d * r ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hGood : n ∉ badTargets X (d * r ^ 2) := fun h =>
      hNo (mem_union_left _ (hRows _ hDN (power_modulus_fits hx hdX hRup hFit) h))
    exact exists_forced_composite hd hr₇ (hC d hd (by exact_mod_cast hdR))
      (hC 6 (by decide) (by omega)) (hC 4 (by decide) (by omega))
      (hr.coprime_iff_not_dvd.mpr hN6).symm (hr.coprime_iff_not_dvd.mpr hN8).symm hn hGood hRow

#print axioms refine_row_forced_divisor
#print axioms exists_forced_composite
#print axioms eventually_forced_composite_in_every_row

end ChenPowerRowsComposite
