import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! An explicit prime-power error for a shifted correlation on a finite window. -/

namespace Chen39GapSixCorrelationAudit

open Finset
open scoped Classical
noncomputable section

local notation "Λ" => ArithmeticFunction.vonMangoldt

def shiftedMass (S : Finset ℕ) (h : ℕ) : ℝ :=
  ∑ q ∈ S, Λ q * Λ (q + h)

def primePairs (S : Finset ℕ) (h : ℕ) : Finset ℕ :=
  S.filter fun q => q.Prime ∧ (q + h).Prime

private theorem sum_nonprime_le {S : Finset ℕ} {V : ℕ} (hS : S ⊆ Ioc 0 V) :
    (∑ t ∈ S.filter (fun t => ¬ t.Prime), Λ t) ≤ Chebyshev.psi V - Chebyshev.theta V := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem shifted_mass_le_prime_pairs_add_nonprimes {S : Finset ℕ} {U h : ℕ}
    (hS : S ⊆ Ioc 0 U) :
    shiftedMass S h ≤ (primePairs S h).card * Real.log ((U + h : ℕ) : ℝ) ^ 2 +
      Real.log ((U + h : ℕ) : ℝ) * ((∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n) +
        ∑ n ∈ S.filter (fun n => ¬ (n + h).Prime), Λ (n + h)) := by
  let V := U + h
  let K := Real.log (V : ℝ)
  let w := fun n : ℕ => Λ n * Λ (n + h)
  let P := fun n : ℕ => n.Prime ∧ (n + h).Prime
  let c₁ := fun n : ℕ => if ¬ n.Prime then Λ n else 0
  let c₂ := fun n : ℕ => if ¬ (n + h).Prime then Λ (n + h) else 0
  have hK : 0 ≤ K := Real.log_natCast_nonneg V
  have hLog {n : ℕ} (hn₀ : 0 < n) (hnV : n ≤ V) : Λ n ≤ K :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hn₀) (Nat.cast_le.mpr hnV))
  have hPoint (n : ℕ) (hn : n ∈ S) : Λ n ≤ K ∧ Λ (n + h) ≤ K := by
    obtain ⟨h₀, h₁⟩ := mem_Ioc.mp (hS hn)
    exact ⟨hLog h₀ (by dsimp [V]; omega), hLog (by omega) (Nat.add_le_add_right h₁ h)⟩
  have hGood : (∑ n ∈ S.filter P, w n) ≤ (primePairs S h).card * K ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ S.filter P, K ^ 2 := by
        apply sum_le_sum
        intro n hn
        have h := hPoint n (mem_filter.mp hn).1
        simpa only [w, pow_two] using mul_le_mul h.1 h.2
          ArithmeticFunction.vonMangoldt_nonneg hK
      _ = _ := by simp only [sum_const, nsmul_eq_mul, primePairs, P]
  have hNonneg₁ (n : ℕ) : 0 ≤ c₁ n := by
    dsimp [c₁]
    split <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have hNonneg₂ (n : ℕ) : 0 ≤ c₂ n := by
    dsimp [c₂]
    split <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  have hError : (∑ n ∈ S.filter (fun n => ¬ P n), w n) ≤
      K * ((∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n) +
        ∑ n ∈ S.filter (fun n => ¬ (n + h).Prime), Λ (n + h)) := by
    calc
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ P n), K * (c₁ n + c₂ n) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn, hnP⟩ := mem_filter.mp hn
        obtain ⟨h₁, h₂⟩ := hPoint n hn
        by_cases hp : n.Prime
        · have hq : ¬ (n + h).Prime := fun hq => hnP ⟨hp, hq⟩
          simpa [w, c₁, c₂, hp, hq] using
            mul_le_mul_of_nonneg_right h₁ (ArithmeticFunction.vonMangoldt_nonneg (n := n + h))
        · calc
            _ ≤ K * Λ n := by
              simpa [w, mul_comm] using
                mul_le_mul_of_nonneg_left h₂ (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            _ ≤ _ := by
              have hb : Λ n ≤ Λ n + c₂ n := le_add_of_nonneg_right (hNonneg₂ n)
              exact mul_le_mul_of_nonneg_left (by simpa only [c₁, ite_eq_left hp] using hb) hK
      _ ≤ ∑ n ∈ S, K * (c₁ n + c₂ n) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun n _ _ => mul_nonneg hK (add_nonneg (hNonneg₁ n) (hNonneg₂ n)))
      _ = _ := by
        rw [← mul_sum, sum_add_distrib]
        simp only [c₁, c₂, sum_filter]
  calc
    shiftedMass S h = (∑ n ∈ S.filter P, w n) + ∑ n ∈ S.filter (fun n => ¬ P n), w n :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := add_le_add hGood hError

theorem shifted_mass_le_prime_pairs_add_error {S : Finset ℕ} {U h : ℕ}
    (hS : S ⊆ Ioc 0 U) (hV : 1 ≤ U + h) :
    shiftedMass S h ≤ (primePairs S h).card * Real.log ((U + h : ℕ) : ℝ) ^ 2 +
      4 * Real.sqrt ((U + h : ℕ) : ℝ) * Real.log ((U + h : ℕ) : ℝ) ^ 2 := by
  let V := U + h
  let K := Real.log (V : ℝ)
  have hK : 0 ≤ K := Real.log_natCast_nonneg V
  have hS' : S ⊆ Ioc 0 V := hS.trans (Ioc_subset_Ioc_right (by dsimp [V]; omega))
  have hShift : (∑ n ∈ S.filter (fun n => ¬ (n + h).Prime), Λ (n + h)) ≤
      Chebyshev.psi V - Chebyshev.theta V := by
    rw [← sum_image (f := fun n => Λ n) (g := fun n => n + h)
      (fun _ _ _ _ hab => Nat.add_right_cancel hab)]
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨hnS, hnP⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hnU⟩ := mem_Ioc.mp (hS hnS)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.add_le_add_right hnU h⟩, hnP⟩
  have hPower : Chebyshev.psi V - Chebyshev.theta V ≤ 2 * Real.sqrt V * K :=
    Chebyshev.psi_sub_theta_le (by exact_mod_cast hV)
  have hTail : K * ((∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n) +
        ∑ n ∈ S.filter (fun n => ¬ (n + h).Prime), Λ (n + h)) ≤ 4 * Real.sqrt V * K ^ 2 := by
    calc
      _ ≤ K * ((2 * Real.sqrt V * K) + (2 * Real.sqrt V * K)) :=
        mul_le_mul_of_nonneg_left (add_le_add ((sum_nonprime_le hS').trans hPower) (hShift.trans hPower)) hK
      _ = _ := by ring
  exact (shifted_mass_le_prime_pairs_add_nonprimes (h := h) hS).trans
    (add_le_add le_rfl hTail)

/-- A sufficient lower-bound target involving the two prime variables alone.
It allows an arbitrary subset of the physical interval, including a wheel class. -/
theorem exists_gap_six_of_mangoldt_mass {X : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioc (5 * X / 6) (7 * X / 8))
    (hMass :
      4 * Real.sqrt ((7 * X / 8 + 6 : ℕ) : ℝ) * Real.log ((7 * X / 8 + 6 : ℕ) : ℝ) ^ 2 <
        shiftedMass S 6) :
    ∃ q ∈ S, q.Prime ∧ (q + 6).Prime := by
  have hU : S ⊆ Ioc 0 (7 * X / 8) := hS.trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hUpper := shifted_mass_le_prime_pairs_add_error (h := 6) hU (by omega)
  by_contra hNone
  have hEmpty : primePairs S 6 = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun q hq hTest => hNone ⟨q, hq, hTest⟩
  rw [hEmpty, card_empty, Nat.cast_zero, zero_mul, zero_add] at hUpper
  exact (not_lt_of_ge hUpper) hMass

/-- The four reduced right rows used in the original-window construction. -/
def gapSixWheel (q : ℕ) : Prop :=
  q % 1050 = 11 ∨ q % 1050 = 311 ∨ q % 1050 = 347 ∨ q % 1050 = 647

private def wheelPowerResidues (t : ℕ) : Prop :=
  t % 3 = 2 ∧ (t % 7 = 2 ∨ t % 7 = 3 ∨ t % 7 = 4) ∧
    (t % 25 = 3 ∨ t % 25 = 11 ∨ t % 25 = 17 ∨ t % 25 = 22)

private theorem both_wheel_power_residues {q : ℕ} (hq : gapSixWheel q) :
    wheelPowerResidues q ∧ wheelPowerResidues (q + 6) := by
  rcases hq with h | h | h | h <;> constructor <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem square_mod_three (p : ℕ) : (p ^ 2) % 3 ≠ 2 := by
  rw [Nat.pow_mod]
  exact (show ∀ a : Fin 3, a.val ^ 2 % 3 ≠ 2 by decide) ⟨p % 3, Nat.mod_lt p (by decide)⟩

private theorem cube_mod_seven (p : ℕ) :
    ¬ ((p ^ 3) % 7 = 2 ∨ (p ^ 3) % 7 = 3 ∨ (p ^ 3) % 7 = 4) := by
  simp only [Nat.pow_mod p 3 7]
  exact (show ∀ a : Fin 7, ¬ (a.val ^ 3 % 7 = 2 ∨ a.val ^ 3 % 7 = 3 ∨ a.val ^ 3 % 7 = 4)
    by decide) ⟨p % 7, Nat.mod_lt p (by decide)⟩

private theorem fifth_mod_twenty_five (p : ℕ) :
    ¬ ((p ^ 5) % 25 = 3 ∨ (p ^ 5) % 25 = 11 ∨ (p ^ 5) % 25 = 17 ∨ (p ^ 5) % 25 = 22) := by
  simp only [Nat.pow_mod p 5 25]
  exact (show ∀ a : Fin 25, ¬ (a.val ^ 5 % 25 = 3 ∨ a.val ^ 5 % 25 = 11 ∨
      a.val ^ 5 % 25 = 17 ∨ a.val ^ 5 % 25 = 22) by decide) ⟨p % 25, Nat.mod_lt p (by decide)⟩

private theorem wheel_exponent_ge_seven {t p k : ℕ} (hRes : wheelPowerResidues t)
    (hNot : ¬ t.Prime) (hp : p.Prime) (hk : 0 < k) (he : p ^ k = t) : 7 ≤ k := by
  have hsquare (b : ℕ) (hb : b ^ 2 = t) : False :=
    square_mod_three b (hb.symm ▸ hRes.1)
  by_contra! hSmall
  interval_cases k
  · rw [pow_one] at he
    exact hNot (he ▸ hp)
  · exact hsquare p he
  · exact cube_mod_seven p (he.symm ▸ hRes.2.1)
  · apply hsquare (p ^ 2)
    rwa [← pow_mul]
  · exact fifth_mod_twenty_five p (he.symm ▸ hRes.2.2)
  · apply hsquare (p ^ 3)
    rwa [← pow_mul]

def seventhPowerBase (V : ℕ) : ℕ := ⌊(V : ℝ) ^ (1 / 7 : ℝ)⌋₊

def seventhPowerError (V : ℕ) : ℝ :=
  2 * (seventhPowerBase V : ℝ) * (Nat.log 2 V : ℝ) * Real.log (V : ℝ) ^ 2

private theorem sum_nonprime_le_seventh_power {S : Finset ℕ} {V : ℕ}
    (hUpper : ∀ t ∈ S, t ≤ V) (hRes : ∀ t ∈ S, wheelPowerResidues t) :
    (∑ t ∈ S.filter (fun t => ¬ t.Prime), Λ t) ≤
      (seventhPowerBase V : ℝ) * Nat.log 2 V * Real.log (V : ℝ) := by
  let T := (S.filter (fun t => ¬ t.Prime)).filter (fun t => Λ t ≠ 0)
  let K := (Icc 1 (seventhPowerBase V)) ×ˢ (Icc 1 (Nat.log 2 V))
  have hCover : T ⊆ K.image (fun a : ℕ × ℕ => a.1 ^ a.2) := by
    intro t ht
    obtain ⟨ht, hΛ⟩ := mem_filter.mp ht
    obtain ⟨ht, hNot⟩ := mem_filter.mp ht
    obtain ⟨p, k, hp, hk, he⟩ :=
      (isPrimePow_nat_iff t).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hSeven := wheel_exponent_ge_seven (hRes t ht) hNot hp hk he
    have hPow : p ^ k ≤ V := he ▸ hUpper t ht
    have hBase : p ≤ seventhPowerBase V := by
      unfold seventhPowerBase
      apply Nat.le_floor
      rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (Nat.cast_nonneg V)
        (by norm_num : (0 : ℝ) < 7)).mpr
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (Nat.pow_le_pow_right hp.pos hSeven).trans hPow
    have hLog : k ≤ Nat.log 2 V :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hPow)
    refine mem_image.mpr ⟨(p, k), ?_, he⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos, hBase⟩, mem_Icc.mpr ⟨hk, hLog⟩⟩
  have hCard : T.card ≤ seventhPowerBase V * Nat.log 2 V := by
    calc
      _ ≤ (K.image (fun a : ℕ × ℕ => a.1 ^ a.2)).card := card_le_card hCover
      _ ≤ K.card := card_image_le
      _ = _ := by simp [K, Nat.card_Icc]
  have hEq : (∑ t ∈ T, Λ t) = ∑ t ∈ S.filter (fun t => ¬ t.Prime), Λ t := by
    simp only [T, sum_filter]
    apply sum_congr rfl
    intro t _
    by_cases ht : Λ t = 0 <;> simp [ht]
  rw [← hEq]
  calc
    _ ≤ ∑ _t ∈ T, Real.log (V : ℝ) := by
      apply sum_le_sum
      intro t ht
      have htS := (mem_filter.mp (mem_filter.mp ht).1).1
      have ht0 : 0 < t := by
        by_contra! h
        have he : t = 0 := by omega
        simpa [he] using (mem_filter.mp ht).2
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr ht0) (Nat.cast_le.mpr (hUpper t htS)))
    _ = (T.card : ℝ) * Real.log (V : ℝ) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg V)
      exact_mod_cast hCard

theorem wheel_shifted_mass_le_prime_pairs_add_error {S : Finset ℕ} {U : ℕ}
    (hS : S ⊆ Ioc 0 U) (hWheel : ∀ q ∈ S, gapSixWheel q) :
    shiftedMass S 6 ≤ (primePairs S 6).card * Real.log ((U + 6 : ℕ) : ℝ) ^ 2 +
      seventhPowerError (U + 6) := by
  let V := U + 6
  let K := Real.log (V : ℝ)
  let B := (seventhPowerBase V : ℝ) * Nat.log 2 V * K
  have hA : (∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n) ≤ B :=
    sum_nonprime_le_seventh_power
      (fun n hn => (mem_Ioc.mp (hS hn)).2.trans (by dsimp [V]; omega))
      (fun n hn => (both_wheel_power_residues (hWheel n hn)).1)
  have hB : (∑ n ∈ S.filter (fun n => ¬ (n + 6).Prime), Λ (n + 6)) ≤ B := by
    rw [← sum_image (f := fun n => Λ n) (g := fun n => n + 6)
      (fun _ _ _ _ hab => Nat.add_right_cancel hab)]
    have hSet : (S.filter (fun n => ¬ (n + 6).Prime)).image (fun n => n + 6) =
        (S.image (fun n => n + 6)).filter (fun n => ¬ n.Prime) := by
      ext n
      constructor
      · rintro hn
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
        obtain ⟨hq, hnp⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_image.mpr ⟨q, hq, rfl⟩, hnp⟩
      · intro hn
        obtain ⟨hn, hnp⟩ := mem_filter.mp hn
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
        exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hnp⟩, rfl⟩
    rw [hSet]
    apply sum_nonprime_le_seventh_power
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      exact Nat.add_le_add_right (mem_Ioc.mp (hS hq)).2 6
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
      exact (both_wheel_power_residues (hWheel q hq)).2
  apply (shifted_mass_le_prime_pairs_add_nonprimes (h := 6) hS).trans
  apply add_le_add le_rfl
  calc
    _ ≤ K * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) (Real.log_natCast_nonneg V)
    _ = _ := by dsimp [B, K, V, seventhPowerError]; ring

/-- A local ordinary gap-six pair follows once the shifted mass on one or
more of the original wheel rows exceeds the explicit seventh-power tail. -/
theorem exists_wheel_gap_six_of_mangoldt_mass {X : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Ioc (5 * X / 6) (7 * X / 8)) (hWheel : ∀ q ∈ S, gapSixWheel q)
    (hMass : seventhPowerError (7 * X / 8 + 6) < shiftedMass S 6) :
    ∃ q ∈ S, q.Prime ∧ (q + 6).Prime := by
  have hU : S ⊆ Ioc 0 (7 * X / 8) := hS.trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hUpper := wheel_shifted_mass_le_prime_pairs_add_error hU hWheel
  by_contra hNone
  have hEmpty : primePairs S 6 = ∅ :=
    filter_eq_empty_iff.mpr (fun q hq hTest => hNone ⟨q, hq, hTest⟩)
  rw [hEmpty, card_empty, Nat.cast_zero, zero_mul, zero_add] at hUpper
  exact (not_lt_of_ge hUpper) hMass

#print axioms shifted_mass_le_prime_pairs_add_error
#print axioms wheel_shifted_mass_le_prime_pairs_add_error
#print axioms exists_wheel_gap_six_of_mangoldt_mass
#print axioms exists_gap_six_of_mangoldt_mass

end
end Chen39GapSixCorrelationAudit
