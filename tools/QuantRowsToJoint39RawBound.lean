import QuantRowsToJoint39Moment

/-!
# A divisor bound for the actual Chen Fourier error

Empty Brun blocks contribute zero differences to the envelope. Counting
the occupied blocks by distinct divisors keeps the logarithmic factor in
the raw expression and in the core approximation to first order.
-/

namespace QuantRowsToJoint39RawBound

open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open ChenSquareSample.SieveFourier ChenSquareSample.ChenSieve
open scoped Classical BigOperators

open private ChenSquareSample.BrunCut.block_prime ChenSquareSample.BrunCut.block_disj
  ChenSquareSample.BrunCut.raised_empty ChenSquareSample.RoughModel.tau_pos
  ChenSquareSample.ChenMinor.medium_card ChenSquareSample.ChenMinor.switched_cap
  ChenSquareSample.ChenMinor.logprime_cap ChenSquareSample.ChenMinor.ind_nonneg
  ChenSquareSample.ChenMinor.ind_le_one from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

theorem envelope_le_divisor_square {w n : ℕ} (hw : 2 ≤ w) (hn : 0 < n) (b K : ℕ) :
    envelope w b K n ≤ 3 * (n.divisors.card : ℝ)^2 := by
  let J := univ.filter (fun j : Index w => hits (block w j) n ≠ ∅)
  have hdisj (i : Index w) (_ : i ∈ J) (j : Index w) (_ : j ∈ J) (hij : i ≠ j) :
       Disjoint (hits (block w i) n) (hits (block w j) n) :=
    (ChenSquareSample.BrunCut.block_disj hw hij).mono (filter_subset ..) (filter_subset ..)
  have hsub : J.biUnion (fun j => hits (block w j) n) ⊆ n.divisors := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := mem_biUnion.mp hp
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hpj).2, hn.ne'⟩
  have hc : J.card ≤ n.divisors.card := by
    calc
      J.card = ∑ _j ∈ J, 1 := by simp
      _ ≤ ∑ j ∈ J, (hits (block w j) n).card :=
        sum_le_sum fun j hj => Finset.card_pos.mpr
          (nonempty_iff_ne_empty.mpr (mem_filter.mp hj).2)
      _ = (J.biUnion (fun j => hits (block w j) n)).card := (card_biUnion hdisj).symm
      _ ≤ _ := card_le_card hsub
  let a : ℝ := n.divisors.card
  let F (j : Index w) := |upper w b K n - weight (raised b K j) n|
  have ha : 1 ≤ a := Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hn)
  have hcap : |upper w b K n| ≤ a := weight_cap hw _ hn
  have hF (j : Index w) : F j ≤ 2 * a :=
    (abs_sub ..).trans ((add_le_add hcap (weight_cap hw (raised b K j) hn)).trans_eq (by ring))
  have hsum : (∑ j ∈ J, F j) = ∑ j, F j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    have he : hits (block w j) n = ∅ := by
      by_contra! h
      exact hj (mem_filter.mpr ⟨mem_univ j, h.ne_empty⟩)
    unfold F
    rw [ChenSquareSample.BrunCut.raised_empty b K j he, sub_self, abs_zero]
  change |upper w b K n| + (∑ j, F j) ≤ 3 * a^2
  rw [← hsum]
  calc
    _ ≤ a + ∑ _j ∈ J, 2 * a := add_le_add hcap (sum_le_sum fun j _ => hF j)
    _ = a + (J.card : ℝ) * (2 * a) := by simp
    _ ≤ a + a * (2 * a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ 2 * a))
    _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ a by linarith only [ha]) (sub_nonneg.mpr ha)]

theorem raw_le_log_divisor_cube {B z w y n : ℕ} (hw : 2 ≤ w) (hn : 0 < n) (hnB : n ≤ B)
    (b K : ℕ) (main sw : Row) (forced : ℕ → Row) :
    |raw B z w y b K main sw forced n| ≤ 8 * Real.log B * divisorMoment 3 n := by
  let a : ℝ := n.divisors.card
  let d : ℝ := (n + 2).divisors.card
  let R := a * d
  let L := Real.log B
  have ha : 1 ≤ a := Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hn)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le ha hd
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hra : a ≤ R := le_mul_of_one_le_right ha₀ hd
  have hrd : d ≤ R := le_mul_of_one_le_left hd₀ ha
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hup : |upper w b K (n + 2)| ≤ R := (weight_cap hw _ (by omega)).trans hrd
  have huq : |upper w b K n| ≤ R := (weight_cap hw _ hn).trans hra
  have hlo : |lower w b K (n + 2)| ≤ 3 * R^2 :=
    ((envelope_bounds w b K (n + 2)).2.trans (envelope_le_divisor_square hw (by omega) b K)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hrd 2) (by norm_num))
  have hm : |mainRow main w b K n| ≤ R * R + (3 * R^2 + R) * R := by
    unfold mainRow
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul hup ((main.cap false w n hn).1.trans hrd) (abs_nonneg _) hR₀)
      (mul_le_mul ((abs_sub ..).trans (add_le_add hlo hup))
        ((main.cap true w n hn).1.trans hrd) (abs_nonneg _) (by positivity))
  have hf₀ (p : ℕ) : |forcedRow (forced p) w b K n| ≤ R * R := by
    rw [forcedRow, abs_mul]
    exact mul_le_mul hup (((forced p).cap true w n hn).1.trans hrd) (abs_nonneg _) hR₀
  have hf : |∑ p ∈ medium z y, ind (p ∣ n + 2) * forcedRow (forced p) w b K n| ≤ R^3 := by
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ p ∈ medium z y, ind (p ∣ n + 2) * (R * R) := by
        apply sum_le_sum
        intro p _
        have hI := ChenSquareSample.ChenMinor.ind_nonneg (p ∣ n + 2)
        rw [abs_mul, abs_of_nonneg hI]
        exact mul_le_mul_of_nonneg_left (hf₀ p) hI
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right
          ((ChenSquareSample.ChenMinor.medium_card z y (n + 2) (by omega)).trans hrd)
          (mul_nonneg hR₀ hR₀)).trans_eq (by ring)
  have hs : |switchRow sw w b K n| ≤ R * R := by
    rw [switchRow, abs_mul]
    exact mul_le_mul huq ((sw.cap true w n hn).2.trans hra) (abs_nonneg _) hR₀
  have hcount : |(switchCount B z y (n + 2) (· < y) : ℝ) / 2 +
      (switchCount B z y (n + 2) (y ≤ ·) : ℝ)| ≤ 2 * R := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [(ChenSquareSample.ChenMinor.switched_cap B z y (n + 2) (· < y)).trans hrd,
      (ChenSquareSample.ChenMinor.switched_cap B z y (n + 2) (y ≤ ·)).trans hrd, hR₀]
  have hdif : |mainRow main w b K n -
      (∑ p ∈ medium z y, ind (p ∣ n + 2) * forcedRow (forced p) w b K n) / 2| ≤ 6 * R^3 := by
    apply (abs_sub ..).trans
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h₀ := add_le_add hm (div_le_div_of_nonneg_right hf (by norm_num : (0 : ℝ) ≤ 2))
    have h₁ : R^2 ≤ R^3 := pow_le_pow_right₀ hR (by decide)
    linarith only [show R * R + (3 * R^2 + R) * R + R^3 / 2 ≤ 6 * R^3 by
      nlinarith only [h₁, pow_nonneg hR₀ 3], h₀]
  have hlog := ChenSquareSample.ChenMinor.logprime_cap hn hnB
  unfold raw
  apply (abs_sub ..).trans
  rw [abs_mul, abs_mul (Real.log B * _), abs_mul (Real.log B), abs_of_nonneg hL]
  calc
    _ ≤ L * (6 * R^3) + (L * (2 * R)) * (R * R) := by
      exact add_le_add (mul_le_mul hlog hdif (abs_nonneg _) hL)
        (mul_le_mul (mul_le_mul_of_nonneg_left hcount hL) hs (abs_nonneg _) (by positivity))
    _ = _ := by unfold L R a d divisorMoment; ring

theorem block_error_divisor_bound {N B Q b : ℕ} {η τ C δ : ℝ}
    (hB : B = 3 * N) (hN : 0 < N) (hw : 2 ≤ smallCut B Q)
    (hC : 0 ≤ C) (hδ : δ ≤ 1) (hScalar : 0 ≤ modelScalar B Q η τ)
    (core : CoreBounds N B Q b η τ C δ) {q : ℕ} (hq : q ∈ Ioc N (2 * N)) :
    |onBlock N (fun n => blockRaw B Q b η τ n - blockCore B Q b η τ n) q| ≤
      ((8 + 149 * C^3) * Real.log B) * divisorMoment 4 q := by
  let a : ℝ := q.divisors.card
  let d : ℝ := (q + 2).divisors.card
  let R := a * d
  let L := Real.log B
  let w := smallCut B Q
  have hq₀ : 0 < q := hN.trans (mem_Ioc.mp hq).1
  have hqB : q ≤ B := by have := (mem_Ioc.mp hq).2; omega
  have ha : 1 ≤ a := Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hq₀)
  have hd : 1 ≤ d := Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega))
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le ha hd
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hE : 0 ≤ pairEnvelope w b Q q := by
    unfold pairEnvelope
    exact mul_nonneg ((abs_nonneg _).trans (envelope_bounds w b Q q).1)
      ((abs_nonneg _).trans (envelope_bounds w b Q (q + 2)).1)
  have hE' : pairEnvelope w b Q q ≤ 9 * R^2 := by
    unfold pairEnvelope
    calc
      _ ≤ (3 * a^2) * (3 * d^2) :=
        mul_le_mul (envelope_le_divisor_square hw hq₀ b Q)
          (envelope_le_divisor_square hw (by omega) b Q)
          ((abs_nonneg _).trans (envelope_bounds w b Q (q + 2)).1) (by positivity)
      _ = _ := by unfold R; ring
  have hTol : tolerance w q δ ≤ 1 := by
    unfold tolerance
    split_ifs
    · exact hδ
    · exact le_rfl
  have hErr : errorWeight w b Q δ q ≤ 9 * R^4 := by
    unfold errorWeight
    calc
      _ ≤ (1 * (9 * R^2)) * divisorMoment 2 q :=
        mul_le_mul_of_nonneg_right (mul_le_mul hTol hE' hE zero_le_one) (by unfold divisorMoment; positivity)
      _ = _ := by unfold divisorMoment R a d; ring
  have hCore : |blockCore B Q b η τ q| ≤ (149 * C^3 * L) * R^4 := by
    let I := ind (Clean w q ∧ Clean w (q + 2))
    have hI₀ : 0 ≤ I := ChenSquareSample.ChenMinor.ind_nonneg _
    have hI₁ : I ≤ 1 := ChenSquareSample.ChenMinor.ind_le_one _
    have hMain : |modelScalar B Q η τ * I| ≤ (5 * C^3) * L := by
      rw [abs_of_nonneg (mul_nonneg hScalar hI₀)]
      have hm : modelScalar B Q η τ ≤ (5 * C^3) * L := by linarith only [core.scalar, hL]
      exact (mul_le_mul_of_nonneg_left hI₁ hScalar).trans (by simpa only [mul_one] using hm)
    have hPower : 1 ≤ R^4 := one_le_pow₀ hR
    calc
      _ = |(blockCore B Q b η τ q - modelScalar B Q η τ * I) + modelScalar B Q η τ * I| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le ..).trans ((add_le_add
        ((core.approx q hq).trans (mul_le_mul_of_nonneg_left hErr (by positivity)))
        (hMain.trans (le_mul_of_one_le_right (by positivity) hPower))).trans_eq (by ring))
  have hRaw : |blockRaw B Q b η τ q| ≤ 8 * L * R^3 := by
    simpa only [blockRaw, divisorMoment, R, a, d, L, mul_pow] using
      raw_le_log_divisor_cube hw hq₀ hqB b Q _ _ _
  rw [onBlock, ite_eq_left hq]
  apply (abs_sub ..).trans
  calc
    _ ≤ 8 * L * R^4 + (149 * C^3 * L) * R^4 := add_le_add
      (hRaw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity)))
      hCore
    _ = _ := by unfold L R a d divisorMoment; ring

#print axioms envelope_le_divisor_square
#print axioms raw_le_log_divisor_cube
#print axioms block_error_divisor_bound

end QuantRowsToJoint39RawBound
