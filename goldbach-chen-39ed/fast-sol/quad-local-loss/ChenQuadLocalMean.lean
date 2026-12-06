import ChenQuadLocalLoss
import ChenQuadBrunOverlap

/-! The mean of the local penalty over a full interval of shifts is bounded.
A squarefree expansion reduces the sixth moment of a divisor Euler product
to a convergent inverse-square Euler product. -/

namespace ChenQuadLocalMean

open Finset
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenQuadBrunOverlap
open scoped Classical

open private ChenQuadLocalLoss.inverse_factors_eq from ChenQuadLocalLoss

set_option maxHeartbeats 800000 in
private theorem divisor_product_mean_le (A : ℝ) (hA : 0 ≤ A) (M : ℕ) :
    (∑ n ∈ range M, ∏ p ∈ (n + 1).primeFactors, (1 + A / (p : ℝ))) ≤
      (M : ℝ) * ∏ p ∈ M.primesLE, (1 + A / (p : ℝ) ^ 2) := by
  let P := M.primesLE
  let denominator (s : Finset ℕ) := ∏ p ∈ s, p
  let weight (s : Finset ℕ) := ∏ p ∈ s, A / (p : ℝ)
  let term (s : Finset ℕ) (n : ℕ) := if denominator s ∣ n + 1 then weight s else 0
  have hWeight (s : Finset ℕ) : 0 ≤ weight s :=
    prod_nonneg fun p _ => div_nonneg hA (Nat.cast_nonneg p)
  have hTerm (s : Finset ℕ) (n : ℕ) : 0 ≤ term s n := by
    unfold term
    split_ifs <;> first | exact hWeight s | exact le_rfl
  have hDivisor (s : Finset ℕ) (hs : s ∈ P.powerset) : 0 < denominator s :=
    prod_pos fun p hp => (Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp)).pos
  have hCount (s : Finset ℕ) (hs : s ∈ P.powerset) :
      (∑ n ∈ range M, term s n) ≤ (M : ℝ) * ∏ p ∈ s, A / (p : ℝ) ^ 2 := by
    have hd : 0 < (denominator s : ℝ) := Nat.cast_pos.mpr (hDivisor s hs)
    calc
      _ = ((M / denominator s : ℕ) : ℝ) * weight s := by
        dsimp only [term]
        rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
      _ ≤ (M : ℝ) / (denominator s : ℝ) * weight s := by
        apply mul_le_mul_of_nonneg_right _ (hWeight s)
        exact (le_div_iff₀ hd).mpr (by exact_mod_cast Nat.div_mul_le_self M (denominator s))
      _ = (M : ℝ) * ∏ p ∈ s, (p : ℝ)⁻¹ * (A / (p : ℝ)) := by
        dsimp only [denominator, weight]
        rw [Nat.cast_prod, div_eq_mul_inv, mul_assoc, ← prod_inv_distrib, ← prod_mul_distrib]
      _ = _ := by
        congr 1
        apply prod_congr rfl
        intro p hp
        have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
          (Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp)).ne_zero
        field_simp [hp₀]
  calc
    _ ≤ ∑ n ∈ range M, ∑ s ∈ P.powerset, term s n := by
      apply sum_le_sum
      intro n hn
      have hSub : (n + 1).primeFactors ⊆ P := fun p hp => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans (by have := mem_range.mp hn; omega),
          Nat.prime_of_mem_primeFactors hp⟩
      rw [prod_one_add]
      calc
        _ = ∑ s ∈ (n + 1).primeFactors.powerset, term s n := by
          apply sum_congr rfl
          intro s hs
          have hd : denominator s ∣ n + 1 :=
            (prod_dvd_prod_of_subset s (n + 1).primeFactors id (mem_powerset.mp hs)).trans
              (Nat.prod_primeFactors_dvd (n + 1))
          exact (ite_eq_left hd).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hSub) (fun s _ _ => hTerm s n)
    _ = ∑ s ∈ P.powerset, ∑ n ∈ range M, term s n := sum_comm
    _ ≤ ∑ s ∈ P.powerset, (M : ℝ) * ∏ p ∈ s, A / (p : ℝ) ^ 2 := sum_le_sum hCount
    _ = _ := by rw [← mul_sum, prod_one_add]

private theorem sixth_power_local_le {p : ℕ} (hp : p.Prime) :
    (1 + 1 / ((p : ℝ) - 1)) ^ 6 ≤ 1 + 126 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hSub : 0 < (p : ℝ) - 1 := by linarith
  let u := 1 / ((p : ℝ) - 1)
  have hu₀ : 0 ≤ u := one_div_nonneg.mpr hSub.le
  have hu₁ : u ≤ 1 := (div_le_one hSub).mpr (by linarith)
  have hu₂ : u ≤ 2 / (p : ℝ) :=
    (div_le_div_iff₀ hSub hp0).mpr (by linarith)
  have hPow (j : ℕ) (hj : j ≠ 0) : u ^ j ≤ u := pow_le_of_le_one hu₀ hu₁ hj
  change (1 + u) ^ 6 ≤ _
  calc
    _ ≤ 1 + 63 * u := by
      nlinarith only [hPow 2 (by decide), hPow 3 (by decide), hPow 4 (by decide),
        hPow 5 (by decide), hPow 6 (by decide)]
    _ ≤ 1 + 63 * (2 / (p : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hu₂ (by norm_num))
    _ = _ := by ring

/-- The mean sixth power of the inverse divisor Euler product is uniformly bounded. -/
theorem inverse_divisor_product_sixth_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      (∑ n ∈ range M, primeProduct (n + 1).primeFactors ^ 6) ≤ C * (M : ℝ) := by
  let C := Real.exp (126 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro M
  have hSum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum
    M.primesLE (fun _ _ => by positivity)
  have hExp : (∏ p ∈ M.primesLE, (1 + 126 / (p : ℝ) ^ 2)) ≤ C := by
    apply (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
    apply Real.exp_le_exp.mpr
    calc
      _ = 126 * ∑ p ∈ M.primesLE, (1 / (p : ℝ) ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by norm_num)
  calc
    _ ≤ ∑ n ∈ range M, ∏ p ∈ (n + 1).primeFactors, (1 + 126 / (p : ℝ)) := by
      apply sum_le_sum
      intro n _
      rw [primeProduct, ← prod_pow]
      refine prod_le_prod₀ (fun p _ => by positivity) ?_
      exact fun p hp => sixth_power_local_le (Nat.prime_of_mem_primeFactors hp)
    _ ≤ (M : ℝ) * ∏ p ∈ M.primesLE, (1 + 126 / (p : ℝ) ^ 2) :=
      divisor_product_mean_le 126 (by norm_num) M
    _ ≤ _ := by simpa only [mul_comm (M : ℝ) C] using
      mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg M)

private theorem primeProduct_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primeProduct (a * b).primeFactors ≤ primeProduct a.primeFactors * primeProduct b.primeFactors := by
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  have hUnion : 0 ≤ primeProduct (a.primeFactors ∪ b.primeFactors) :=
    zero_le_one.trans (product_one_le _ (fun p hp =>
      (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors))
  have hInter : 1 ≤ primeProduct (a.primeFactors ∩ b.primeFactors) :=
    product_one_le _ (fun p hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)
  apply (le_mul_of_one_le_right hUnion hInter).trans_eq
  unfold primeProduct
  exact prod_union_inter

private theorem penalty_le_sixth_powers {h : ℕ} (hh : 0 < h) (h6 : 6 ∣ h) :
    quadPenalty h ≤ 3 * (primeProduct h.primeFactors ^ 6 +
      primeProduct (h - 2).primeFactors ^ 6 + primeProduct (h + 2).primeFactors ^ 6) := by
  let U := primeProduct h.primeFactors
  let V := primeProduct (h - 2).primeFactors
  let W := primeProduct (h + 2).primeFactors
  have hV₀ : 0 ≤ V := zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  have hW₀ : 0 ≤ W := zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  have hSixFactors : (6 : ℕ).primeFactors = {2, 3} := by
    calc
      (6 : ℕ).primeFactors = (2 : ℕ).primeFactors ∪ (3 : ℕ).primeFactors :=
        Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0)
      _ = _ := by
        simp only [(by decide : (2 : ℕ).Prime).primeFactors,
          (by decide : (3 : ℕ).Prime).primeFactors, singleton_union]
  have hSix : primeProduct (6 : ℕ).primeFactors = 3 := by
    rw [hSixFactors, primeProduct,
      prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), prod_singleton]
    norm_num
  have h₆h : 0 < 6 * h := by positivity
  have hLower : 0 < h - 2 := by have := Nat.le_of_dvd hh h6; omega
  have hUpper : 0 < h + 2 := by omega
  have hProduct : primeProduct (quadBadProduct h).primeFactors ≤ 3 * U * V * W := by
    unfold quadBadProduct
    refine (primeProduct_mul_le (mul_pos h₆h hLower) hUpper).trans ?_
    apply mul_le_mul_of_nonneg_right _ hW₀
    refine (primeProduct_mul_le h₆h hLower).trans ?_
    apply mul_le_mul_of_nonneg_right _ hV₀
    rw [← hSix]
    exact primeProduct_mul_le (by decide) hh
  have hNonneg : 0 ≤ primeProduct (quadBadProduct h).primeFactors :=
    zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  have hAMGM : U ^ 2 * V ^ 2 * W ^ 2 ≤ (U ^ 6 + V ^ 6 + W ^ 6) / 3 := by
    have hSquares : 0 ≤ (U ^ 2 - V ^ 2) ^ 2 + (U ^ 2 - W ^ 2) ^ 2 + (V ^ 2 - W ^ 2) ^ 2 :=
      by positivity
    nlinarith only [mul_nonneg (show 0 ≤ U ^ 2 + V ^ 2 + W ^ 2 by positivity) hSquares]
  unfold quadPenalty
  rw [ChenQuadLocalLoss.inverse_factors_eq]
  change _ ≤ 3 * (U ^ 6 + V ^ 6 + W ^ 6)
  calc
    _ ≤ (3 * U * V * W) ^ 2 := pow_le_pow_left₀ hNonneg hProduct 2
    _ = 9 * (U ^ 2 * V ^ 2 * W ^ 2) := by ring
    _ ≤ 9 * ((U ^ 6 + V ^ 6 + W ^ 6) / 3) := mul_le_mul_of_nonneg_left hAMGM (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- Summing the four-form local penalty over the positive multiples of six
up to `H` costs at most a constant times `H + 2`. -/
theorem quad_penalty_shift_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ,
      (∑ h ∈ (Icc 1 H).filter (fun h => 6 ∣ h), quadPenalty h) ≤ C * ((H : ℝ) + 2) := by
  obtain ⟨C, hC, hMean⟩ := inverse_divisor_product_sixth_mean
  refine ⟨9 * C, by positivity, ?_⟩
  intro H
  let S := (Icc 1 H).filter (fun h => 6 ∣ h)
  let Z (n : ℕ) := primeProduct n.primeFactors ^ 6
  have hBounds (h : ℕ) (hh : h ∈ S) : 6 ≤ h ∧ h ≤ H := by
    obtain ⟨hI, hSix⟩ := mem_filter.mp hh
    exact ⟨Nat.le_of_dvd (mem_Icc.mp hI).1 hSix, (mem_Icc.mp hI).2⟩
  have hTransfer (f : ℕ → ℕ) (hInj : Set.InjOn f S)
      (hPos : ∀ h ∈ S, 0 < f h) (hTop : ∀ h ∈ S, f h ≤ H + 2) :
      (∑ h ∈ S, Z (f h)) ≤ C * ((H : ℝ) + 2) := by
    let index (h : ℕ) := f h - 1
    have hIndexInj : Set.InjOn index S := by
      intro h hh j hj he
      apply hInj hh hj
      have hhp := hPos h hh
      have hjp := hPos j hj
      dsimp only [index] at he
      omega
    have hSub : S.image index ⊆ range (H + 2) := by
      intro n hn
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hn
      have hp := hPos h hh
      have ht := hTop h hh
      exact mem_range.mpr (by dsimp only [index]; omega)
    calc
      _ = ∑ n ∈ S.image index, Z (n + 1) := by
        rw [sum_image hIndexInj]
        apply sum_congr rfl
        intro h hh
        exact congrArg Z (by have := hPos h hh; dsimp only [index]; omega)
      _ ≤ ∑ n ∈ range (H + 2), Z (n + 1) :=
        sum_le_sum_of_subset_of_nonneg hSub (fun n _ _ => by dsimp only [Z]; positivity)
      _ ≤ _ := by simpa [Z] using hMean (H + 2)
  have hMain := hTransfer (fun h => h) (fun _ _ _ _ he => he)
    (fun h hh => by have := (hBounds h hh).1; omega) (fun h hh => by have := (hBounds h hh).2; omega)
  have hLower := hTransfer (· - 2)
    (fun h hh j hj he => by
      change h - 2 = j - 2 at he
      have := (hBounds h hh).1
      have := (hBounds j hj).1
      omega)
    (fun h hh => by have := (hBounds h hh).1; omega) (fun h hh => by have := (hBounds h hh).2; omega)
  have hUpper := hTransfer (· + 2) (fun _ _ _ _ he => Nat.add_right_cancel he)
    (fun h _ => by omega) (fun h hh => by have := (hBounds h hh).2; omega)
  change (∑ h ∈ S, quadPenalty h) ≤ _
  calc
    _ ≤ ∑ h ∈ S, 3 * (Z h + Z (h - 2) + Z (h + 2)) :=
      sum_le_sum (fun h hh => penalty_le_sixth_powers (by have := (hBounds h hh).1; omega) (mem_filter.mp hh).2)
    _ = 3 * ((∑ h ∈ S, Z h) + (∑ h ∈ S, Z (h - 2)) + (∑ h ∈ S, Z (h + 2))) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by linarith only [hMain, hLower, hUpper]

/-- A set of shifts in one class modulo six has total ordered-by-size pair
penalty bounded by its cardinality times its interval length. -/
theorem quad_penalty_pair_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset ℕ) (H : ℕ),
      (∀ q ∈ F, ∀ r ∈ F, q < r → r - q ≤ H ∧ 6 ∣ r - q) →
      (∑ q ∈ F, ∑ r ∈ F.filter (q < ·), quadPenalty (r - q)) ≤
        C * ((H : ℝ) + 2) * (F.card : ℝ) := by
  obtain ⟨C, hC, hShifts⟩ := quad_penalty_shift_sum_le
  refine ⟨C, hC, ?_⟩
  intro F H hRange
  let S := (Icc 1 H).filter (fun h => 6 ∣ h)
  have hRow (q : ℕ) (hq : q ∈ F) :
      (∑ r ∈ F.filter (q < ·), quadPenalty (r - q)) ≤ C * ((H : ℝ) + 2) := by
    let R := F.filter (q < ·)
    let shift (r : ℕ) := r - q
    have hInj : Set.InjOn shift R := by
      intro r hr s hs he
      have hrq := (mem_filter.mp (show r ∈ R from hr)).2
      have hsq := (mem_filter.mp (show s ∈ R from hs)).2
      dsimp only [shift] at he
      omega
    have hSubset : R.image shift ⊆ S := by
      intro h hh
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hh
      obtain ⟨hrF, hqr⟩ := mem_filter.mp hr
      obtain ⟨hTop, hSix⟩ := hRange q hq r hrF hqr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only [shift]; omega, hTop⟩, hSix⟩
    calc
      (∑ r ∈ R, quadPenalty (shift r)) = ∑ h ∈ R.image shift, quadPenalty h := (sum_image hInj).symm
      _ ≤ ∑ h ∈ S, quadPenalty h :=
        sum_le_sum_of_subset_of_nonneg hSubset (fun h _ _ => zero_le_one.trans (one_le_quadPenalty h))
      _ ≤ _ := hShifts H
  calc
    _ ≤ ∑ _q ∈ F, C * ((H : ℝ) + 2) := sum_le_sum hRow
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm (F.card : ℝ)]

#print axioms inverse_divisor_product_sixth_mean
#print axioms quad_penalty_shift_sum_le
#print axioms quad_penalty_pair_sum_le

end ChenQuadLocalMean
