import Mathlib

namespace Chen39PooledTags

open Finset

/-- A small prime label is unique once the remaining cofactor is rough. -/
theorem unique_tag {s r v z m : ℕ} (hs : s.Prime) (hr : r.Prime) (hrz : r ≤ z)
    (hm : m = s * v) (hd : r ∣ m)
    (hv : ∀ a : ℕ, a.Prime → a ≤ z → ¬ a ∣ v) : r = s := by
  rw [hm] at hd
  rcases hr.dvd_mul.mp hd with h | h
  · exact (Nat.dvd_prime hs).mp h |>.resolve_left hr.ne_one
  · exact (hv r hr hrz h).elim

/-- Distinct blocked labels with a lower cutoff consume the product of the two
    obstructed target coordinates. The product may contain repeated primes. -/
theorem blocked_product {S : Finset ℕ} {Y d : ℕ} (hd : 0 < d)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ d ∧ Y ≤ p) : Y ^ S.card ≤ d := by
  have hsub : S ⊆ d.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.1, hd.ne'⟩
  have hdiv : (∏ p ∈ S, p) ∣ d :=
    (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd d)
  calc
    Y ^ S.card = ∏ _p ∈ S, Y := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod (fun p hp => (hS p hp).2.2)
    _ ≤ d := Nat.le_of_dvd hd hdiv

theorem blocked_reciprocals {S : Finset ℕ} {y : ℝ} (hy : 0 < y)
    (hs : ∀ p ∈ S, y ≤ (p : ℝ)) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ S.card / y := by
  calc
    _ ≤ ∑ _p ∈ S, 1 / y := sum_le_sum (fun p hp => one_div_le_one_div_of_le hy (hs p hp))
    _ = _ := by simp [div_eq_mul_inv]

/-- The actual left coordinate lies in the canonical block at both rounded
    endpoints of the original physical windows. -/
theorem physical_block {X n q : ℕ} (hX : 60 ≤ X) (hn : X + X / 2 < n)
    (hn' : n ≤ 2 * X) (hq : 5 * X / 6 < q) (hq' : q ≤ 7 * X / 8) :
    3 * X / 5 < n - q ∧ n - q ≤ 2 * (3 * X / 5) := by omega

/-- A tail charge of log(50001 / 49999) is at most 2 / 49999. -/
theorem trimmed_margin {net : ℝ} (h : (78 : ℝ) / 1000000 < net) :
    (37 : ℝ) / 1000000 <
      net - (10001 / 10000 : ℝ) * Real.log (50001 / 49999 : ℝ) := by
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50001 / 49999)
  linarith

/-- A relaxed companion gate only overcounts when it actually differs from
    the true gate. The signed center factor is nonnegative on the support. -/
theorem signed_gate {ι : Type*} (S : Finset ι) (w m g f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hm : ∀ i ∈ S, -1 ≤ m i ∧ m i ≤ 1)
    (hg : ∀ i ∈ S, g i ≤ f i) :
    (∑ i ∈ S, w i * ((1 - m i) / 2) * f i) -
      (∑ i ∈ S, w i * ((1 - m i) / 2) * g i) ≤ ∑ i ∈ S, (f i - g i) := by
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_sub]
  have hcoef : w i * ((1 - m i) / 2) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) * 1 :=
        mul_le_mul (hw i hi).2 (by linarith [(hm i hi).1])
          (by linarith [(hm i hi).2]) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_left (sub_nonneg.mpr (hg i hi)) hcoef

/-- Total witness mass in one tag interval, after charging the low-count
    tags, gives a lower bound for the number of high-count tags. -/
theorem heavy_tag_capacity {ι : Type*} (S : Finset ι) (mass : ι → ℝ)
    (cut cap : ℝ) (hcap : ∀ i ∈ S, mass i ≤ cap) (hcut : 0 ≤ cut) :
    ∑ i ∈ S, mass i ≤ S.card * cut +
      ((S.filter (fun i => cut ≤ mass i)).card : ℝ) * cap := by
  classical
  let heavy := S.filter (fun i => cut ≤ mass i)
  have sub : heavy ⊆ S := filter_subset _ _
  have low : (∑ i ∈ S \ heavy, mass i) ≤ S.card * cut := by
    calc
      _ ≤ ∑ _i ∈ S \ heavy, cut := sum_le_sum fun i hi => by
        by_contra! h
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, h.le⟩)
      _ = ((S \ heavy).card : ℝ) * cut := by simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) hcut
  have high : (∑ i ∈ heavy, mass i) ≤ (heavy.card : ℝ) * cap := by
    calc
      _ ≤ ∑ _i ∈ heavy, cap := sum_le_sum fun i hi => hcap i (sub hi)
      _ = _ := by simp
  have hsum := sum_sdiff sub (f := mass)
  change (∑ i ∈ S, mass i) ≤ S.card * cut + (heavy.card : ℝ) * cap
  linarith

private def difference (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - f (x - h)

/-- The square at the middle of the divisor interval leaves the third
    finite difference independent of the center and the evaluation point. -/
theorem cubic_difference (a b c center x : ℝ) :
    difference a (difference b (difference c (fun z => z * (z - center) ^ 2))) x =
      6 * a * b * c := by
  unfold difference
  ring

/-- The complementary-divisor pair, with its actual Möbius sign. -/
theorem folded_cubic (y m : ℝ) :
    (1 - y) * ((1 - y) - 1 / 2) ^ 2 + m * (y * (y - 1 / 2) ^ 2) =
      (1 / 2 - y) ^ 2 * (1 - y + m * y) := by ring

/-- The folded weight has a uniform quadratic zero at the middle, for
    both possible signs of the squarefree product. -/
theorem folded_cubic_bounds {y m : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2)
    (hm : -1 ≤ m) (hm' : m ≤ 1) :
    0 ≤ (1 / 2 - y) ^ 2 * (1 - y + m * y) ∧
      (1 / 2 - y) ^ 2 * (1 - y + m * y) ≤ (1 / 2 - y) ^ 2 := by
  have hlo : 0 ≤ 1 - y + m * y := by
    nlinarith [mul_nonneg (show 0 ≤ m + 1 by linarith) hy]
  have hhi : 1 - y + m * y ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm') hy]
  exact ⟨mul_nonneg (sq_nonneg _) hlo, mul_le_of_le_one_right (sq_nonneg _) hhi⟩

#print axioms unique_tag
#print axioms blocked_product
#print axioms blocked_reciprocals
#print axioms physical_block
#print axioms trimmed_margin
#print axioms signed_gate
#print axioms heavy_tag_capacity
#print axioms cubic_difference
#print axioms folded_cubic
#print axioms folded_cubic_bounds

end Chen39PooledTags
