import Mathlib

namespace Chen39LowPrimeProjection

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Evaluate the generating polynomial for subsets of the small prime factors. -/
theorem subset_polynomial {α : Type*} (s : Finset α) (x : ℝ) :
    (∑ t ∈ s.powerset, x ^ t.card) = (1 + x) ^ s.card := by
  simpa only [Finset.prod_const] using
    (Finset.prod_one_add (f := fun _ : α => x) s).symm

def lowWeight {α : Type*} (s : Finset α) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if t.card ≤ k then (-1 : ℝ) ^ t.card else 0

theorem exact_low_filter {α : Type*} (s : Finset α) :
    (∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card) = (if s.card = 0 then 1 else 0) := by
  rw [subset_polynomial]
  by_cases hs : s.card = 0
  · simp [hs]
  · simp [hs]

/-- The estimate is uniform in the number of primes in the wheel. -/
theorem low_filter_error {α : Type*} (s : Finset α) (k : ℕ) :
    (2 : ℝ)^k * |lowWeight s k - (if s.card = 0 then 1 else 0)| ≤ 3^s.card := by
  rw [← exact_low_filter, lowWeight, ← Finset.sum_sub_distrib]
  let f (t : Finset α) : ℝ :=
    (if t.card ≤ k then (-1 : ℝ)^t.card else 0) - (-1 : ℝ)^t.card
  change (2 : ℝ)^k * |∑ t ∈ s.powerset, f t| ≤ _
  calc
    _ ≤ (2 : ℝ)^k * ∑ t ∈ s.powerset, |f t| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ t ∈ s.powerset, (2 : ℝ)^k * |f t| := Finset.mul_sum ..
    _ ≤ ∑ t ∈ s.powerset, (2 : ℝ)^t.card := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h : t.card ≤ k
      · simp [f, h]
      · simpa [f, h, abs_pow] using
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_ge h))
    _ = 3^s.card := by rw [subset_polynomial]; norm_num

/-- Adding a divisor of the wheel leaves the high part of an original modulus intact. -/
theorem same_high_part {a e H : ℕ} (hH : 0 < H) (ha : a ∣ H) :
    Nat.lcm a e / Nat.gcd H (Nat.lcm a e) = e / Nat.gcd H e := by
  have h (b : ℕ) : H * (b / Nat.gcd H b) = Nat.lcm H b := by
    rw [← Nat.mul_div_assoc H (Nat.gcd_dvd_right H b), Nat.lcm_eq_mul_div]
  apply Nat.eq_of_mul_eq_mul_left hH
  rw [h, h, ← Nat.lcm_assoc, Nat.lcm_eq_left ha]

/-- On a completed low residue class the extra condition becomes a physical indicator. -/
theorem project_residue {a H x : ℕ} (ha : a ∣ H) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ s.filter (fun y => y ≡ x [MOD H]), if a ∣ y then f y else 0) =
      if a ∣ x then (∑ y ∈ s.filter (fun y => y ≡ x [MOD H]), f y) else 0 := by
  classical
  by_cases hx : a ∣ x
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl (fun y hy => ?_)
    simp [((Finset.mem_filter.mp hy).2.dvd_iff ha).mpr hx]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero (fun y hy => ?_)
    have hny : ¬a ∣ y := fun h => hx (((Finset.mem_filter.mp hy).2.dvd_iff ha).mp h)
    exact ite_eq_right hny

/-- A composite cofactor contributes zero at a fixed complementary divisor of w
when the product cut admits its smallest nonunit divisor, including equality. -/
theorem composite_fiber_zero {s : ℕ} (hs : Squarefree s) (hn : ¬s.Prime)
    {h M : ℝ} (hM : 0 ≤ M) (hcut : h * s ≤ M * s.minFac) :
    (∑ e ∈ s.divisors, if h * s ≤ M * e then (μ e : ℝ) * Real.log (e : ℝ) else 0) = 0 := by
  have hzero : vonMangoldt s = 0 := vonMangoldt_eq_zero_iff.mpr
    (fun hp => hn (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, hp⟩))
  calc
    _ = ∑ e ∈ s.divisors, (μ e : ℝ) * Real.log (e : ℝ) := by
      refine Finset.sum_congr rfl (fun e he => ?_)
      by_cases hone : e = 1
      · simp [hone]
      · have hpos := Nat.pos_of_mem_divisors he
        have hmin := Nat.minFac_le_of_dvd (by omega : 2 ≤ e) (Nat.dvd_of_mem_divisors he)
        have hle : h * s ≤ M * e := hcut.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hmin) hM)
        simp [hle]
    _ = 0 := by simpa only [ArithmeticFunction.log_apply, hzero, neg_zero] using
                  (sum_moebius_mul_log_eq (n := s))

theorem prime_fiber {s : ℕ} (hs : s.Prime) {h M D : ℝ} (hh : h ≤ M)
    (hD : D < s) :
    (∑ e ∈ s.divisors, if D < e ∧ h * s ≤ M * e then
      (μ e : ℝ) * Real.log (e : ℝ) else 0) = -Real.log (s : ℝ) := by
  have hcut : h * (s : ℝ) ≤ M * s := mul_le_mul_of_nonneg_right hh (by positivity)
  have hne : 1 ∉ ({s} : Finset ℕ) := by simpa using hs.ne_one.symm
  rw [hs.divisors, Finset.sum_insert hne, Finset.sum_singleton]
  simp [hD, hcut, moebius_apply_prime hs]

/-- Subtracting the genuine fiber measures all the artificial rows together. -/
theorem recombine {full genuine target errFull errGenuine : ℝ}
    (hf : |full - target| ≤ errFull) (hg : |genuine - target| ≤ errGenuine) :
    |full - genuine| ≤ errFull + errGenuine := by
  calc
    _ = |(full - target) + (target - genuine)| := by congr 1; ring
    _ ≤ |full - target| + |target - genuine| := abs_add_le ..
    _ ≤ _ := add_le_add hf (by rwa [abs_sub_comm])

/-- In the coordinate -v, these residues come from v, u, v+6 and v+8. -/
def rightResidues (p : ℕ) : Finset (ZMod p) :=
  ({0, 2, 6, 8} : Finset ℕ).image (fun i : ℕ => (i : ZMod p))

theorem four_right_roots {p : ℕ} (hp : 8 < p) : (rightResidues p).card = 4 := by
  have hlt (x : ℕ) (hx : x ∈ ({0, 2, 6, 8} : Finset ℕ)) : x < p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  unfold rightResidues
  rw [Finset.card_image_of_injOn]
  · decide
  · intro x hx y hy h
    simpa only [ZMod.val_natCast_of_lt (hlt x hx), ZMod.val_natCast_of_lt (hlt y hy)]
      using congrArg ZMod.val h

def allResidues (p : ℕ) (n : ZMod p) : Finset (ZMod p) :=
  insert (-n) (insert (-(n+2)) (rightResidues p))

/-- At a collision the Euler factor loses at most two prohibited residues. -/
theorem residue_count_range {p : ℕ} (hp : 8 < p) (n : ZMod p) :
    4 ≤ (allResidues p n).card ∧ (allResidues p n).card ≤ 6 := by
  unfold allResidues
  have h := four_right_roots hp
  have hsub : rightResidues p ⊆ insert (-n) (insert (-(n+2)) (rightResidues p)) :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  constructor
  · simpa only [h] using Finset.card_le_card hsub
  · have h₁ := Finset.card_insert_le (-(n+2)) (rightResidues p)
    have h₂ := Finset.card_insert_le (-n) (insert (-(n+2)) (rightResidues p))
    omega

theorem six_separate_roots {p : ℕ} (hp : 8 < p) (n : ZMod p)
    (h : ∀ t ∈ rightResidues p, n+t ≠ 0 ∧ n+2+t ≠ 0) :
    (allResidues p n).card = 6 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hv := congrArg ZMod.val hzero
    have hlt : 2 < p := by omega
    have hval := ZMod.val_natCast_of_lt hlt
    norm_num at hval
    have hh : (2 : ℕ) = 0 := hval.symm.trans (by simpa only [ZMod.val_zero] using hv)
    omega
  have hab : -n ≠ -(n+2) := by
    intro heq
    have he := neg_injective heq
    apply h₂
    exact add_left_cancel (show n + 2 = n + 0 by simpa using he.symm)
  have ha : -n ∉ rightResidues p := fun ht => (h _ ht).1 (add_neg_cancel n)
  have hb : -(n+2) ∉ rightResidues p := fun ht => (h _ ht).2 (add_neg_cancel (n+2))
  have hh : -n ∉ insert (-(n+2)) (rightResidues p) := by simpa using And.intro hab ha
  rw [allResidues, Finset.card_insert_of_notMem hh, Finset.card_insert_of_notMem hb,
    four_right_roots hp]

end Chen39LowPrimeProjection
