import ChenSixRoughWindow
import ChenQuadBrunOverlap
import ChenQuadLocalLoss
import QuantRowsToJoint39FourMoment

/-!
The zeros of the six affine forms are distinct away from the small primes
and the prime divisors of six target shifts. The exceptional Euler factors
are controlled by the prime-divisor product of those shifts.
-/

namespace ChenSixDensityUpper39

open Finset Filter ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open scoped BigOperators Classical

open private ChenSixRoughWindow.rawRoots_card from ChenSixRoughWindow
open private ChenQuadBrunOverlap.inverseLocal ChenQuadBrunOverlap.inverseLocal_eq
  ChenQuadBrunOverlap.one_sub_inv_pos ChenQuadBrunOverlap.one_le_inverseLocal
  from ChenQuadBrunOverlap

private def offsets : Finset ℕ := {0, 2, 4, 6, 8, 10}

/-- The factor 210 includes the four small primes already removed from the sieve. -/
def collisionProduct (n : ℕ) : ℕ := 210 * ∏ s ∈ offsets, (n + s)

noncomputable def roots (n p : ℕ) : Finset (ZMod p) :=
  if p ≤ 7 then ∅ else ChenSixRoughWindow.rawRoots n p

noncomputable def rootsExcept (n r s p : ℕ) : Finset (ZMod p) :=
  if p = r ∨ p = s then ∅ else roots n p

private theorem roots_card (n p : ℕ) : (roots n p).card ≤ 6 := by
  unfold roots
  split_ifs
  · simp
  · exact ChenSixRoughWindow.rawRoots_card n p

private theorem local_factor_pos (n p : ℕ) : (1 : ℝ) / 4 ≤ 1 - localMass (roots n) p := by
  by_cases hp : p ≤ 7
  · norm_num [localMass, roots, hp]
  · have hp₈ : (8 : ℝ) ≤ p := by exact_mod_cast (show 8 ≤ p by omega)
    have hp₀ : 0 < (p : ℝ) := by linarith only [hp₈]
    have hC : ((roots n p).card : ℝ) ≤ 6 := by exact_mod_cast roots_card n p
    have hMass : localMass (roots n) p ≤ (3 : ℝ) / 4 := by
      apply (div_le_iff₀ hp₀).mpr
      linarith only [hC, hp₈]
    linarith only [hMass]

/-- Both empty-root omissions retain the local hypotheses of the six-dimensional interval sieve. -/
theorem roots_except_local (n r s p : ℕ) :
    (rootsExcept n r s p).card ≤ 6 ∧ localMass (rootsExcept n r s) p ≤ 4 / 5 := by
  by_cases h : p = r ∨ p = s
  · norm_num [localMass, rootsExcept, h]
  · have hM := local_factor_pos n p
    have h : rootsExcept n r s p = roots n p := ite_eq_right h
    refine ⟨h ▸ roots_card n p, ?_⟩
    change ((rootsExcept n r s p).card : ℝ) / (p : ℝ) ≤ _
    rw [h]
    change localMass (roots n) p ≤ _
    linarith only [hM]

private theorem small_prime_dvd {p : ℕ} (hp : p.Prime) (h₇ : p ≤ 7) : p ∣ 210 := by
  have h₂ := hp.two_le
  interval_cases p <;> norm_num at *

private theorem shifted_factor_dvd (n s : ℕ) (hs : s ∈ offsets) :
    n + s ∣ collisionProduct n :=
  (dvd_prod_of_mem (fun t => n + t) hs).trans (dvd_mul_left _ _)

private theorem full_card_of_no_collision {n p : ℕ} (hp : p.Prime)
    (hCollision : ¬ p ∣ collisionProduct n) : (roots n p).card = 6 := by
  have hp₇ : ¬ p ≤ 7 := fun h => hCollision ((small_prime_dvd hp h).trans (dvd_mul_right _ _))
  have hp₈ : 8 < p := by
    by_contra h
    have hEq : p = 8 := by omega
    subst p
    norm_num at hp
  have hNeg (i j : ℕ) (hi : i ≤ 8) (hj : j ≤ 8) (hne : i ≠ j) :
      -((i : ℕ) : ZMod p) ≠ -((j : ℕ) : ZMod p) := by
    intro h
    have hval := congrArg (fun x : ZMod p => x.val) (neg_injective h)
    rw [ZMod.val_natCast_of_lt (hi.trans_lt hp₈), ZMod.val_natCast_of_lt (hj.trans_lt hp₈)] at hval
    exact hne hval
  have hCross (i j : ℕ) (hi : i = 0 ∨ i = 2) (hj : j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 8) :
      -((j : ℕ) : ZMod p) ≠ (n : ZMod p) + (i : ZMod p) := by
    intro h
    have hSum : i + j ∈ offsets := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;> decide
    have hz : ((n + (i + j) : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    exact hCollision (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans
      (shifted_factor_dvd n _ hSum))
  have hLast : (n : ZMod p) ≠ (n : ZMod p) + 2 := by
    intro h
    have h' : (n : ZMod p) + 0 = (n : ZMod p) + 2 := by simpa only [add_zero] using h
    have hz : ((2 : ℕ) : ZMod p) = 0 := (add_left_cancel h').symm
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have h0 : (0 : ZMod p) ∉ ({-2, -6, -8, (n : ZMod p), (n : ZMod p) + 2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by simpa using hNeg 0 2 (by decide) (by decide) (by decide),
      by simpa using hNeg 0 6 (by decide) (by decide) (by decide),
      by simpa using hNeg 0 8 (by decide) (by decide) (by decide),
      by simpa using hCross 0 0 (by simp) (by simp),
      by simpa using hCross 2 0 (by simp) (by simp)⟩
  have h2 : (-2 : ZMod p) ∉ ({-6, -8, (n : ZMod p), (n : ZMod p) + 2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by simpa using hNeg 2 6 (by decide) (by decide) (by decide),
      by simpa using hNeg 2 8 (by decide) (by decide) (by decide),
      by simpa using hCross 0 2 (by simp) (by simp),
      by simpa using hCross 2 2 (by simp) (by simp)⟩
  have h6 : (-6 : ZMod p) ∉ ({-8, (n : ZMod p), (n : ZMod p) + 2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by simpa using hNeg 6 8 (by decide) (by decide) (by decide),
      by simpa using hCross 0 6 (by simp) (by simp),
      by simpa using hCross 2 6 (by simp) (by simp)⟩
  have h8 : (-8 : ZMod p) ∉ ({(n : ZMod p), (n : ZMod p) + 2} : Finset _) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨by simpa using hCross 0 8 (by simp) (by simp),
      by simpa using hCross 2 8 (by simp) (by simp)⟩
  have hN : (n : ZMod p) ∉ ({(n : ZMod p) + 2} : Finset _) := by
    rwa [mem_singleton]
  rw [roots, ite_eq_right hp₇, ChenSixRoughWindow.rawRoots, card_insert_of_notMem h0,
    card_insert_of_notMem h2, card_insert_of_notMem h6, card_insert_of_notMem h8,
    card_insert_of_notMem hN, card_singleton]

private theorem collision_product_range {X n : ℕ} (hX : 210 ≤ X) (hL : X ≤ n) (hH : n ≤ 2 * X) :
    0 < collisionProduct n ∧ collisionProduct n ≤ X ^ 13 := by
  have h₆ : offsets.card = 6 := by decide
  unfold collisionProduct
  have hProd : (∏ s ∈ offsets, (n + s)) ≤ (X ^ 2) ^ 6 := by
    calc
      _ ≤ ∏ _s ∈ offsets, X ^ 2 := by
        apply Finset.prod_le_prod
        intro s hs
        have hs' : s ≤ 10 := by
          have hMem : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8 ∨ s = 10 := by
            simpa [offsets] using hs
          omega
        calc n + s ≤ 3 * X := by omega
          _ ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right X (by omega)
      _ = _ := by rw [prod_const, h₆]
  refine ⟨Nat.mul_pos (by decide) (prod_pos (fun s _ => by omega)), ?_⟩
  exact (Nat.mul_le_mul hX hProd).trans_eq (by rw [← pow_mul, ← pow_succ'])

private theorem normalized_factor_le (n p : ℕ) (hp : p.Prime) :
    (1 - localMass (roots n) p) * ChenQuadBrunOverlap.inverseLocal p ^ 6 ≤
      if p ∣ collisionProduct n then ChenQuadBrunOverlap.inverseLocal p ^ 6 else 1 := by
  have hInv : 0 ≤ ChenQuadBrunOverlap.inverseLocal p :=
    zero_le_one.trans (ChenQuadBrunOverlap.one_le_inverseLocal hp)
  by_cases hCollision : p ∣ collisionProduct n
  · have hMass : 0 ≤ localMass (roots n) p := by unfold localMass; positivity
    rw [ite_eq_left hCollision]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hMass) (pow_nonneg hInv 6)
  · have hC : ((roots n p).card : ℝ) = 6 := by
      exact_mod_cast full_card_of_no_collision hp hCollision
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp.pos
    have hI : (p : ℝ)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_one hp₀).mpr hp₁
    have hBern : 1 - 6 / (p : ℝ) ≤ (1 - (p : ℝ)⁻¹) ^ 6 := by
      have hBase : (-2 : ℝ) ≤ -(p : ℝ)⁻¹ := by linarith only [hI]
      simpa only [sub_eq_add_neg, div_eq_mul_inv, mul_neg, Nat.cast_ofNat] using
        (one_add_mul_le_pow hBase 6)
    rw [ite_eq_right hCollision]
    calc
      _ ≤ (1 - (p : ℝ)⁻¹) ^ 6 * ChenQuadBrunOverlap.inverseLocal p ^ 6 :=
        mul_le_mul_of_nonneg_right (by simpa only [localMass, hC] using hBern)
          (pow_nonneg hInv 6)
      _ = 1 := by
        rw [← mul_pow]
        unfold ChenQuadBrunOverlap.inverseLocal
        rw [mul_inv_cancel₀ (ChenQuadBrunOverlap.one_sub_inv_pos hp).ne', one_pow]

/-- Finite comparison between the six-root Euler product and the prime divisors of the target. -/
theorem density_le_collision_product {n w : ℕ} (hn : 0 < n) (hw : 0 < w) :
    density (roots n) w ≤ primeProduct (collisionProduct n).primeFactors ^ 6 /
      Real.log ((w : ℝ) + 1) ^ 6 := by
  have hD : 0 < collisionProduct n := by
    unfold collisionProduct
    exact Nat.mul_pos (by decide) (prod_pos fun s _ => by omega)
  let V := ChenQuadBrunOverlap.inverseLocal
  let f := fun p => 1 - localMass (roots n) p
  have hOne (p : ℕ) (hp : p.Prime) : 1 ≤ V p := ChenQuadBrunOverlap.one_le_inverseLocal hp
  have hNonneg (p : ℕ) : 0 ≤ f p :=
    (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (local_factor_pos n p)
  have hInvProd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
      (∏ p ∈ P, V p) = primeProduct P :=
    prod_congr rfl (fun p hp => ChenQuadBrunOverlap.inverseLocal_eq (hP p hp))
  have hMain :
      (∏ p ∈ w.primesLE, f p * V p ^ 6) =
        density (roots n) w * primeProduct w.primesLE ^ 6 := by
    rw [density, prod_mul_distrib, Finset.prod_pow, hInvProd _ (fun _ => Nat.prime_of_mem_primesLE)]
  have hRight :
      (∏ p ∈ w.primesLE, if p ∣ collisionProduct n then V p ^ 6 else 1) =
        ∏ p ∈ w.primesLE.filter (fun p => p ∣ collisionProduct n), V p ^ 6 := by
    rw [Finset.prod_ite, prod_const_one, mul_one]
  have hNorm := prod_le_prod₀ (s := w.primesLE) (f := fun p => f p * V p ^ 6)
    (g := fun p => if p ∣ collisionProduct n then V p ^ 6 else 1)
    (fun p hp => mul_nonneg (hNonneg p) (pow_nonneg
      (zero_le_one.trans (hOne p (Nat.prime_of_mem_primesLE hp))) _))
    (fun p hp => normalized_factor_le n p (Nat.prime_of_mem_primesLE hp))
  rw [hMain, hRight] at hNorm
  have hSub : w.primesLE.filter (fun p => p ∣ collisionProduct n) ⊆
      (collisionProduct n).primeFactors := by
    intro p hp
    obtain ⟨hPrime, hDiv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hPrime, hDiv, hD.ne'⟩
  have hBad :
      (∏ p ∈ w.primesLE.filter (fun p => p ∣ collisionProduct n), V p ^ 6) ≤
        primeProduct (collisionProduct n).primeFactors ^ 6 := by
    calc
      _ ≤ ∏ p ∈ (collisionProduct n).primeFactors, V p ^ 6 :=
        prod_le_prod_of_subset_of_one_le₀ hSub
          (fun p hp => pow_nonneg (zero_le_one.trans (hOne p (Nat.prime_of_mem_primeFactors (hSub hp)))) _)
          (fun p hp _ => one_le_pow₀ (hOne p (Nat.prime_of_mem_primeFactors hp)))
      _ = _ := by rw [Finset.prod_pow, hInvProd _ (fun _ => Nat.prime_of_mem_primeFactors)]
  have hwR : 0 < (w : ℝ) := Nat.cast_pos.mpr hw
  have hLog : 0 < Real.log ((w : ℝ) + 1) :=
    Real.log_pos (by linarith only [hwR])
  apply (le_div_iff₀ (pow_pos hLog 6)).mpr
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 6)
    (prod_nonneg (fun p _ => hNonneg p))).trans (hNorm.trans hBad)

/-- Removing two factors costs at most sixteen, even if the primes are repeated or absent. -/
theorem density_roots_except_le (n r s w : ℕ) :
    density (rootsExcept n r s) w ≤ 16 * density (roots n) w := by
  let P := w.primesLE
  let A := P.filter (fun p => p = r ∨ p = s)
  let B := P \ A
  let f := fun p => 1 - localMass (roots n) p
  have hA : A ⊆ P := filter_subset _ _
  have hSub : A ⊆ ({r, s} : Finset ℕ) := by
    intro p hp
    simpa using (mem_filter.mp hp).2
  have hCard : A.card ≤ 2 := (card_le_card hSub).trans
    (by simpa using (card_insert_le r ({s} : Finset ℕ)))
  have hB : B = P.filter (fun p => ¬ (p = r ∨ p = s)) := by
    ext p
    simp only [B, A, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hOmit : density (rootsExcept n r s) w = ∏ p ∈ B, f p := by
    rw [density, hB, prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases h : p = r ∨ p = s <;> simp [rootsExcept, f, localMass, h]
  have hBase : density (roots n) w = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    rw [mul_comm]
    exact (prod_sdiff hA).symm
  have hLow : (1 : ℝ) / 16 ≤ ∏ p ∈ A, f p := by
    calc
      _ = ((1 : ℝ) / 4) ^ 2 := by norm_num
      _ ≤ ((1 : ℝ) / 4) ^ A.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hCard
      _ = ∏ _p ∈ A, ((1 : ℝ) / 4) := (prod_const _).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun p _ => local_factor_pos n p)
  have hVal := mul_le_mul_of_nonneg_right hLow
    (prod_nonneg (s := B) (fun p _ => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans
      (local_factor_pos n p)))
  rw [hOmit, hBase]
  linarith only [hVal]

private theorem collision_prime_product_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 210 ≤ X → X ≤ n → n ≤ 2 * X →
      primeProduct (collisionProduct n).primeFactors ≤
        C * (1 + Real.log (Real.log (X : ℝ))) := by
  obtain ⟨C, hC, hProd⟩ := ChenQuadLocalLoss.divisor_prime_product_log2
  let A := 13 / Real.log 2 + 2
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 13) hLogTwo.le]
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨C * (1 + Real.log A), by
    have hh := Real.log_nonneg hA
    positivity, ?_⟩
  intro X n hX hL hH
  let D := collisionProduct n
  let L := Real.log (X : ℝ)
  obtain ⟨hD, hSize⟩ := collision_product_range hX hL hH
  have hx₃ : (3 : ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
  have hx : 0 < (X : ℝ) := by linarith only [hx₃]
  have hL₁ : 1 ≤ L := (Real.le_log_iff_exp_le hx).mpr (Real.exp_one_lt_three.le.trans hx₃)
  have hPow : (2 : ℝ) ^ Nat.log 2 D ≤ D := by exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
  have hP := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hPow
  have hSize' : (D : ℝ) ≤ (X : ℝ) ^ 13 := by exact_mod_cast hSize
  have hNL : Real.log (D : ℝ) ≤ 13 * L := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hD) hSize'
    simpa only [Real.log_pow, Nat.cast_ofNat, L] using h
  have hArgument : (Nat.log 2 D : ℝ) + 2 ≤ A * L := by
    calc
      _ ≤ (13 * L) / Real.log 2 + 2 * L := add_le_add
        ((le_div_iff₀ hLogTwo).mpr (hP.trans hNL)) (by linarith only [hL₁])
      _ = _ := by dsimp only [A]; ring
  have hlog := Real.log_le_log (show 0 < (Nat.log 2 D : ℝ) + 2 by positivity) hArgument
  rw [Real.log_mul hA₀.ne' (zero_lt_one.trans_le hL₁).ne'] at hlog
  have hCompare : 1 + Real.log ((Nat.log 2 D : ℝ) + 2) ≤
      (1 + Real.log A) * (1 + Real.log L) := by
    nlinarith only [hlog, mul_nonneg (Real.log_nonneg hA) (Real.log_nonneg hL₁)]
  exact (hProd D hD).trans ((mul_le_mul_of_nonneg_left hCompare hC.le).trans_eq (by ring))

/-- The full six-logarithm bound, uniform in the target and the two omitted primes. -/
theorem density_power_upper {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 210 ≤ X → X ≤ n → n ≤ 2 * X →
      ∀ r s : ℕ, density (rootsExcept n r s) ⌊(X : ℝ) ^ α⌋₊ ≤
        C * (1 + Real.log (Real.log (X : ℝ))) ^ 6 / Real.log (X : ℝ) ^ 6 := by
  obtain ⟨C, hC, hProd⟩ := collision_prime_product_upper
  refine ⟨16 * (C / α) ^ 6, by positivity, ?_⟩
  intro X n hX hL hH r s
  let w := ⌊(X : ℝ) ^ α⌋₊
  let L := Real.log (X : ℝ)
  let G := 1 + Real.log L
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hL₀ : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hw : 0 < w := Nat.le_floor (Real.one_le_rpow hX₁ hα.le)
  have hLog : α * L ≤ Real.log ((w : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx α) (Nat.lt_floor_add_one ((X : ℝ) ^ α)).le
    rw [Real.log_rpow hx] at h
    exact h
  have hD : 0 ≤ primeProduct (collisionProduct n).primeFactors :=
    zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  calc
    _ ≤ 16 * density (roots n) w := density_roots_except_le n r s w
    _ ≤ 16 * (primeProduct (collisionProduct n).primeFactors ^ 6 /
        Real.log ((w : ℝ) + 1) ^ 6) :=
      mul_le_mul_of_nonneg_left (density_le_collision_product (by omega) hw) (by norm_num)
    _ ≤ 16 * ((C * G) ^ 6 / (α * L) ^ 6) :=
      mul_le_mul_of_nonneg_left
        (div_le_div₀ (pow_nonneg (hD.trans (hProd X n hX hL hH)) _)
          (pow_le_pow_left₀ hD (hProd X n hX hL hH) _)
          (pow_pos (mul_pos hα hL₀) _) (pow_le_pow_left₀ (mul_nonneg hα.le hL₀.le) hLog _))
        (by norm_num)
    _ = _ := by
      change 16 * ((C * G) ^ 6 / (α * L) ^ 6) = 16 * (C / α) ^ 6 * G ^ 6 / L ^ 6
      rw [div_pow, mul_pow, mul_pow]
      ring

theorem roots_eq_rightRoots (n : ℕ) : roots n = QuantRowsToJoint39FourMoment.rightRoots n := by
  funext p
  by_cases h : p ≤ 7
  · simp [roots, QuantRowsToJoint39FourMoment.rightRoots, h, not_lt_of_ge h]
  · simp [roots, QuantRowsToJoint39FourMoment.rightRoots, h, lt_of_not_ge h]

/-- The omitted-factor product for a prime times one or another prime. -/
theorem retained_eq_density (n w r s : ℕ) (hr : r.Prime) (hs : s = 1 ∨ s.Prime) :
    (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ r * s),
      (1 - localMass (QuantRowsToJoint39FourMoment.rightRoots n) p)) =
      density (rootsExcept n r s) w := by
  rw [← roots_eq_rightRoots, Finset.prod_filter, density]
  apply prod_congr rfl
  intro p hp
  have hP := Nat.prime_of_mem_primesLE hp
  have hIff : p ∣ r * s ↔ p = r ∨ p = s := by
    rw [hP.dvd_mul, Nat.prime_dvd_prime_iff_eq hP hr]
    rcases hs with rfl | hs
    · simp [hP.ne_one, Nat.dvd_one]
    · rw [Nat.prime_dvd_prime_iff_eq hP hs]
  by_cases h : p = r ∨ p = s <;> simp [localMass, rootsExcept, hIff, h]

/-- A formulation directly usable with the affine progression Euler product. -/
theorem retained_power_upper {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 210 ≤ X → X ≤ n → n ≤ 2 * X →
      ∀ r s : ℕ, r.Prime → (s = 1 ∨ s.Prime) →
        let w := ⌊(X : ℝ) ^ α⌋₊
        (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ r * s),
          (1 - localMass (QuantRowsToJoint39FourMoment.rightRoots n) p)) ≤
          C * (1 + Real.log (Real.log (X : ℝ))) ^ 6 / Real.log (X : ℝ) ^ 6 := by
  obtain ⟨C, hC, h⟩ := density_power_upper hα
  refine ⟨C, hC, ?_⟩
  intro X n hX hL hH r s hr hs w
  rw [retained_eq_density n w r s hr hs]
  exact h X n hX hL hH r s

#print axioms ChenSixDensityUpper39.retained_power_upper
#print axioms ChenSixDensityUpper39.density_power_upper
#print axioms ChenSixDensityUpper39.density_le_collision_product
#print axioms ChenSixDensityUpper39.roots_except_local
#print axioms ChenSixDensityUpper39.full_card_of_no_collision

end ChenSixDensityUpper39

