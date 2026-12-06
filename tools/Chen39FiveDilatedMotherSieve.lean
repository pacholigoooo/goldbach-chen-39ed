import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate
import Chen39CaiPhysicalPointwise

/-! Finite ingredients for retaining the small affine sieve in the two Chen switches. -/

namespace Chen39FiveDilatedMotherSieve

open Finset
open scoped BigOperators

/-- The Selberg divisor sum on a finite set of primes. The lemmas only require
that the positive integer labels are disjoint and that their local weights are nonnegative. -/
noncomputable def divisorSum (S : Finset ℕ) (D : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ A ∈ S.powerset, if (∏ p ∈ A, p) < D then ∏ p ∈ A, g p else 0

private theorem divisorSum_nonneg (S : Finset ℕ) (D : ℕ) (g : ℕ → ℝ)
    (hg : ∀ p, 0 ≤ g p) : 0 ≤ divisorSum S D g := by
  apply sum_nonneg
  intro A _
  split_ifs
  · exact prod_nonneg fun p _ => hg p
  · exact le_rfl

private theorem divisorSum_insert_le (S : Finset ℕ) (D p : ℕ) (g : ℕ → ℝ)
    (hp : p ∉ S) (hp₁ : 1 ≤ p) (hg : ∀ p, 0 ≤ g p) :
    divisorSum (insert p S) D g ≤ (1 + g p) * divisorSum S D g := by
  unfold divisorSum
  rw [sum_powerset_insert hp, add_mul, one_mul, mul_sum]
  apply add_le_add_right
  exact sum_le_sum fun A hA => by
    have hn : p ∉ A := fun h => hp (mem_powerset.mp hA h)
    rw [prod_insert hn, prod_insert hn]
    by_cases h : p * (∏ a ∈ A, a) < D
    · have h' : (∏ a ∈ A, a) < D := (Nat.le_mul_of_pos_left _ hp₁).trans_lt h
      rw [ite_eq_left h, ite_eq_left h']
    · rw [ite_eq_right h]
      apply mul_nonneg (hg p)
      split_ifs
      · exact prod_nonneg fun r _ => hg r
      · exact le_rfl

theorem divisorSum_split_le (small large : Finset ℕ) (D : ℕ) (g : ℕ → ℝ)
    (hdis : Disjoint small large) (hpos : ∀ p ∈ small, 1 ≤ p)
    (hg : ∀ p, 0 ≤ g p) :
    divisorSum (small ∪ large) D g ≤ (∏ p ∈ small, (1 + g p)) * divisorSum large D g := by
  induction small using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hd := disjoint_insert_left.mp hdis
      have hp' : p ∉ S ∪ large := by simpa [hp] using hd.1
      rw [insert_union, prod_insert hp, mul_assoc]
      exact (divisorSum_insert_le _ _ _ _ hp' (hpos p (mem_insert_self p S)) hg).trans
        (mul_le_mul_of_nonneg_left (ih hd.2 fun q hq => hpos q (mem_insert_of_mem hq))
          (by linarith only [hg p]))

/-- Removing small primes from the Selberg denominator costs at most the exact
inverse of their old density. The union weight can be supplied by a separate sieve. -/
theorem inv_divisorSum_split_le (small large : Finset ℕ) (D : ℕ) (h : ℕ → ℝ)
    (hdis : Disjoint small large) (hpos : ∀ p ∈ small, 1 ≤ p) (hD : 1 < D)
    (h₀ : ∀ p, 0 ≤ h p) (h₁ : ∀ p, h p < 1) :
    1 / divisorSum large D (fun p => h p / (1 - h p)) ≤
      (1 / divisorSum (small ∪ large) D (fun p => h p / (1 - h p))) /
        (∏ p ∈ small, (1 - h p)) := by
  let g : ℕ → ℝ := fun p => h p / (1 - h p)
  have hg (p : ℕ) : 0 ≤ g p := div_nonneg (h₀ p) (by linarith only [h₁ p])
  have hG (S : Finset ℕ) : 0 < divisorSum S D g := by
    have hsub : {∅} ⊆ S.powerset := singleton_subset_iff.mpr (mem_powerset.mpr (empty_subset S))
    have hle : (1 : ℝ) ≤ divisorSum S D g := by
      simpa [divisorSum, hD] using
        (sum_le_sum_of_subset_of_nonneg (f := fun A : Finset ℕ =>
          if (∏ p ∈ A,p) < D then ∏ p ∈ A,g p else 0) hsub
          (fun A _ _ => by
            split_ifs
            · exact prod_nonneg fun r _ => hg r
            · exact le_rfl))
    linarith
  have hV : 0 < ∏ p ∈ small, (1 - h p) := prod_pos fun p _ => sub_pos.mpr (h₁ p)
  have hprod : (∏ p ∈ small, (1 + g p)) * (∏ p ∈ small, (1 - h p)) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p _ => ?_
    dsimp [g]
    field_simp [ne_of_gt (sub_pos.mpr (h₁ p))]
    ring
  have hp := mul_le_mul_of_nonneg_right (divisorSum_split_le small large D g hdis hpos hg) hV.le
  have hle : divisorSum (small ∪ large) D g * (∏ p ∈ small, (1 - h p)) ≤ divisorSum large D g := by
    simpa only [mul_right_comm _ (divisorSum large D g), hprod, one_mul] using hp
  change 1 / divisorSum large D g ≤ (1 / divisorSum (small ∪ large) D g) / _
  rw [div_div]
  exact one_div_le_one_div_of_le (mul_pos (hG _) hV) hle

/-- The physical length increase in the reverse switch is cancelled by its wheel totient. -/
theorem affine_wheel_totient : Nat.totient (5 * 210) = 5 * Nat.totient 210 := by
  exact Nat.totient_mul_of_dvd (by decide)

/-- Using the integer row avoids division and the truncated subtraction at the left endpoint. -/
theorem reverse_residue_row (v a : ℤ) :
    (1050 : ℤ) ∣ (5*v-2) - (5*a-2) ↔ (210 : ℤ) ∣ v-a := by
  rw [show (5*v-2)-(5*a-2) = 5*(v-a) by ring, show (1050 : ℤ) = 5*210 by norm_num]
  exact mul_dvd_mul_iff_left (by norm_num)

private theorem small_cast_ne {ell n : ℕ} (hn : 0 < n) (h : n < ell) : (n : ZMod ell) ≠ 0 :=
  fun hzero => (not_le_of_gt h) (Nat.le_of_dvd hn (ZMod.natCast_eq_zero_iff _ _ |>.mp hzero))

private theorem card_three_roots {α : Type*} [DecidableEq α] (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a,b,c} : Finset α).card = 3 := by
  rw [card_insert_of_notMem (show a ∉ ({b,c} : Finset α) by simp [hab,hac]),
    card_insert_of_notMem (show b ∉ ({c} : Finset α) by simp [hbc]),card_singleton]

/-- In the prime, adjacent-product, and affine-product coordinates the
high sieve has the same three distinct roots. -/
theorem high_root_counts {ell : ℕ} [Fact ell.Prime] (h7 : 7 < ell) :
    ({0,-2,2/5} : Finset (ZMod ell)).card = 3 ∧
    ({0,2,12/5} : Finset (ZMod ell)).card = 3 ∧
    ({0,-2,-12} : Finset (ZMod ell)).card = 3 := by
  have h₂ : (2 : ZMod ell) ≠ 0 := by
    simpa using (small_cast_ne (n := 2) (by decide) (by omega : 2 < ell))
  have h₃ : (3 : ZMod ell) ≠ 0 := by
    simpa using (small_cast_ne (n := 3) (by decide) (by omega : 3 < ell))
  have h₅ : (5 : ZMod ell) ≠ 0 := by
    simpa using (small_cast_ne (n := 5) (by decide) (by omega : 5 < ell))
  have h₁₂ : (12 : ZMod ell) ≠ 0 := by
    rw [show (12 : ZMod ell) = 3*2*2 by ring]
    exact mul_ne_zero (mul_ne_zero h₃ h₂) h₂
  refine ⟨card_three_roots _ _ _ ?_ ?_ ?_,card_three_roots _ _ _ ?_ ?_ ?_,
    card_three_roots _ _ _ ?_ ?_ ?_⟩
  · exact (neg_ne_zero.mpr h₂).symm
  · exact (div_ne_zero h₂ h₅).symm
  · intro he
    have hh := (eq_div_iff h₅).mp he
    apply h₁₂
    calc
      12 = 2 - (-2 : ZMod ell)*5 := by ring
      _ = 0 := by rw [hh, sub_self]
  · exact h₂.symm
  · exact (div_ne_zero h₁₂ h₅).symm
  · intro he
    have hh := (eq_div_iff h₅).mp he
    apply h₂
    calc
      2 = 12 - (2 : ZMod ell)*5 := by ring
      _ = 0 := by rw [hh, sub_self]
  · exact (neg_ne_zero.mpr h₂).symm
  · exact (neg_ne_zero.mpr h₁₂).symm
  · intro he
    apply mul_ne_zero h₂ h₅
    calc
      (2 : ZMod ell)*5 = (-2 : ZMod ell) - (-12) := by ring
      _ = 0 := sub_eq_zero.mpr he

/-- Each switched coordinate removes its own zero root when one restricts
the distribution theorem to units. -/
theorem local_conditioning (ell nu : ℝ) (h₀ : ell ≠ 0) (h₁ : ell ≠ 1) :
    (1 - 1/ell) * (1 - (nu-1)/(ell-1)) = 1 - nu/ell := by
  field_simp [h₀,sub_ne_zero.mpr h₁]
  ring

theorem affine_root_card {F : Type*} [Field F] [DecidableEq F]
    (R : Finset F) {a : F} (b : F) (ha : a ≠ 0) :
    (R.image (fun v => a*v+b)).card = R.card := by
  refine card_image_of_injOn fun v _ w _ hw => ?_
  exact mul_left_cancel₀ ha (add_right_cancel hw)

/-- Multiplying the lower high score by the upper low weight may require a
debit, since the high score can be negative. -/
theorem split_sieve_bounds {ι₀ ι₁ L₀ U₀ L₁ U₁ : ℝ}
    (h₀ : 0 ≤ ι₀) (h₁ : 0 ≤ ι₁) (hL₀ : L₀ ≤ ι₀) (hU₀ : ι₀ ≤ U₀)
    (hL₁ : L₁ ≤ ι₁) (hU₁ : ι₁ ≤ U₁) :
    U₀*L₁-(U₀-L₀)*U₁ ≤ ι₀*ι₁ ∧ ι₀*ι₁ ≤ U₀*U₁ := by
  refine ⟨?_,mul_le_mul hU₀ hU₁ h₁ (h₀.trans hU₀)⟩
  have h₀' := mul_le_mul_of_nonneg_left hL₁ (h₀.trans hU₀)
  have h₁' := mul_le_mul_of_nonneg_left hU₁ (sub_nonneg.mpr (hL₀.trans hU₀))
  have h₂' := mul_le_mul_of_nonneg_right hL₀ h₁
  linarith only [h₀',h₁',h₂']

open Chen39CaiPointwise (positive debit tail indicator)
open Chen39CaiPhysicalPointwise (exponent exponents exponents_card exponent_cut_iff)
open private Chen39CaiPhysicalPointwise.physical_sum_bounds from Chen39CaiPhysicalPointwise
open scoped Classical

/-- The corrected Chen score works for the affine companion on the same
physical point. Only the factor count of the companion enters the score. -/
theorem pointwise_mother {N v : ℕ} {D : ℝ} (hN : 8 ≤ N) (hv : v ∈ Ioc N (2*N))
    (hD : D ≤ 19/40) (hSq : Squarefree (v+2))
    (hCut : ∀ r ∈ (v+2).primeFactors, 2*N+3 ≤ r^13) (K : ℕ) :
    let A := exponents (2*N+3) (v+2)
    let k := (5*v-2).primeFactorsList.length
    positive D A ≤ debit D A + 4*indicator ((v+2).primeFactorsList.length ≤ 2 ∧ k ≤ K) +
      indicator (K < k)*tail A := by
  intro A k
  obtain ⟨hL,hU⟩ := mem_Ioc.mp hv
  have hx : 1 < 2*N+3 := by omega
  obtain ⟨hW,hTot⟩ := Chen39CaiPhysicalPointwise.physical_sum_bounds
    (show 16 ≤ 2*N+3 by omega) (show 2*N+3 ≤ 2*(v+2) by omega)
    (show v+2 < 2*N+3 by omega) hSq
  have hLow : ∀ t ∈ A, Chen39CaiPointwise.a ≤ t := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have h := (exponent_cut_iff (u := 1) hx (Nat.prime_of_mem_primeFactors hr).pos
      (by decide : 0 < 13)).mpr (by simpa only [pow_one] using hCut r hr)
    exact h
  have h := Chen39CaiPointwise.pointwise_bound hD hLow hW hTot k K
  rw [exponents_card hx hSq] at h
  exact h

/-- A positive net score counts the affine stock for any outer mask on v.
An analytic lower bound for the signed score is the only remaining input. -/
theorem mother_count_of_scores {N : ℕ} {D C : ℝ} (hN : 8 ≤ N) (hD : D ≤ 19/40)
    (A : Finset ℕ) (hI : A ⊆ Ioc N (2*N)) (hsf : ∀ v ∈ A, Squarefree (v+2))
    (hCut : ∀ v ∈ A, ∀ r ∈ (v+2).primeFactors, 2*N+3 ≤ r^13) (K : ℕ)
    (hNet : let ex (v : ℕ) := exponents (2*N+3) (v+2)
      C ≤ (∑ v ∈ A, (positive D (ex v) : ℝ)) - (∑ v ∈ A, (debit D (ex v) : ℝ)) -
        (∑ v ∈ A, ((indicator (K < (5*v-2).primeFactorsList.length) * tail (ex v) : ℕ) : ℝ))) :
    C / 4 ≤ ((A.filter (fun v => (v+2).primeFactorsList.length ≤ 2 ∧
      (5*v-2).primeFactorsList.length ≤ K)).card : ℝ) := by
  let ex (v : ℕ) := exponents (2*N+3) (v+2)
  let Good (v : ℕ) := (v+2).primeFactorsList.length ≤ 2 ∧ (5*v-2).primeFactorsList.length ≤ K
  let Bad (v : ℕ) := indicator (K < (5*v-2).primeFactorsList.length) * tail (ex v)
  have h := sum_le_sum (s := A) (f := fun v => (positive D (ex v) : ℝ))
    (g := fun v => (debit D (ex v) : ℝ) + 4*(indicator (Good v) : ℝ) + (Bad v : ℝ))
    (fun v hv => by exact_mod_cast (pointwise_mother hN (hI hv) hD (hsf v hv) (hCut v hv) K))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hCard : (∑ v ∈ A, (indicator (Good v) : ℝ)) = ((A.filter Good).card : ℝ) := by
    calc
      _ = ∑ v ∈ A.filter Good, (1 : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : Good v
        · have h : (v+2).primeFactorsList.length ≤ 2 ∧ (5*v-2).primeFactorsList.length ≤ K := hv
          rw [show indicator (Good v) = 1 from ite_eq_left hv,Nat.cast_one,ite_eq_left h]
        · have h : ¬ ((v+2).primeFactorsList.length ≤ 2 ∧ (5*v-2).primeFactorsList.length ≤ K) := hv
          rw [show indicator (Good v) = 0 from ite_eq_right hv,Nat.cast_zero,ite_eq_right h]
      _ = _ := by simp
  rw [hCard] at h
  change C ≤ (∑ v ∈ A, (positive D (ex v) : ℝ)) - (∑ v ∈ A, (debit D (ex v) : ℝ)) -
    (∑ v ∈ A, (Bad v : ℝ)) at hNet
  change C/4 ≤ ((A.filter Good).card : ℝ)
  linarith only [h,hNet]

#print axioms divisorSum_split_le
#print axioms inv_divisorSum_split_le
#print axioms affine_wheel_totient
#print axioms reverse_residue_row
#print axioms high_root_counts
#print axioms local_conditioning
#print axioms affine_root_card
#print axioms split_sieve_bounds
#print axioms pointwise_mother
#print axioms mother_count_of_scores

end Chen39FiveDilatedMotherSieve
