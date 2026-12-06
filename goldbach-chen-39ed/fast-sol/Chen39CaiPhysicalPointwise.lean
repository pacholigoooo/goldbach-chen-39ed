import Chen39CaiPointwise
import Mathlib.Data.Nat.Squarefree

namespace Chen39CaiPhysicalPointwise

open Finset Chen39CaiPointwise
open scoped Classical
noncomputable section

def exponent (X p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log (X : ℝ)

def exponents (X m : ℕ) : Finset ℝ := m.primeFactors.image (exponent X)

private theorem exponent_inj {X m : ℕ} (hX : 1 < X) :
    Set.InjOn (exponent X) (m.primeFactors : Set ℕ) := by
  intro p hp r hr he
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
  have hh := (div_left_inj₀ hL.ne').mp he
  exact_mod_cast (Real.strictMonoOn_log.injOn hp' hr' hh)

theorem exponents_card {X m : ℕ} (hX : 1 < X) (hm : Squarefree m) :
    (exponents X m).card = m.primeFactorsList.length := by
  unfold exponents
  rw [card_image_of_injOn (exponent_inj hX), ← Nat.toFinset_factors, List.card_toFinset,
    hm.nodup_primeFactorsList.dedup]

theorem exponents_sum {X m : ℕ} (hX : 1 < X) (hm : Squarefree m) :
    (∑ t ∈ exponents X m, t) = Real.log (m : ℝ) / Real.log (X : ℝ) := by
  rw [exponents, sum_image (exponent_inj hX)]
  simp only [exponent, ← sum_div]
  congr 1
  have hp (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Real.log_prod hp, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]

/-- All fixed rational cuts can be represented by exact integer inequalities.
Equality stays on the greater-or-equal side. -/
theorem exponent_cut_iff {X p u v : ℕ} (hX : 1 < X) (hp : 0 < p) (hv : 0 < v) :
    (u : ℝ) / v ≤ exponent X p ↔ X ^ u ≤ p ^ v := by
  have hx : 0 < (X : ℝ) := by positivity
  have hp' : 0 < (p : ℝ) := by positivity
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hv' : 0 < (v : ℝ) := by positivity
  rw [exponent, le_div_iff₀ hl, div_mul_eq_mul_div, div_le_iff₀ hv', mul_comm (Real.log _) _,
    ← Real.log_pow, ← Real.log_pow, Real.log_le_log_iff (pow_pos hx _) (pow_pos hp' _)]
  exact_mod_cast (show (X : ℝ) ^ u ≤ (p : ℝ) ^ v ↔ X ^ u ≤ p ^ v by norm_cast)

/-- The outer marked-pair edge from the physical square root. -/
theorem pair_edge_iff {X p r : ℕ} (hX : 1 < X) (hp : 0 < p) (hr : 0 < r) :
    exponent X p + 2 * exponent X r ≤ 1 ↔ p * r ^ 2 ≤ X := by
  have hx : 0 < (X : ℝ) := by positivity
  have hp' : 0 < (p : ℝ) := by positivity
  have hr' : 0 < (r : ℝ) := by positivity
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have h : exponent X p + 2 * exponent X r =
      Real.log ((p : ℝ) * (r : ℝ) ^ 2) / Real.log (X : ℝ) := by
    rw [exponent, exponent, Real.log_mul hp'.ne' (pow_pos hr' _).ne', Real.log_pow]
    push_cast
    ring
  rw [h, div_le_iff₀ hl, one_mul, Real.log_le_log_iff (by positivity) hx]
  norm_cast

/-- The cofactor test after both labels have been removed. -/
theorem cofactor_edge_iff {X p r s : ℕ} (hX : 1 < X) (hp : 0 < p) (hr : 0 < r)
    (hs : 0 < s) : 1 ≤ exponent X p + exponent X r + 2 * exponent X s ↔ X ≤ p * r * s ^ 2 := by
  have hx : 0 < (X : ℝ) := by positivity
  have hp' : 0 < (p : ℝ) := by positivity
  have hr' : 0 < (r : ℝ) := by positivity
  have hs' : 0 < (s : ℝ) := by positivity
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have h : exponent X p + exponent X r + 2 * exponent X s =
      Real.log ((p : ℝ) * (r : ℝ) * (s : ℝ) ^ 2) / Real.log (X : ℝ) := by
    unfold exponent
    rw [Real.log_mul (mul_pos hp' hr').ne' (pow_pos hs' _).ne', Real.log_mul hp'.ne' hr'.ne',
      Real.log_pow]
    push_cast
    ring
  rw [h, le_div_iff₀ hl, one_mul, Real.log_le_log_iff hx (by positivity)]
  norm_cast

private theorem physical_sum_bounds {X m : ℕ} (hX : 16 ≤ X) (hL : X ≤ 2 * m)
    (hU : m < X) (hm : Squarefree m) :
    3 / 4 ≤ ∑ t ∈ exponents X m, t ∧ (∑ t ∈ exponents X m, t) < 1 := by
  rw [exponents_sum (by omega) hm]
  have hl : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hX' : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hL' : (X : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hL
  have hPow : (X : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := calc
    _ ≤ (X : ℝ) ^ 4 / 16 := by
      have hh := mul_le_mul_of_nonneg_left hX' (by positivity : 0 ≤ (X : ℝ) ^ 3)
      nlinarith only [hh]
    _ = ((X : ℝ) / 2) ^ 4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hL']) _
  have hLogPow := Real.log_le_log (by positivity) hPow
  rw [Real.log_pow, Real.log_pow] at hLogPow
  have hLogLT : Real.log (m : ℝ) < Real.log (X : ℝ) :=
    Real.log_lt_log hm' (by exact_mod_cast hU)
  exact ⟨(le_div_iff₀ hl).mpr (by norm_num at hLogPow; linarith only [hLogPow]),
    (div_lt_iff₀ hl).mpr (by simpa only [one_mul] using hLogLT)⟩

theorem pointwise_original_right {X q : ℕ} {D : ℝ} (hX : 32 ≤ X)
    (hq : q ∈ Ioc (5 * X / 6) (7 * X / 8)) (hD : D ≤ 19 / 40)
    (hSq : Squarefree (q + 2)) (hCut : ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13)
    (budget : ℕ) :
    let A := exponents X (q + 2)
    let k := (q + 6).primeFactorsList.length
    positive D A ≤ debit D A + 4 * indicator ((q + 2).primeFactorsList.length ≤ 2 ∧ k ≤ budget) +
      indicator (budget < k) * tail A := by
  intro A k
  obtain ⟨hL, hU⟩ := mem_Ioc.mp hq
  have hXL : 1 < X := by omega
  obtain ⟨hWin, hSum⟩ := physical_sum_bounds (show 16 ≤ X by omega)
    (show X ≤ 2 * (q + 2) by omega) (show q + 2 < X by omega) hSq
  have hLow : ∀ t ∈ A, a ≤ t := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have he := (exponent_cut_iff (u := 1) hXL (Nat.prime_of_mem_primeFactors hr).pos
      (show 0 < 13 by decide)).mpr (by simpa only [pow_one] using hCut r hr)
    exact he
  have hr := pointwise_bound hD hLow hWin hSum k budget
  rw [exponents_card hXL hSq] at hr
  exact hr

def logMass (Q : Finset ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑ q ∈ Q, Real.log (q : ℝ) * (w q : ℝ)

/-- The finite counting inequality in the logarithmic normalization used by
ordinary prime BV. All tuples and companion tails retain the same q. -/
theorem log_weighted_original_right {X : ℕ} {D : ℝ} (hX : 32 ≤ X) (hD : D ≤ 19 / 40)
    (Q : Finset ℕ) (hWindow : Q ⊆ Ioc (5 * X / 6) (7 * X / 8))
    (hSq : ∀ q ∈ Q, Squarefree (q + 2))
    (hCut : ∀ q ∈ Q, ∀ r ∈ (q + 2).primeFactors, X ≤ r ^ 13) (budget : ℕ) :
    let E (q : ℕ) := exponents X (q + 2)
    let Good (q : ℕ) := (q + 2).primeFactorsList.length ≤ 2 ∧ (q + 6).primeFactorsList.length ≤ budget
    let Bad (q : ℕ) := indicator (budget < (q + 6).primeFactorsList.length) * tail (E q)
    logMass Q (fun q => positive D (E q)) ≤ logMass Q (fun q => debit D (E q)) +
      logMass Q Bad + 4 * Real.log (X : ℝ) * ((Q.filter Good).card : ℝ) := by
  intro E Good Bad
  have hLogNN (q : ℕ) (hq : q ∈ Q) : 0 ≤ Real.log (q : ℝ) := by
    have hp := (mem_Ioc.mp (hWindow hq)).1
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hLogUp (q : ℕ) (hq : q ∈ Q) : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := by
    have hp := mem_Ioc.mp (hWindow hq)
    exact Real.log_le_log (by exact_mod_cast (show 0 < q by omega))
      (by exact_mod_cast (show q ≤ X by omega))
  have hPoint (q : ℕ) (hq : q ∈ Q) : (positive D (E q) : ℝ) ≤
      (debit D (E q) : ℝ) + (Bad q : ℝ) + 4 * (indicator (Good q) : ℝ) := by
    have h := pointwise_original_right hX (hWindow hq) hD (hSq q hq) (hCut q hq) budget
    have hh : positive D (E q) ≤ debit D (E q) + Bad q + 4 * indicator (Good q) := by
      dsimp only at h
      exact h.trans_eq (by dsimp [E, Good, Bad]; ac_rfl)
    exact_mod_cast hh
  have hGood : (∑ q ∈ Q, Real.log (q : ℝ) * (indicator (Good q) : ℝ)) ≤
      Real.log (X : ℝ) * ((Q.filter Good).card : ℝ) := calc
    _ = ∑ q ∈ Q.filter Good, Real.log (q : ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro q _
      by_cases h : Good q
      · rw [show indicator (Good q) = 1 from ite_eq_left h, ite_eq_left h, Nat.cast_one, mul_one]
      · rw [show indicator (Good q) = 0 from ite_eq_right h, ite_eq_right h, Nat.cast_zero, mul_zero]
    _ ≤ ∑ _q ∈ Q.filter Good, Real.log (X : ℝ) :=
      sum_le_sum (fun q hq => hLogUp q (mem_filter.mp hq).1)
    _ = _ := by simp [mul_comm]
  unfold logMass
  calc
    _ ≤ ∑ q ∈ Q, Real.log (q : ℝ) *
        ((debit D (E q) : ℝ) + (Bad q : ℝ) + 4 * (indicator (Good q) : ℝ)) :=
      sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (hPoint q hq) (hLogNN q hq))
    _ = (∑ q ∈ Q, Real.log (q : ℝ) * (debit D (E q) : ℝ)) +
        (∑ q ∈ Q, Real.log (q : ℝ) * (Bad q : ℝ)) +
        4 * (∑ q ∈ Q, Real.log (q : ℝ) * (indicator (Good q) : ℝ)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := add_le_add le_rfl (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGood (by norm_num))

#print axioms exponent_cut_iff
#print axioms pair_edge_iff
#print axioms cofactor_edge_iff
#print axioms pointwise_original_right
#print axioms log_weighted_original_right

end
end Chen39CaiPhysicalPointwise
