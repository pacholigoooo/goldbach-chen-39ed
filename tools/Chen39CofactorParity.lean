import Chen39CofactorChenSquarefree
import Chen39LeftUpperAP
import Chen39SparseAPTransfer
import ChenSquarefreeOmegaBound
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-! Exact prime, semiprime, and triple weights on the same genuine
    squarefree cofactor candidates. -/

namespace Chen39CofactorParity

open Finset Filter ArithmeticFunction ChenSquareSample ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39ExplicitFourier
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39LeftUpperAP Chen39SparseAPTransfer
open scoped Classical

open private ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega from ChenSquarefreeOmegaBound

noncomputable def paritySign (t : ℕ) : ℝ := (liouville t : ℝ)

noncomputable def twoSelection (t : ℕ) : ℝ :=
  if t.primeFactorsList.length = 2 then 1 else 0

noncomputable def primeSelection (t : ℕ) : ℝ :=
  if t.Prime then 1 else 0

noncomputable def p2Selection (t : ℕ) : ℝ :=
  if t.primeFactorsList.length ≤ 2 then 1 else 0

private theorem sign_of_factor_count {t k : ℕ} (h : 0 < t) (hk : t.primeFactorsList.length = k) :
    paritySign t = (-1 : ℝ)^k := by
  unfold paritySign
  rw [liouville_apply h.ne']
  change (((-1 : ℤ)^t.primeFactorsList.length : ℤ) : ℝ) = _
  rw [hk]
  rw [Int.cast_pow, Int.cast_neg]
  norm_num

private theorem omega_cases {t : ℕ} (ht : 1 < t) (hΩ : t.primeFactorsList.length ≤ 3) :
    t.primeFactorsList.length = 1 ∨ t.primeFactorsList.length = 2 ∨ t.primeFactorsList.length = 3 := by
  have h₀ : 0 < t.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr ht
  omega

/-- On the `P₃` range the even-parity part consists precisely of the
    semiprimes. Prime values share the negative sign of triples. -/
theorem semiprime_selection_eq {t : ℕ} (ht : 1 < t) (hΩ : t.primeFactorsList.length ≤ 3) :
    twoSelection t = (1 + paritySign t) / 2 := by
  rcases omega_cases ht hΩ with h | h | h <;>
    norm_num [twoSelection, h, sign_of_factor_count (zero_lt_one.trans ht) h]

theorem p2_selection_eq {t : ℕ} (ht : 1 < t) (hΩ : t.primeFactorsList.length ≤ 3) :
    p2Selection t = (1 + paritySign t) / 2 + primeSelection t := by
  rw [← semiprime_selection_eq ht hΩ]
  have hP : t.Prime ↔ t.primeFactorsList.length = 1 := cardFactors_eq_one_iff_prime.symm
  rcases omega_cases ht hΩ with h | h | h <;> norm_num [twoSelection, primeSelection, p2Selection, hP, h]

theorem sign_eq_moebius {t : ℕ} (hSF : Squarefree t) : paritySign t = (moebius t : ℝ) := by
  simp only [paritySign, liouville_apply hSF.ne_zero, moebius_apply_of_squarefree hSF]

/-- The divisor count resolves the remaining ambiguity between prime
    values and triples of distinct primes. -/
theorem prime_and_p2_selection_eq_tau {t : ℕ} (ht : 1 < t) (hSF : Squarefree t)
    (hΩ : t.primeFactorsList.length ≤ 3) :
    primeSelection t = (6 - 2 * paritySign t - (t.divisors.card : ℝ)) / 6 ∧
    p2Selection t = (9 + paritySign t - (t.divisors.card : ℝ)) / 6 := by
  have hTau : t.divisors.card = 2^t.primeFactorsList.length :=
    ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega hSF
  have hP : t.Prime ↔ t.primeFactorsList.length = 1 := cardFactors_eq_one_iff_prime.symm
  rw [hTau]
  rcases omega_cases ht hΩ with h | h | h <;>
    norm_num [primeSelection, p2Selection, hP, h, sign_of_factor_count (zero_lt_one.trans ht) h]

theorem cofactor_factor_properties {X Z q : ℕ} (hq : q ∈ cofactorRight X Z) :
    1 < q + 6 ∧ (q + 6).primeFactorsList.length ≤ 3 ∧ Squarefree (q + 6) := by
  obtain ⟨_, _, _, _, hΩ, hSF, _⟩ := mem_filter.mp hq
  refine ⟨by omega, hΩ, hSF.squarefree_of_dvd ?_⟩
  unfold Chen39OneSidedSquarefree.rightProduct
  exact (dvd_mul_right (q + 6) (q + 8)).trans (dvd_mul_left _ _)

noncomputable def evenCofactor (X Z : ℕ) : Finset ℕ :=
  (cofactorRight X Z).filter fun q => (q + 6).primeFactorsList.length = 2

noncomputable def signedCofactorWeight (X Z q : ℕ) : ℝ :=
  rightWeight (scale X) (cofactorRight X Z) q * paritySign (q + 6)

theorem even_weight_eq (X Z q : ℕ) :
    rightWeight (scale X) (evenCofactor X Z) q =
      (rightWeight (scale X) (cofactorRight X Z) q + signedCofactorWeight X Z q) / 2 := by
  by_cases hq : q ∈ cofactorRight X Z
  · obtain ⟨hT,hΩ,_⟩ := cofactor_factor_properties hq
    have he := semiprime_selection_eq hT hΩ
    have hW : rightWeight (scale X) (cofactorRight X Z) q = Real.log ((3 * scale X : ℕ) : ℝ) :=
      ite_eq_left hq
    unfold signedCofactorWeight
    rw [hW, ← mul_one_add, mul_div_assoc, ← he]
    by_cases h : (q + 6).primeFactorsList.length = 2
    · simp [rightWeight, evenCofactor, twoSelection, hq, h]
    · simp [rightWeight, evenCofactor, twoSelection, h]
  · have hno : q ∉ evenCofactor X Z := fun h => hq (mem_filter.mp h).1
    simp [signedCofactorWeight, rightWeight, hq, hno]

theorem ap_even_eq {A : Finset ℕ} {T w : ℕ} (hw : 2 ≤ w)
    (hA : ∀ q ∈ A, q ≤ T) (X Z b Q : ℕ) :
    apTest A w b Q T (rightWeight (scale X) (evenCofactor X Z)) =
      (apTest A w b Q T (rightWeight (scale X) (cofactorRight X Z)) +
        apTest A w b Q T (signedCofactorWeight X Z)) / 2 := by
  simp only [ap_test_exact hw hA, even_weight_eq]
  simp_rw [← mul_div_assoc, mul_add]
  rw [← sum_div, sum_add_distrib]

/-- The actual analytic input for semiprimes is a lower bound on this
    signed test on sparse subsets of the physical target window. -/
noncomputable def parityDeficit (X Z w b Q T : ℕ) (m₀ θ : ℝ) : ℝ :=
  let A := rowLine (scale X) T 1 0 0
  (m₀ / 2) * (apTest A w b Q T (signedCofactorWeight X Z) +
    (1 - θ) * apTest A w b Q T (rightWeight (scale X) (cofactorRight X Z)))

theorem semiprime_exceptions_of_signed_lower_tail {X Z Q b W K H : ℕ}
    {η τ c₀ C δ θ t : ℝ} {G : Finset ℕ}
    (hBlock : RankedBlock (scale X) Q b W K η τ c₀ C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (ht : 0 < t) (hH : 0 < H) (hG : G ⊆ range (4 * scale X + 1))
    (hSmall : ((scale X : ℝ) ^ (1 - QuantRowsToJoint39Auxiliary.savingExponent (rankAlpha Q)))^2 *
      ((scale X : ℝ) * Real.log ((3 * scale X : ℕ) : ℝ)^2) < (H : ℝ) * t^2)
    (hMargin : ∀ T ∈ G,
      let N := scale X
      let w := smallCut (3 * N) Q
      let m₀ := modelScalar (3 * N) Q η τ
      let R := rightWeight N (cofactorRight X Z)
      2 * t + 2 * lineDebit N T 1 0 0 (canonicalDebit N Q b η C δ) R ≤
        (θ * m₀ / 2) * apTest (rowLine N T 1 0 0) w b Q T R)
    (hSparse : ∀ S ⊆ G, S.card = H → -(H : ℝ) * t ≤ ∑ T ∈ S,
      parityDeficit X Z (smallCut (3 * scale X) Q) b Q T (modelScalar (3 * scale X) Q η τ) θ) :
    (G.filter (fun T => rowPair T 1 0 0 (canonicalGenuine (scale X) Q)
      (rightWeight (scale X) (evenCofactor X Z)) = 0)).card < H := by
  let N := scale X
  let w := smallCut (3 * N) Q
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let m₀ := modelScalar (3 * N) Q η τ
  let R := rightWeight N (cofactorRight X Z)
  let E := rightWeight N (evenCofactor X Z)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hw : 2 ≤ w := (by decide : 2 ≤ 3).trans ((le_max_right W 3).trans hBlock.small.lower)
  have hEsub : evenCofactor X Z ⊆ cofactorRight X Z := filter_subset ..
  have hEout := right_weight_out (hEsub.trans (cofactor_right_block X Z))
  have hDominance (q : ℕ) : 0 ≤ E q ∧ E q ≤ 1 * R q := by
    refine ⟨(right_weight_bounds _ _ q).1, ?_⟩
    by_cases hq : q ∈ evenCofactor X Z
    · simp only [E, R, rightWeight, ite_eq_left hq, ite_eq_left (hEsub hq), one_mul, le_rfl]
    · simp only [E, rightWeight, ite_eq_right hq, one_mul]
      exact (right_weight_bounds _ _ q).1
  have hEnergy := canonical_row_error_energy (c := 0) hBlock (show 0 < (1 : ℕ) by decide)
    (show 0 < (1 : ℕ) by decide) hL hEout
    (fun q _ => (abs_of_nonneg (right_weight_bounds N (evenCofactor X Z) q).1).trans_le
      (right_weight_bounds N (evenCofactor X Z) q).2)
  refine sparse_dual_card hG ht hH ?_ hSparse hEnergy hSmall
  intro T hT
  have hTrue := true_row_lower_of_ap (T := T) (d := 1) (a := 0) (c := 0) hBlock hC hδ hEout hDominance
  dsimp only at hTrue
  have hAp := ap_even_eq (A := rowLine N T 1 0 0) hw (fun q hq => (mem_rowLine.mp hq).1) X Z b Q
  change apTest (rowLine N T 1 0 0) w b Q T E = _ at hAp
  rw [show rightWeight (scale X) (evenCofactor X Z) = E by rfl, hAp, mul_one] at hTrue
  have hM := hMargin T hT
  dsimp only at hM
  unfold parityDeficit
  dsimp only
  linarith only [hM, hTrue]

#print axioms semiprime_selection_eq
#print axioms prime_and_p2_selection_eq_tau
#print axioms ap_even_eq
#print axioms semiprime_exceptions_of_signed_lower_tail

end Chen39CofactorParity
