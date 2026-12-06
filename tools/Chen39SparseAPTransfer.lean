import Chen39LeftUpperAP

/-!
# A sparse one-sided arithmetic-progression criterion

The only Fourier norm used here is the certified residual on the left.
The true right weights enter through a signed progression test on target
sets of one prescribed cardinality.
-/

namespace Chen39SparseAPTransfer

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39DebitBudget
open Chen39LeftUpperAP
open scoped Classical

/-- The debit is charged along the original physical row. Its reference
    is the upper envelope of the nonnegative true right weight. -/
noncomputable def lineDebit (N T d a c : ℕ) (v Ref : ℕ → ℝ) : ℝ :=
  ∑ q ∈ rowLine N T d a c, v (T - q) * Ref q

theorem true_row_lower_of_ap {N Q b W K d a c T : ℕ} {η τ c₀ C δ J : ℝ}
    {R Ref : ℕ → ℝ}
    (hBlock : RankedBlock N Q b W K η τ c₀ C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0)
    (hR : ∀ q, 0 ≤ R q ∧ R q ≤ J * Ref q) :
    let w := smallCut (3 * N) Q
    let m₀ := modelScalar (3 * N) Q η τ
    let A := rowLine N T d a c
    m₀ * apTest A w b Q T R + rowPair T d a c (canonicalU N Q b η τ) R -
      2 * J * lineDebit N T d a c (canonicalDebit N Q b η C δ) Ref ≤
      rowPair T d a c (canonicalGenuine N Q) R := by
  intro w m₀ A
  let ν := canonicalGenuine N Q
  let u := canonicalU N Q b η τ
  let v := canonicalDebit N Q b η C δ
  have hw : 2 ≤ w := by
    have h := (le_max_right W 3).trans hBlock.small.lower
    change 3 ≤ w at h
    omega
  have hUout (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : u p = 0 := by
    simp only [u, canonicalU, onBlock, ite_eq_right hp]
  have hνout (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : ν p = 0 := by
    simp only [ν, canonicalGenuine, onBlock, ite_eq_right hp]
  have hPoint (q : ℕ) (hq : q ∈ A) :
      m₀ * (leftUpper w b Q (T - q) * R q) + u (T - q) * R q -
        2 * (v (T - q) * R q) ≤ ν (T - q) * R q := by
    have hp := (mem_rowLine.mp hq).2.2.1
    have h := mul_le_mul_of_nonneg_right (canonical_left_upper_lower hBlock hC hδ (T - q))
      (hR q).1
    simpa only [leftUpperBlock, onBlock, ite_eq_left hp, sub_mul, add_mul, mul_assoc] using h
  have h := sum_le_sum hPoint
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  rw [← ap_test_exact hw (fun q hq => (mem_rowLine.mp hq).1) b Q R,
    ← rowPair_eq_sum_line hUout hRout, ← rowPair_eq_sum_line hνout hRout] at h
  have hRef : (∑ q ∈ A, v (T - q) * R q) ≤ J * lineDebit N T d a c v Ref := by
    rw [lineDebit, mul_sum]
    apply sum_le_sum
    intro q _
    exact (mul_le_mul_of_nonneg_left (hR q).2 (canonical_debit_nonneg hC hδ)).trans_eq (by ring)
  have hTwice : 2 * (∑ q ∈ A, v (T - q) * R q) ≤ 2 * J * lineDebit N T d a c v Ref := by
    exact (mul_le_mul_of_nonneg_left hRef (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  linarith only [h, hTwice]

/-- Only the residual of the canonical left sieve is Fourier controlled.
    An arbitrary bounded right weight supported in the physical block is
    enough for the squared energy estimate. -/
theorem canonical_row_error_energy {N Q b W K d a c : ℕ} {η τ c₀ C δ L : ℝ}
    {R : ℕ → ℝ} (hBlock : RankedBlock N Q b W K η τ c₀ C δ)
    (hd : 0 < d) (ha : a < d) (hL : 0 ≤ L)
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0)
    (hR : ∀ q ∈ Ioc N (2 * N), |R q| ≤ L) :
    (∑ T ∈ range (4 * N + 1), (rowPair T d a c (canonicalU N Q b η τ) R)^2) ≤
      ((N : ℝ) ^ (1 - QuantRowsToJoint39Auxiliary.savingExponent (rankAlpha Q)))^2 *
        ((N : ℝ) * L^2) := by
  have hUout (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : canonicalU N Q b η τ p = 0 := by
    simp only [canonicalU, onBlock, ite_eq_right hp]
  have h := Chen39SignedFourier.weighted_error_l2 (b := c) hd ha (by positivity) hL
    (show (0 : ℝ) ≤ 1 by norm_num) hUout hRout hBlock.fourier hR
    (fun _ _ => show |(1 : ℝ)| ≤ 1 by simp)
  simpa only [Chen39SignedFourier.weightedRowError, rowPair, mul_one] using h

/-- The arithmetic-progression test on a nonnegative model dominates its
    exact two-form sieve convolution. -/
theorem model_row_le_ap {N T w b Q d a c : ℕ} {m₀ : ℝ} {R : ℕ → ℝ}
    (hw : 2 ≤ w) (hm : 0 ≤ m₀)
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0) (hR : ∀ q, 0 ≤ R q) :
    rowPair T d a c (fun p => m₀ * roughWeight (2 * N) w p) R ≤
      m₀ * apTest (rowLine N T d a c) w b Q T R := by
  have hOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : m₀ * roughWeight (2 * N) w p = 0 := by
    rw [rough_on_block, onBlock, ite_eq_right hp, mul_zero]
  rw [rowPair_eq_sum_line hOut hRout, ap_test_exact hw (fun q hq => (mem_rowLine.mp hq).1), mul_sum]
  apply sum_le_sum
  intro q hq
  have hp := (mem_rowLine.mp hq).2.2.1
  rw [rough_on_block, onBlock, ite_eq_left hp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (left_clean_le_upper hw b Q (T - q)) hm) (hR q)).trans_eq (by ring)

/-- The one-sided test only concerns subsets of size `H`. The error
    energy is allowed on the entire window. -/
theorem sparse_dual_card {G W : Finset ℕ} {H : ℕ} {t B : ℝ}
    {A D E : ℕ → ℝ} (hGW : G ⊆ W) (ht : 0 < t) (hH : 0 < H)
    (hCompare : ∀ T ∈ G, 2 * t + D T + E T ≤ A T)
    (hSparse : ∀ S ⊆ G, S.card = H → -(H : ℝ) * t ≤ ∑ T ∈ S, D T)
    (hEnergy : (∑ T ∈ W, (E T)^2) ≤ B) (hSmall : B < (H : ℝ) * t^2) :
    (G.filter (fun T => A T = 0)).card < H := by
  by_contra! hFail
  obtain ⟨S, hS, hCard⟩ := exists_subset_card_eq hFail
  have hSG := hS.trans (filter_subset ..)
  have hLocal : ∑ T ∈ S, (2 * t + D T + E T) ≤ 0 := by
    simpa only [sum_const_zero] using sum_le_sum (fun T hT =>
      (hCompare T (hSG hT)).trans_eq (mem_filter.mp (hS hT)).2)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hCard] at hLocal
  have hMinus : (H : ℝ) * t ≤ -(∑ T ∈ S, E T) := by linarith only [hLocal, hSparse S hSG hCard]
  have hSquares : ((H : ℝ) * t)^2 ≤ (∑ T ∈ S, E T)^2 :=
    (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg H) ht.le) hMinus 2).trans_eq (neg_sq _)
  have hCS := sum_mul_sq_le_sq_mul_sq (s := S) (fun _ => (1 : ℝ)) E
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hCard] at hCS
  have hES : (∑ T ∈ S, (E T)^2) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg (hSG.trans hGW) (fun _ _ _ => sq_nonneg _)).trans hEnergy
  have hContra : ((H : ℝ) * t)^2 < ((H : ℝ) * t)^2 := calc
    _ ≤ _ := hSquares.trans (hCS.trans (mul_le_mul_of_nonneg_left hES (Nat.cast_nonneg H)))
    _ < (H : ℝ) * ((H : ℝ) * t^2) := mul_lt_mul_of_pos_left hSmall (Nat.cast_pos.mpr hH)
    _ = _ := by ring
  exact (lt_irrefl _ hContra).elim

/-- The right deficit relative to any reference array. Every summand of
    `apTest` is a signed sum over a single physical progression. -/
noncomputable def testDeficit (N w b Q T d a c : ℕ) (m₀ θ : ℝ) (R Model : ℕ → ℝ) : ℝ :=
  m₀ * (apTest (rowLine N T d a c) w b Q T R -
    θ * apTest (rowLine N T d a c) w b Q T Model)

theorem true_row_exceptions_of_sparse_ap {N Q b W K d a c H : ℕ} {η τ c₀ C δ J L θ t : ℝ}
    {R Ref Model : ℕ → ℝ} {G : Finset ℕ}
    (hBlock : RankedBlock N Q b W K η τ c₀ C δ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hd : 0 < d) (ha : a < d) (hL : 0 ≤ L) (ht : 0 < t) (hH : 0 < H)
    (hG : G ⊆ range (4 * N + 1))
    (hRout : ∀ q, q ∉ Ioc N (2 * N) → R q = 0)
    (hR : ∀ q, 0 ≤ R q ∧ R q ≤ J * Ref q)
    (hRbound : ∀ q ∈ Ioc N (2 * N), |R q| ≤ L)
    (hSmall : ((N : ℝ) ^ (1 - QuantRowsToJoint39Auxiliary.savingExponent (rankAlpha Q)))^2 *
      ((N : ℝ) * L^2) < (H : ℝ) * t^2)
    (hModel : ∀ T ∈ G,
      2 * t + 2 * J * lineDebit N T d a c (canonicalDebit N Q b η C δ) Ref ≤
        θ * modelScalar (3 * N) Q η τ *
          apTest (rowLine N T d a c) (smallCut (3 * N) Q) b Q T Model)
    (hSparse : ∀ S ⊆ G, S.card = H → -(H : ℝ) * t ≤ ∑ T ∈ S,
      testDeficit N (smallCut (3 * N) Q) b Q T d a c (modelScalar (3 * N) Q η τ) θ R Model) :
    (G.filter (fun T => rowPair T d a c (canonicalGenuine N Q) R = 0)).card < H := by
  refine sparse_dual_card (E := fun T => rowPair T d a c (canonicalU N Q b η τ) R)
    hG ht hH ?_ hSparse (canonical_row_error_energy (c := c) hBlock hd ha hL hRout hRbound) hSmall
  intro T hT
  have h := true_row_lower_of_ap (T := T) (d := d) (a := a) (c := c) hBlock hC hδ hRout hR
  dsimp only at h
  apply le_trans _ h
  dsimp only [testDeficit]
  have hM := hModel T hT
  nlinarith only [hM]

#print axioms true_row_lower_of_ap
#print axioms canonical_row_error_energy
#print axioms model_row_le_ap
#print axioms sparse_dual_card
#print axioms true_row_exceptions_of_sparse_ap

end Chen39SparseAPTransfer
