import QuantRowsToJoint39MarkedMain
import QuantRowsToJoint39Intersection

/-! A row having the marked positive model margin yields actual double
failures from the same genuine anchors. Only the affine marker presence is
used on the selected endpoint. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary QuantRowsToJoint39WideWheel
open QuantRowsToJoint39Intersection
open scoped Classical BigOperators Topology
noncomputable section

open private QuantRowsToJoint39Assembly.local_debit_eq from QuantRowsToJoint39Assembly

theorem nonzero_normalized_mark {N q : ℕ} {R S : Finset ℕ} {K : ℝ}
    (h : normalizedMarks N R S K q ≠ 0) :
    ∃ r ∈ R, ∃ s ∈ S, r ∣ q+6 ∧ s ∣ q+8 := by
  by_contra! hNo
  have hz : markCount R S q = 0 := by
    unfold markCount
    apply sum_eq_zero
    intro r hr
    apply sum_eq_zero
    intro s hs
    exact ite_eq_right (fun h => hNo r hr s hs h.1 h.2)
  exact h (by simp [normalizedMarks,hz])

/-- The transfer uses the original exception set for the normalized right
selector and upper weight. Taking the unmarked debit as an upper bound
does not require any new correlation between it and the markers. -/
theorem genuine_overlap_of_marked_margin
    {N T w Y b : ℕ} {R S : Finset ℕ} {ν m u v f U : ℕ → ℝ} {L t K : ℝ}
    (hK : 0 < K) (hYf : f = exactSelector Y)
    (hT : T ≤ 4*N) (hAllowed : compatibleRow T b) (hForced : b % 30 = 17)
    (hR : ∀ q ∈ Ioc N (2*N), ∀ r ∈ R, r.Prime ∧ r < q+6)
    (hS : ∀ q ∈ Ioc N (2*N), ∀ s ∈ S, s.Prime ∧ s ≠ 5 ∧ 5*s < q+8)
    (hCap : ∀ q ∈ Ioc N (2*N), markCount R S q ≤ K)
    (hν : ∀ q, 0 ≤ ν q ∧ ν q ≤ L) (hm : ∀ q, 0 ≤ m q) (hv : ∀ q, 0 ≤ v q)
    (hf : ∀ q, 0 ≤ f q ∧ f q ≤ 1) (hU : ∀ q, f q ≤ U q)
    (hνOut : ∀ q, q ∉ Ioc N (2*N) → ν q = 0)
    (hmOut : ∀ q, q ∉ Ioc N (2*N) → m q = 0)
    (huOut : ∀ q, q ∉ Ioc N (2*N) → u q = 0)
    (hvOut : ∀ q, q ∉ Ioc N (2*N) → v q = 0)
    (hLower : ∀ q, m q + u q - v q ≤ ν q)
    (hSupport : selectedRight T 1050 (leftSlot T b) b ν (exactSelector Y) ⊆ wideJointRight N T w Y b)
    (hGood : T ∉ exceptions N 1050 ν m u
      (fun q => f q * normalizedMarks N R S K q) (fun q => U q * normalizedMarks N R S K q) t)
    (hMargin : 3*t ≤ rowPair T 1050 (leftSlot T b) b m
        (fun q => m q * (f q * normalizedMarks N R S K q)) -
      totalDebit T (rowLine N T 1050 (leftSlot T b) b) ν m u v f U) :
    t ≤ ((doubleFailure (wideJointRight N T w Y b)).card : ℝ) * L^2 := by
  let a := leftSlot T b
  let g := normalizedMarks N R S K
  let f' (q : ℕ) := f q * g q
  let U' (q : ℕ) := U q * g q
  have ha : a < 1050 := Nat.mod_lt _ (by decide)
  have hb : b < 1050 := hAllowed.1
  have hRange (q : ℕ) := normalized_range hK hCap q
  have hf' : ∀ q, 0 ≤ f' q ∧ f' q ≤ 1 := by
    intro q
    exact ⟨mul_nonneg (hf q).1 (hRange q).1,
      (mul_le_mul (hf q).2 (hRange q).2 (hRange q).1 (by norm_num)).trans_eq (by norm_num)⟩
  have hU' : ∀ q, f' q ≤ U' q := fun q =>
    mul_le_mul_of_nonneg_right (hU q) (hRange q).1
  have hCost := marked_debit_le T (rowLine N T 1050 a b) ν m u v f U g
    (fun q => (hν q).1) hm hv (fun q => (hf q).1) hU (fun q => (hRange q).2)
  have hCostEq := QuantRowsToJoint39Assembly.local_debit_eq (T := T) (d := 1050)
    (a := a) (b := b) (f := f') (U := U') hνOut hmOut huOut hvOut
  have hFin := count_of_margin ha hb hT hGood hν hm hf' hU' hLower (by
    change 3*t ≤ rowPair T 1050 a b m (fun q => m q * f' q) - _ - _ - _
    change totalDebit T (rowLine N T 1050 a b) ν m u v f' U' ≤ _ at hCost
    change 3*t ≤ rowPair T 1050 a b m (fun q => m q * f' q) - _ at hMargin
    linarith only [hCost,hCostEq,hMargin])
  have hSub : selectedRight T 1050 a b ν f' ⊆ doubleFailure (wideJointRight N T w Y b) := by
    intro q hq
    obtain ⟨hqT,hbq,haq,hνq,hνp,hF⟩ := mem_selectedRight.mp hq
    have hf0 : f q ≠ 0 := fun hn => hF (by simp [f',hn])
    have hg0 : g q ≠ 0 := fun hn => hF (by simp [f',hn])
    have hfY : exactSelector Y q ≠ 0 := by rwa [←hYf]
    have hJoint := hSupport (mem_selectedRight.mpr ⟨hqT,hbq,haq,hνq,hνp,hfY⟩)
    have hI := (mem_filter.mp hJoint).1
    obtain ⟨r,hr,s,hs,hrD,hsD⟩ := nonzero_normalized_mark hg0
    obtain ⟨hrP,hrSize⟩ := hR q hI r hr
    obtain ⟨hsP,hs5,hsSize⟩ := hS q hI s hs
    have h5 : 5 ∣ q+8 := by omega
    exact mem_filter.mpr ⟨hJoint,marked_point_fails_both h5 hrP hsP hs5 hrSize hsSize hrD hsD⟩
  exact hFin.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hSub)) (sq_nonneg L))

#print axioms genuine_overlap_of_marked_margin

end
end QuantRowsToJoint39MarkedOverlap