import QuantRowsToJoint39MarkedProgression

/-! Summing the main terms over valid labels preserves the same kernel and
the same target. In the Fourier calculation the unfiltered label sets are
fixed for the whole scale. -/

namespace QuantRowsToJoint39MarkedModel

open Finset ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.WindowModel ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open QuantRowsToJoint39WideWheel QuantRowsToJoint39MarkedOverlap
open scoped Classical BigOperators

open private ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment

private theorem rowPair_right_sum {ι : Type*} (I : Finset ι)
    (T d a b : ℕ) (l : ℕ → ℝ) (w : ι → ℕ → ℝ) :
    rowPair T d a b l (fun q => ∑ i ∈ I, w i q) =
      ∑ i ∈ I, rowPair T d a b l (w i) := by
  simp only [rowPair, pairValue]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  unfold ChenPrescribedProgressions.mask
  by_cases h : Nat.mod (T-p) d = b
  · simp only [ite_eq_left h, mul_sum]
  · simp [h]

private theorem rowPair_right_mono (T d a b : ℕ) (l w v : ℕ → ℝ)
    (hl : ∀ q, 0 ≤ l q) (hr : ∀ q, w q ≤ v q) :
    rowPair T d a b l w ≤ rowPair T d a b l v := by
  unfold rowPair pairValue
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left
  · unfold ChenPrescribedProgressions.mask
    split_ifs
    · exact hr _
    · rfl
  · unfold ChenPrescribedProgressions.mask
    split_ifs
    · exact hl _
    · exact le_rfl

theorem one_mark_model {N T w Y b r s : ℕ} {m₀ : ℝ}
    (hN : 16*(1050*(r*s)) ≤ N) (hTlo : 5*N ≤ 2*T) (hThi : 2*T ≤ 7*N)
    (hw : 2 ≤ w) (hY : Y ≤ w) (hm₀ : 0 ≤ m₀)
    (hComp : compatibleRow T b) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (hr₈ : 8 < r) (hs₈ : 8 < s) (hrY : Y < r) (hsY : Y < s)
    (hR₁ : ¬ r ∣ T+6) (hR₂ : ¬ r ∣ T+8)
    (hS₁ : ¬ s ∣ T+8) (hS₂ : ¬ s ∣ T+10) :
    let m := fun q => m₀ * roughWeight (2*N) w q
    m₀^2 * ((N : ℝ)/(16800*(r:ℝ)*s) * density (rightRoots T) w - sixRounding w) ≤
      rowPair T 1050 (leftSlot T b) b m (fun q => m q * (exactSelector Y q * markMask r s q)) := by
  obtain ⟨c,hc,hRow⟩ := allowed_marking_progression hComp hr hs hne hr₈ hs₈ hrY hsY hR₁ hR₂ hS₁ hS₂
  obtain ⟨lo,hi,hInt,hLen,hGeom⟩ := physical_indices hN hc hTlo hThi
  have hh := model_on_progression hw hY hm₀ (dvd_mul_right 1050 (r*s))
    hc hInt (show ∀ q, 0 ≤ markMask r s q by intro q; unfold markMask; split_ifs <;> norm_num)
    hGeom hRow
  have hLenR : (N : ℝ) ≤ 8 * (1050 * ((r : ℝ)*s) * ((hi-lo+1 : ℕ) : ℝ)) := by exact_mod_cast hLen
  have hCoeff : (N : ℝ)/(16800*(r:ℝ)*s) ≤ ((hi-lo+1 : ℕ) : ℝ)/2 := by
    apply (div_le_iff₀ (show 0 < 16800*(r:ℝ)*s by
      exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hr.pos)) (Nat.cast_pos.mpr hs.pos))).mpr
    nlinarith only [hLenR]
  have hV := QuantRowsToJoint39Moment.density_nonneg_local (rightRoots T) w
    (fun p hp => (rightRoots_local T p hp).2)
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hCoeff hV) _) (sq_nonneg m₀)).trans hh

/-- The public aggregate main-term estimate keeps all available label pairs
in the actual q-only weight, while the lower side uses only the pairs that
pass the target's local unit constraints. -/
theorem summed_mark_model {N T w Y b : ℕ} {m₀ : ℝ} {R S : Finset ℕ}
    (hTlo : 5*N ≤ 2*T) (hThi : 2*T ≤ 7*N)
    (hw : 2 ≤ w) (hY : Y ≤ w) (hm₀ : 0 ≤ m₀) (hComp : compatibleRow T b)
    (hDis : Disjoint R S)
    (hR : ∀ r ∈ R, r.Prime ∧ 8 < r ∧ Y < r)
    (hS : ∀ s ∈ S, s.Prime ∧ 8 < s ∧ Y < s)
    (hSize : ∀ r ∈ R, ∀ s ∈ S, 16*(1050*(r*s)) ≤ N) :
    let R' := R.filter fun r => ¬r ∣ T+6 ∧ ¬r ∣ T+8
    let S' := S.filter fun s => ¬s ∣ T+8 ∧ ¬s ∣ T+10
    let m := fun q => m₀ * roughWeight (2*N) w q
    m₀^2 * ((N:ℝ)/16800 * density (rightRoots T) w *
      ((∑ r ∈ R', 1/(r:ℝ)) * (∑ s ∈ S', 1/(s:ℝ))) -
        ((R'.card : ℕ) : ℝ) * (S'.card : ℝ) * sixRounding w) ≤
      rowPair T 1050 (leftSlot T b) b m
        (fun q => m q * (exactSelector Y q * markCount R S q)) := by
  intro R' S' m
  let A (r s : ℕ) := rowPair T 1050 (leftSlot T b) b m
    (fun q => m q * (exactSelector Y q * markMask r s q))
  let V := density (rightRoots T) w
  let J (r s : ℕ) := m₀^2 * ((N:ℝ)/(16800*(r:ℝ)*s)*V-sixRounding w)
  have hJ (r : ℕ) (hr : r ∈ R') (s : ℕ) (hs : s ∈ S') : J r s ≤ A r s := by
    obtain ⟨hrR,hr₁,hr₂⟩ := mem_filter.mp hr
    obtain ⟨hsS,hs₁,hs₂⟩ := mem_filter.mp hs
    obtain ⟨hrP,hr₈,hrY⟩ := hR r hrR
    obtain ⟨hsP,hs₈,hsY⟩ := hS s hsS
    have hne : r ≠ s := fun he => (disjoint_left.mp hDis) hrR (he.symm ▸ hsS)
    exact one_mark_model (hSize r hrR s hsS) hTlo hThi hw hY hm₀ hComp hrP hsP hne hr₈ hs₈
      hrY hsY hr₁ hr₂ hs₁ hs₂
  have hA (r s : ℕ) : 0 ≤ A r s := by
    have hm (q : ℕ) : 0 ≤ m q := mul_nonneg hm₀ (rough_weight_bounds ..).1
    have he := rowPair_right_mono T 1050 (leftSlot T b) b m
      (fun _ => 0) (fun q => m q * (exactSelector Y q * markMask r s q)) hm
      (fun q => mul_nonneg (hm q) (mul_nonneg (selector_unit_interval Y q).1
        (by unfold markMask; split_ifs <;> norm_num)))
    have hz : rowPair T 1050 (leftSlot T b) b m (fun _ => 0) = 0 := by
      unfold rowPair pairValue
      apply sum_eq_zero
      intro q _
      simp [ChenPrescribedProgressions.mask]
    exact (hz ▸ he)
  have hExtend : (∑ r ∈ R', ∑ s ∈ S', A r s) ≤ ∑ r ∈ R, ∑ s ∈ S, A r s := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show R' ⊆ R from filter_subset _ _)
      (fun r _ _ => sum_nonneg (fun s _ => hA r s)))
    exact sum_le_sum (fun r _ => sum_le_sum_of_subset_of_nonneg
      (show S' ⊆ S from filter_subset _ _) (fun s _ _ => hA r s))
  have hAggregate : (∑ r ∈ R, ∑ s ∈ S, A r s) =
      rowPair T 1050 (leftSlot T b) b m
        (fun q => m q * (exactSelector Y q * markCount R S q)) := by
    unfold A
    simp_rw [← rowPair_right_sum]
    congr 1
    funext q
    simp only [markCount, mul_sum]
  have hMain : (∑ r ∈ R', ∑ s ∈ S', J r s) =
      m₀^2 * ((N:ℝ)/16800 * V *
      ((∑ r ∈ R', 1/(r:ℝ)) * (∑ s ∈ S', 1/(s:ℝ))) -
        (R'.card : ℝ) * (S'.card : ℝ) * sixRounding w) := by
    have hpt (r s : ℕ) : J r s =
      m₀^2 * (((N:ℝ)/16800 * V) * ((1/(r:ℝ))*(1/(s:ℝ))) - sixRounding w) := by
      unfold J
      rw [div_mul_eq_div_mul_one_div, div_mul_eq_div_mul_one_div]
      ring
    simp_rw [hpt, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul]
    ring
  change m₀^2 * ((N:ℝ)/16800 * V * _ - _) ≤ _
  rw [←hMain, ←hAggregate]
  exact (sum_le_sum (fun r hr => sum_le_sum (hJ r hr))).trans hExtend

#print axioms one_mark_model
#print axioms summed_mark_model

end QuantRowsToJoint39MarkedModel