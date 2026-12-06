import Chen39TargetDispersion
import Mathlib.Data.ZMod.Basic

/-! Exact cancellation of a residue kernel and the one-sided comparison
needed for the actual distant term. -/

namespace Chen39PeriodicKernel

open Finset Chen39TargetDispersion

section PeriodicForms

open scoped Classical

def Balanced (M : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ v < M, (∑ q ∈ Q.filter (fun q => q % M = v), f q) = 0

theorem sum_residue_kernel_eq_zero {M : ℕ} (hM : 0 < M) {Q : Finset ℕ} {f : ℕ → ℝ}
    (h : Balanced M Q f) (a : ℕ → ℝ) :
    (∑ q ∈ Q, f q * a (q % M)) = 0 := by
  have hMaps : ∀ q ∈ Q, q % M ∈ range M := fun q _ => mem_range.mpr (Nat.mod_lt q hM)
  rw [← sum_fiberwise_of_maps_to hMaps (fun q => f q * a (q % M))]
  apply sum_eq_zero
  intro v hv
  have hFiber :
      (∑ q ∈ Q.filter (fun q => q % M = v), f q * a (q % M)) =
        ∑ q ∈ Q.filter (fun q => q % M = v), f q * a v := by
    apply sum_congr rfl
    intro q hq
    rw [(mem_filter.mp hq).2]
  rw [hFiber, ← sum_mul, h _ (mem_range.mp hv), zero_mul]

noncomputable def nearForm (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) (K : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q.filter (near Y q), f q * f r * K q r

noncomputable def farForm (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) (K : ℕ → ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬near Y q r), f q * f r * K q r

theorem near_add_far (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) (K : ℕ → ℕ → ℝ) :
    nearForm Q f Y K + farForm Q f Y K = ∑ q ∈ Q, ∑ r ∈ Q, f q * f r * K q r := by
  rw [nearForm, farForm, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => sum_filter_add_sum_filter_not (s := Q) (p := near Y q)
    (f := fun r => f q * f r * K q r)

theorem local_form_zero {M : ℕ} (hM : 0 < M) {Q : Finset ℕ} {f : ℕ → ℝ}
    (h : Balanced M Q f) (g : ℕ → ℕ → ℝ) :
    (∑ q ∈ Q, ∑ r ∈ Q, f q * f r * g (q % M) (r % M)) = 0 := by
  apply sum_eq_zero
  intro q _
  simp_rw [mul_assoc, ← mul_sum]
  rw [sum_residue_kernel_eq_zero hM h, mul_zero]

theorem far_eq_centered_sub_near {M : ℕ} (hM : 0 < M) {Q : Finset ℕ} {f : ℕ → ℝ}
    (h : Balanced M Q f) (Y : ℕ) (K g : ℕ → ℕ → ℝ) :
    farForm Q f Y K =
      farForm Q f Y (fun q r => K q r - g (q % M) (r % M)) -
        nearForm Q f Y (fun q r => g (q % M) (r % M)) := by
  have hLocal := near_add_far Q f Y (fun q r => g (q % M) (r % M))
  rw [local_form_zero hM h g] at hLocal
  have hFar : farForm Q f Y (fun q r => K q r - g (q % M) (r % M)) =
      farForm Q f Y K - farForm Q f Y (fun q r => g (q % M) (r % M)) := by
    simp only [farForm, mul_sub, sum_sub_distrib]
  rw [hFar]
  linarith

/-- The upper direction on like signs and the lower direction on opposite
signs are the exact pointwise estimates sufficient for the signed sum. -/
theorem far_le_of_one_sided_comparison {M : ℕ} (hM : 0 < M)
    {Q : Finset ℕ} {f : ℕ → ℝ} (h : Balanced M Q f) (Y : ℕ) (K g : ℕ → ℕ → ℝ)
    {E : ℝ} (hE : 0 ≤ E)
    (hUpper : ∀ q ∈ Q, ∀ r ∈ Q, ¬near Y q r → 0 ≤ f q * f r → K q r - g (q % M) (r % M) ≤ E)
    (hLower : ∀ q ∈ Q, ∀ r ∈ Q, ¬near Y q r → f q * f r < 0 → g (q % M) (r % M) - K q r ≤ E) :
    farForm Q f Y K ≤ E * (∑ q ∈ Q, |f q|) ^ 2 -
      nearForm Q f Y (fun q r => g (q % M) (r % M)) := by
  rw [far_eq_centered_sub_near hM h Y K g]
  apply sub_le_sub_right
  unfold farForm
  calc
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬near Y q r), E * (|f q| * |f r|) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro r hr
      obtain ⟨hr, hFar⟩ := mem_filter.mp hr
      by_cases hSign : 0 ≤ f q * f r
      · have hh := mul_le_mul_of_nonneg_left (hUpper q hq r hr hFar hSign) hSign
        rw [← abs_mul, abs_of_nonneg hSign]
        linarith only [hh, mul_comm E (f q * f r)]
      · have hh := mul_le_mul_of_nonneg_left (hLower q hq r hr hFar (lt_of_not_ge hSign))
          (neg_nonneg.mpr (le_of_not_ge hSign))
        rw [← abs_mul, abs_of_neg (lt_of_not_ge hSign)]
        nlinarith only [hh]
    _ ≤ ∑ q ∈ Q, ∑ r ∈ Q, E * (|f q| * |f r|) := by
      apply sum_le_sum
      intro q _
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [pow_two, sum_mul_sum]; simp only [mul_sum]

end PeriodicForms

section LocalOverlap

open scoped Classical

variable {G : Type*} [AddCommGroup G]

noncomputable def allowedOverlap (S : Finset G) (h : G) : ℕ :=
  (S.filter (fun q => q + h ∈ S)).card

theorem allowedOverlap_at_zero (S : Finset G) : allowedOverlap S 0 = S.card := by
  simp [allowedOverlap]

variable [Fintype G]

theorem sum_allowedOverlap (S : Finset G) : (∑ h : G, allowedOverlap S h) = S.card ^ 2 := by
  have hRewrite (h : G) : allowedOverlap S h = ∑ q ∈ S, if q + h ∈ S then 1 else 0 := by
    rw [← sum_filter]
    simp [allowedOverlap]
  have hFiber (q : G) : ((univ : Finset G).filter (fun h => q + h ∈ S)).card = S.card := by
    have hImage : (((univ : Finset G).filter (fun h => q + h ∈ S)).image (q + ·)) = S := by
      ext x
      constructor
      · rintro hx
        obtain ⟨h, hh, rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hh).2
      · intro hx
        have hx' : q + (x - q) = x := by abel
        have hm : q + (x - q) ∈ S := by simpa only [hx'] using hx
        exact mem_image.mpr ⟨x - q, mem_filter.mpr ⟨mem_univ _, hm⟩, hx'⟩
    calc
      _ = (((univ : Finset G).filter (fun h => q + h ∈ S)).image (q + ·)).card :=
        (card_image_of_injective _ (fun _ _ h => add_left_cancel h)).symm
      _ = _ := by rw [hImage]
  simp_rw [hRewrite]
  rw [sum_comm]
  simp_rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hFiber]
  simp [pow_two]

end LocalOverlap

/-- The obligatory prime forms at a fixed target, in the physical right
coordinate. For a prime modulus greater than five, `q = -8` is the zero of
the cofactor `(q+8)/5`. -/
def fixedTargetPrimeAllowed {l : ℕ} (n q : ZMod l) : Prop :=
  q ≠ 0 ∧ q ≠ -6 ∧ q ≠ -8 ∧ q ≠ n

/-- Both free Chen shifts are in their ordinary rows. -/
def fixedTargetAllowed {l : ℕ} (n q : ZMod l) : Prop :=
  fixedTargetPrimeAllowed n q ∧ q ≠ -2 ∧ q ≠ n + 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fixedTarget_prime_pair_seven :
    ∀ n h : ZMod 7,
      (∃ q, fixedTargetPrimeAllowed n q ∧ fixedTargetPrimeAllowed n (q + h)) ↔
        (n ≠ 2 ∧ n ≠ 5) ∨ (h ≠ 3 ∧ h ≠ 4) := by
  unfold fixedTargetPrimeAllowed
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 256 in
theorem fixedTarget_ordinary_pair_seven :
    ∀ n h : ZMod 7,
      (∃ q, fixedTargetAllowed n q ∧ fixedTargetAllowed n (q + h)) ↔
        ((n = 0 ∨ n = 4) ∧ (h = 0 ∨ h = 1 ∨ h = 6)) ∨
        ((n = 1 ∨ n = 3) ∧ (h = 0 ∨ h = 2 ∨ h = 5)) ∨
        (n = 2 ∧ h = 0) ∨ ((n = 5 ∨ n = 6) ∧ h ≠ 3 ∧ h ≠ 4) := by
  unfold fixedTargetAllowed fixedTargetPrimeAllowed
  decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem fixedTarget_ordinary_pair_eleven :
    ∀ n h : ZMod 11,
      (∃ q, fixedTargetAllowed n q ∧ fixedTargetAllowed n (q + h)) ↔
        n ≠ 6 ∨ (h ≠ 4 ∧ h ≠ 7) := by
  unfold fixedTargetAllowed fixedTargetPrimeAllowed
  decide

theorem fixedTarget_ordinary_pair_large {l : ℕ} (hl : 12 < l) (n h : ZMod l) :
    ∃ q, fixedTargetAllowed n q ∧ fixedTargetAllowed n (q + h) := by
  let : NeZero l := ⟨by omega⟩
  let R : List (ZMod l) := [0, -6, -8, n, -2, n + 2]
  let F := R ++ R.map (· - h)
  have hCard : F.toFinset.card < (univ : Finset (ZMod l)).card := calc
    _ ≤ F.length := F.toFinset_card_le
    _ = 12 := rfl
    _ < _ := by rw [card_univ, ZMod.card]; exact hl
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hCard
  have toAllowed (t : ZMod l) (ht : t ∉ R) : fixedTargetAllowed n t := by
    simpa only [R, List.mem_cons, List.not_mem_nil, or_false, not_or,
      fixedTargetAllowed, fixedTargetPrimeAllowed, and_assoc] using ht
  refine ⟨q, toAllowed q ?_, toAllowed (q + h) ?_⟩
  · intro he
    exact hq (List.mem_toFinset.mpr (List.mem_append_left _ he))
  · intro he
    have he' : q ∈ R.map (· - h) := List.mem_map.mpr ⟨q + h, he, add_sub_cancel_right q h⟩
    exact hq (List.mem_toFinset.mpr (List.mem_append_right _ he'))

#print axioms far_eq_centered_sub_near
#print axioms far_le_of_one_sided_comparison
#print axioms sum_allowedOverlap
#print axioms fixedTarget_prime_pair_seven
#print axioms fixedTarget_ordinary_pair_seven
#print axioms fixedTarget_ordinary_pair_eleven
#print axioms fixedTarget_ordinary_pair_large

end Chen39PeriodicKernel
