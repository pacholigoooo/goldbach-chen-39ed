import Chen39TargetDispersion

/-! A finite common sieve wheel and exact vanishing of every residue sum do
not bound the signed distant term. The weights below have actual additive
convolution geometry and their left and right supports lie in the central box. -/

namespace Chen39WheelFarCounterexample

open Finset Chen39TargetDispersion
open scoped Classical

private theorem affine_injective {M c B : ℕ} (hM : 0 < M) :
    Function.Injective (fun i : ℕ => M * (B + i) + c) := by
  intro i j hij
  exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel hij))

def block (M c B H : ℕ) : Finset ℕ :=
  (range H).image fun j => M * (B + j) + c

theorem card_block {M c B H : ℕ} (hM : 0 < M) : (block M c B H).card = H := by
  rw [block, card_image_of_injective _ (affine_injective hM), card_range]

theorem block_residue {M c B H q : ℕ} (hc : c < M) (hq : q ∈ block M c B H) :
    q % M = c := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hq
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt hc]

def early (M v H : ℕ) : Finset ℕ := block M v (8 * H) H
def late (M v H : ℕ) : Finset ℕ := block M v (11 * H) H
def rightSet (M v H : ℕ) : Finset ℕ := early M v H ∪ late M v H

noncomputable def signedRight (M v H q : ℕ) : ℝ :=
  if q ∈ early M v H then -1 else if q ∈ late M v H then 1 else 0

noncomputable def leftMask (M u H n q : ℕ) : ℝ :=
  if q ≤ n ∧ n - q ∈ block M u (7 * H) H then 1 else 0

def scale (M H : ℕ) : ℕ := 10 * M * H

def targetAt (M u v H j : ℕ) : ℕ := M * (15 * H + j) + (u + v)

def lowExamples (M u v H : ℕ) : Finset ℕ :=
  (Ico (H / 2 + 1) H).image (targetAt M u v H)

def window (M u v H : ℕ) : Finset ℕ :=
  (Icc (scale M H + scale M H / 2 + 1) (2 * scale M H)).filter
    fun n => n % M = (u + v) % M

private theorem disjoint_blocks {M v H : ℕ} (hM : 0 < M) :
    Disjoint (early M v H) (late M v H) := by
  rw [disjoint_left]
  intro q hq hq'
  obtain ⟨i, hi, e⟩ := mem_image.mp hq
  obtain ⟨j, _, e'⟩ := mem_image.mp hq'
  have hh := Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel (e.trans e'.symm))
  have hi' := mem_range.mp hi
  omega

theorem every_residue_sum_zero {M v H : ℕ} (hM : 0 < M) (hv : v < M) (c : ℕ) :
    (∑ q ∈ (rightSet M v H).filter (fun q => q % M = c), signedRight M v H q) = 0 := by
  let E := early M v H
  let F := late M v H
  have hDis : Disjoint E F := disjoint_blocks hM
  have hE (q : ℕ) (hq : q ∈ E) : signedRight M v H q = -1 := by simp [signedRight, E, hq]
  have hF (q : ℕ) (hq : q ∈ F) : signedRight M v H q = 1 := by
    have hn : q ∉ E := fun h => disjoint_left.mp hDis h hq
    simp [signedRight, E, F, hn, hq]
  rw [rightSet, filter_union, sum_union (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  change (∑ q ∈ E.filter (fun q => q % M = c), signedRight M v H q) +
    (∑ q ∈ F.filter (fun q => q % M = c), signedRight M v H q) = 0
  by_cases hc : c = v
  · have hEF : E.filter (fun q => q % M = c) = E :=
      filter_true_of_mem (fun _ hq => (block_residue hv hq).trans hc.symm)
    have hFF : F.filter (fun q => q % M = c) = F :=
      filter_true_of_mem (fun _ hq => (block_residue hv hq).trans hc.symm)
    rw [hEF, hFF, sum_congr rfl hE, sum_congr rfl hF, sum_const, sum_const]
    have hec : E.card = H := card_block hM
    have hfc : F.card = H := card_block hM
    simp [hec, hfc]
  · have hEF : E.filter (fun q => q % M = c) = ∅ := filter_false_of_mem
      (fun _ hq he => hc (he.symm.trans (block_residue hv hq)))
    have hFF : F.filter (fun q => q % M = c) = ∅ := filter_false_of_mem
      (fun _ hq he => hc (he.symm.trans (block_residue hv hq)))
    simp [hEF, hFF]

theorem signed_energy {M v H : ℕ} (hM : 0 < M) :
    (∑ q ∈ rightSet M v H, signedRight M v H q ^ 2) = 2 * (H : ℝ) := by
  rw [rightSet, sum_union (disjoint_blocks hM)]
  have he : (∑ q ∈ early M v H, signedRight M v H q ^ 2) =
      ∑ _ ∈ early M v H, (1 : ℝ) := by
    apply sum_congr rfl
    intro q hq
    norm_num [signedRight, hq]
  have hl : (∑ q ∈ late M v H, signedRight M v H q ^ 2) =
      ∑ _ ∈ late M v H, (1 : ℝ) := by
    apply sum_congr rfl
    intro q hq
    have hn : q ∉ early M v H := fun h => disjoint_left.mp (disjoint_blocks hM) h hq
    simp [signedRight, hq, hn]
  rw [he, hl]
  simp [early, late, card_block hM, two_mul]

theorem lowExamples_card {M u v H : ℕ} (hM : 0 < M) :
    (lowExamples M u v H).card = H - (H / 2 + 1) := by
  have hInj : Function.Injective (targetAt M u v H) := affine_injective hM
  rw [lowExamples, card_image_of_injective _ hInj, Nat.card_Ico]

theorem block_in_central_box {M c k H q : ℕ} (hM : 0 < M) (hc : c < M)
    (hk : 7 ≤ k) (hk' : k ≤ 11) (hq : q ∈ block M c (k * H) H) :
    6 * M * H < q ∧ q < 12 * M * H := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
  have hj' := mem_range.mp hj
  have hH : 0 < H := by omega
  have h₁ : 7 * H ≤ k * H := Nat.mul_le_mul_right _ hk
  have h₂ : k * H ≤ 11 * H := Nat.mul_le_mul_right _ hk'
  have hL : 6 * H < k * H + j := by omega
  have hU : k * H + j + 1 ≤ 12 * H := by omega
  constructor
  · have hLT := Nat.mul_lt_mul_of_pos_left hL hM
    rw [show M * (6 * H) = 6 * M * H by ring] at hLT
    exact hLT.trans_le (Nat.le_add_right _ _)
  · have hc' : M * (k * H + j) + c < M * (k * H + j + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left hc _
    exact hc'.trans_le (by
      rw [show 12 * M * H = M * (12 * H) by ring]
      exact Nat.mul_le_mul_left M hU)

theorem lowExamples_subset {M u v H : ℕ} (hM : 0 < M) (hu : u < M) (hv : v < M) :
    lowExamples M u v H ⊆ window M u v H := by
  intro n hn
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  have hM1 : 1 ≤ M := hM
  have hH1 : 1 ≤ H := by omega
  have hStart : scale M H + scale M H / 2 = 15 * M * H := by
    have hx : scale M H = (5 * M * H) * 2 := by unfold scale; ring
    rw [hx, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring
  have hnQ : targetAt M u v H j = 15 * M * H + M * j + (u + v) := by
    unfold targetAt
    ring
  have hj₁ : 1 ≤ M * j := by
    have hmj : 0 < M * j := Nat.mul_pos hM (by omega)
    omega
  have hjU : M * j ≤ M * H := Nat.mul_le_mul_left _ hhi.le
  have hU : M ≤ M * H := by simpa using Nat.mul_le_mul_left M hH1
  have hHi : targetAt M u v H j ≤ 2 * scale M H := by
    rw [hnQ, show 2 * scale M H = 20 * (M * H) by unfold scale; ring,
      show 15 * M * H = 15 * (M * H) by ring]
    omega
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by rw [hStart, hnQ]; omega, hHi⟩,
    by simp [targetAt, Nat.add_mod]⟩

theorem lowExamples_frozen_residue {M u v H n : ℕ} (hM : 0 < M)
    (hu : u < M) (hv : v < M) (hSix : 6 ∣ M) (hUV : (u + v) % 6 = 4)
    (hn : n ∈ lowExamples M u v H) : n % 6 = 4 := by
  have ht : n ≡ u + v [MOD M] := (mem_filter.mp (lowExamples_subset hM hu hv hn)).2
  have hr : n % 6 = (u + v) % 6 := ht.of_dvd hSix
  exact hr.trans hUV

private theorem low_response_at {M u v H j : ℕ} (hM : 0 < M) (hj : j < H) :
    response (rightSet M v H) (leftMask M u H) (signedRight M v H) (targetAt M u v H j) ≤
      -((j + 1 : ℕ) : ℝ) := by
  let n := targetAt M u v H j
  let E := early M v H
  let F := late M v H
  let P := block M v (8 * H) (j + 1)
  have hLate (q : ℕ) (hq : q ∈ F) : leftMask M u H n q = 0 := by
    apply ite_eq_right
    rintro ⟨hqN, hp⟩
    obtain ⟨k, _, hk⟩ := mem_image.mp hq
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    have hsum : M * (18 * H + i + k) + (u + v) = M * (15 * H + j) + (u + v) := calc
      _ = (M * (7 * H + i) + u) + (M * (11 * H + k) + v) := by ring
      _ = (n - q) + q := by rw [hi, hk]
      _ = n := Nat.sub_add_cancel hqN
      _ = _ := rfl
    have hn := Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel hsum)
    omega
  have hSubset : P ⊆ E := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨k, mem_range.mpr (by have := mem_range.mp hk; omega), rfl⟩
  have hPrefix (q : ℕ) (hq : q ∈ P) : leftMask M u H n q = 1 := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    have hk' : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
    let p := M * (7 * H + (j - k)) + u
    let q := M * (8 * H + k) + v
    have hsum : p + q = n := by
      have hj' : j - k + k = j := Nat.sub_add_cancel hk'
      calc
        _ = M * (15 * H + (j - k + k)) + (u + v) := by dsimp [p, q]; ring
        _ = n := by rw [hj']; rfl
    have hMem : p ∈ block M u (7 * H) H :=
      mem_image.mpr ⟨j - k, mem_range.mpr (by omega), rfl⟩
    apply ite_eq_left
    exact ⟨by omega, by rwa [show n - q = p by omega]⟩
  have hResp : response (rightSet M v H) (leftMask M u H) (signedRight M v H) n =
      -(∑ q ∈ E, leftMask M u H n q) := by
    rw [response, rightSet, sum_union (disjoint_blocks hM), ← sum_neg_distrib]
    change (∑ q ∈ E, leftMask M u H n q * signedRight M v H q) +
      (∑ q ∈ F, leftMask M u H n q * signedRight M v H q) =
        ∑ q ∈ E, -leftMask M u H n q
    have hF : (∑ q ∈ F, leftMask M u H n q * signedRight M v H q) = 0 := by
      apply sum_eq_zero
      intro q hq
      simp [hLate q hq]
    rw [hF, add_zero]
    apply sum_congr rfl
    intro q hq
    simp [signedRight, E, hq]
  have hMass : ((j + 1 : ℕ) : ℝ) ≤ ∑ q ∈ E, leftMask M u H n q := by
    calc
      _ = ∑ _ ∈ P, (1 : ℝ) := by simp [P, card_block hM]
      _ = ∑ q ∈ P, leftMask M u H n q := sum_congr rfl (fun q hq => (hPrefix q hq).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSubset (fun q _ _ => by
        unfold leftMask
        split_ifs <;> norm_num)
  rw [hResp]
  exact neg_le_neg hMass

theorem low_response {M u v H n : ℕ} (hM : 0 < M) (hn : n ∈ lowExamples M u v H) :
    response (rightSet M v H) (leftMask M u H) (signedRight M v H) n ≤ -((H : ℝ) / 2) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
  have hThresh : (H : ℝ) / 2 ≤ ((j + 1 : ℕ) : ℝ) := by
    have hcast : (H : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show H ≤ 2 * (j + 1) by omega)
    linarith
  exact (low_response_at hM hhi).trans (neg_le_neg hThresh)

/-- A certified lower bound for the distant signed sum, even though every
finite-wheel residue sum of the right coefficients is exactly zero. -/
theorem far_obstruction {M u v H : ℕ} (hM : 0 < M) (hu : u < M) (hv : v < M) (Y : ℕ) :
    ((H - (H / 2 + 1) : ℕ) : ℝ) * ((H : ℝ) / 2) ^ 2 ≤
      (window M u v H).card * (2 * (Y : ℝ) + 1) * (2 * (H : ℝ)) +
        ∑ q ∈ rightSet M v H, ∑ r ∈ (rightSet M v H).filter (fun r => ¬near Y q r),
          signedRight M v H q * signedRight M v H r *
            kernel (window M u v H) (leftMask M u H) q r := by
  have hUnit : ∀ n ∈ window M u v H, ∀ q ∈ rightSet M v H, |leftMask M u H n q| ≤ 1 := by
    intro n _ q _
    unfold leftMask
    split_ifs <;> norm_num
  have hh := low_set_le_near_add_far hUnit (lowExamples_subset hM hu hv)
    (signedRight M v H) Y (show 0 ≤ (H : ℝ) / 2 by positivity) (fun _ hn => low_response hM hn)
  rw [lowExamples_card hM, signed_energy hM] at hh
  exact hh

#print axioms every_residue_sum_zero
#print axioms low_response
#print axioms far_obstruction

end Chen39WheelFarCounterexample
