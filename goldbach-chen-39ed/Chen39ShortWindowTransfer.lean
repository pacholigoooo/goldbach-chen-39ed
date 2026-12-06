import Chen39RoughWitnessCount
import Conjectures.Goldbach.ChenPrescribedProgressions

namespace Chen39ShortWindowTransfer

open Finset ChenSquareSample ChenSquareSample.ChenMinor
open private ChenPrescribedProgressions.l2_conv_bound from Conjectures.Goldbach.ChenPrescribedProgressions

/-- Half-open cells make each physical right endpoint belong to a unique interval. -/
def cell (h j : ℕ) : Finset ℕ := Ico (j*h) ((j+1)*h)

theorem mem_cell {h j q : ℕ} (hh : 0 < h) : q ∈ cell h j ↔ q/h = j := by
  rw [cell, mem_Ico, Nat.div_eq_iff hh]
  simp only [Nat.add_mul, one_mul]
  omega

theorem cell_card (h j : ℕ) : (cell h j).card = h := by
  simp [cell, Nat.add_mul]

theorem cell_disjoint {h i j : ℕ} (hh : 0 < h) (hij : i ≠ j) :
    Disjoint (cell h i) (cell h j) := by
  apply Finset.disjoint_left.mpr
  intro q hi hj
  exact hij (((mem_cell hh).mp hi).symm.trans ((mem_cell hh).mp hj))

/-- Only the cells meeting the two ends can contain points of the interval
    without lying entirely in it. The upper endpoint is excluded. -/
theorem boundary_cells {h l r q : ℕ} (hh : 0 < h) (hq : q ∈ Ico l r)
    (hpartial : ¬ cell h (q/h) ⊆ Ico l r) : q/h = l/h ∨ q/h = (r-1)/h := by
  obtain ⟨x, hx, hnot⟩ := Finset.not_subset.mp hpartial
  have hsame := (mem_cell hh).mp hx
  obtain ⟨hl,hr⟩ := mem_Ico.mp hq
  by_cases hxl : x < l
  · left
    exact le_antisymm (hsame ▸ Nat.div_le_div_right hxl.le) (Nat.div_le_div_right hl)
  · have hxr : r ≤ x := by
      by_contra! h
      exact hnot (mem_Ico.mpr ⟨by omega,h⟩)
    right
    have hqr : q ≤ r-1 := by omega
    have hrx : r-1 ≤ x := by omega
    exact le_antisymm (Nat.div_le_div_right hqr) ((Nat.div_le_div_right hrx).trans_eq hsame)

/-- A local lower bound above a threshold can be summed over any set of
    complete cells, including a set chosen separately for each target. -/
theorem combine_cells {ι : Type*} (B : Finset ι) (mass hits : ι → ℝ)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hh : ∀ i ∈ B, 0 ≤ hits i)
    (hhigh : ∀ i ∈ B, t ≤ mass i → c*mass i ≤ hits i) :
    c*((∑ i ∈ B, mass i) - (B.card : ℝ)*t) ≤ ∑ i ∈ B, hits i := by
  calc
    _ = ∑ i ∈ B, c*(mass i-t) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : t ≤ mass i
      · exact (mul_le_mul_of_nonneg_left (sub_le_self _ ht) hc).trans (hhigh i hi h)
      · exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)).trans (hh i hi)

/-- Chebyshev for the maximum over all selected frequency errors. -/
theorem simultaneous_energy {ι : Type*} (B : Finset ι) (E : Finset ℕ)
    (e : ι → ℕ → ℝ) (budget : ι → ℝ) {t : ℝ}
    (hw : ∀ n ∈ E, ∃ j ∈ B, t^2 ≤ (e j n)^2)
    (hbudget : ∀ j ∈ B, (∑ n ∈ E, (e j n)^2) ≤ budget j) :
    (E.card : ℝ)*t^2 ≤ ∑ j ∈ B, budget j := by
  classical
  calc
    _ = ∑ _n ∈ E, t^2 := by simp
    _ ≤ ∑ n ∈ E, ∑ j ∈ B, (e j n)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨j,hj,he⟩ := hw n hn
      exact he.trans (Finset.single_le_sum (f := fun i => (e i n)^2)
        (fun i _ => sq_nonneg _) hj)
    _ = ∑ j ∈ B, ∑ n ∈ E, (e j n)^2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hbudget

/-- The project's Parseval theorem charges the sum of the actual squared
    right weights across all cells, even if the offending cell varies with n. -/
theorem convolution_exceptions {ι : Type*} (B : Finset ι) (N : ℕ) (E : Finset ℕ)
    (hE : E ⊆ range (4*N+1)) (u : ℕ → ℝ) (g : ι → ℕ → ℝ)
    {M t : ℝ} (hM : 0 ≤ M)
    (hu : ∀ n, n ∉ Ioc N (2*N) → u n = 0)
    (hg : ∀ j ∈ B, ∀ n, n ∉ Ioc N (2*N) → g j n = 0)
    (hF : FourierBound (Ioc N (2*N)) u M)
    (hw : ∀ n ∈ E, ∃ j ∈ B, t^2 ≤ (pairValue n u (g j))^2) :
    (E.card : ℝ)*t^2 ≤ M^2 * ∑ j ∈ B, ∑ n ∈ Ioc N (2*N), (g j n)^2 := by
  rw [Finset.mul_sum]
  apply simultaneous_energy B E (fun j n => pairValue n u (g j)) _ hw
  intro j hj
  exact (Finset.sum_le_sum_of_subset_of_nonneg hE (fun n _ _ => sq_nonneg _)).trans
    (ChenPrescribedProgressions.l2_conv_bound N u (g j) hM hu (hg j hj) hF)

/-- No energy loss in the number of populated cells. -/
theorem cell_energy (B I : Finset ℕ) {h : ℕ} (hh : 0 < h) (F : ℕ → ℝ) :
    (∑ j ∈ B, ∑ q ∈ I, (if q ∈ cell h j then F q else 0)^2) ≤
      ∑ q ∈ I, (F q)^2 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q hq
  have he (j : ℕ) : (if q ∈ cell h j then F q else 0)^2 =
      if q/h = j then (F q)^2 else 0 := by
    by_cases h : q/h = j <;> simp [mem_cell hh,h]
  simp_rw [he]
  rw [Finset.sum_ite_eq]
  split <;> first | exact le_rfl | exact sq_nonneg _

/-- A modulus and residue determine one index coordinate on the actual
    progression. This includes residues near the ends of a physical window. -/
theorem progression_coordinate {d r q : ℕ} (hr : r < d) :
    q%d = r ↔ ∃ j, q = r+d*j := by
  constructor
  · intro h
    exact ⟨q/d, by rw [← h]; exact (Nat.mod_add_div q d).symm⟩
  · rintro ⟨j,rfl⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

theorem index_cell_unique {h d : ℕ} (hh : 0 < h) (hd : 0 < d) (q : ℕ) :
    ∃! z : ℕ × ℕ, z.1 < d ∧ q%d = z.1 ∧ q/d ∈ cell h z.2 := by
  refine ⟨(q%d,(q/d)/h), ⟨Nat.mod_lt _ hd,rfl,(mem_cell hh).mpr rfl⟩, ?_⟩
  rintro ⟨r,j⟩ ⟨_,hr,hj⟩
  exact Prod.ext hr.symm ((mem_cell hh).mp hj).symm

open Chen39RoughWitnessCount

theorem least_weight_clean {z m : ℕ} (h : z < m.minFac) : leastWeight z m = 1 := by
  simp [leastWeight, Nat.not_le.mpr h]

/-- The counted true-left pairs carry exactly the two right companion weights. -/
theorem weight_on_clean_left {z n p : ℕ} (h : z < (p+2).minFac) :
    witnessWeight z n p = leastWeight z (n-p+2) * leastWeight z (n-p+8) := by
  simp [witnessWeight, least_weight_clean h]

/-- A positive excess over the local false budget gives a frozen witness
    in the very same right interval. -/
theorem local_witness {K z n : ℕ} (I : Finset ℕ) {t : ℚ}
    (he : (∑ p ∈ ((testRepresentations K n).filter fun p => n-p ∈ I) \
      representations n, witnessWeight z n p) ≤ t)
    (hm : t < ∑ p ∈ (testRepresentations K n).filter (fun p => n-p ∈ I),
      witnessWeight z n p) :
    ∃ p ∈ representations n, n-p ∈ I := by
  classical
  by_contra! h
  have hd : Disjoint ((testRepresentations K n).filter (fun p => n-p ∈ I))
      (representations n) := by
    rw [Finset.disjoint_left]
    intro p hp ht
    exact h p ht (Finset.mem_filter.mp hp).2
  rw [hd.sdiff_eq_left] at he
  exact (not_lt_of_ge he) hm

theorem exact_at_offset {p q : ℕ} (hp : chen p) (hq : chen q) (ht : chen (q+6)) :
    p ∈ representations (p+q) := by
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr (by omega),hp,by simpa using hq,by simpa using ht⟩

/-- Translating a family of actual left Chen primes by the same right
    endpoint preserves its size, residue and interval. -/
theorem translated_count (l r d s q : ℕ) (A : Finset ℕ)
    (ha : ∀ p ∈ A, p ∈ Ico l r ∧ p%d=s ∧ chen p)
    (hq : chen q) (ht : chen (q+6)) :
    A.card ≤ ((Ico (l+q) (r+q)).filter (fun n =>
      n%d = (s+q)%d ∧ ∃ p ∈ representations n, n-p=q)).card := by
  classical
  calc
    _ = (A.image (fun p => p+q)).card := (Finset.card_image_of_injective _
      (fun x y hxy => Nat.add_right_cancel hxy)).symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hw,hs,hp'⟩ := ha p hp
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hw
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_,p,exact_at_offset hp' hq ht,by omega⟩
      rw [← hs]
      simp [Nat.add_mod]

end Chen39ShortWindowTransfer
