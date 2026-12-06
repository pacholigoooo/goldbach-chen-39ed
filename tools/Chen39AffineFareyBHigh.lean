import Chen39AffineFareyAliasEnergy
import Chen39AffineFareyBGeometry
import Chen39FareyTail

/-! The high denominator estimate on the same physical B witnesses. -/

namespace Chen39AffineFareyBHigh

open Finset Chen39PrefixEnergy Chen39AffineFareyAliasEnergy
open Chen39AffineFareyBGeometry Chen39AffineFareyRoots Chen39AffineFareyDetector
open Chen39FareyDispersion
open scoped BigOperators Classical

noncomputable section

def rightFin (X c : ℕ) : Finset (Fin (dim X)) :=
  univ.filter (fun u : Fin (dim X) => (u:ℕ)∈rightStockCut X c)

def data (X c : ℕ) (u : Fin (dim X)) : ℂ := if u∈rightFin X c then 1 else 0

theorem fin_card (X c : ℕ) : (rightFin X c).card=(rightStockCut X c).card := by
  apply card_bij (fun (u : Fin (dim X)) _ => (u:ℕ))
  · intro u hu
    exact (mem_filter.mp hu).2
  · intro u _ v _ h
    exact Fin.ext h
  · intro u hu
    let v : Fin (dim X) := ⟨u,right_lt_dim (mem_filter.mp hu).1⟩
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩

theorem l1_data (X c : ℕ) : (∑ u : Fin (dim X),‖data X c u‖) = (rightStockCut X c).card := by
  rw [←fin_card X c,show (rightFin X c)=(univ : Finset (Fin (dim X))).filter
    (fun u => u∈rightFin X c) by simp]
  rw [show (((univ : Finset (Fin (dim X))).filter (fun u => u∈rightFin X c)).card:ℝ)
      = ∑ _u ∈ (univ : Finset (Fin (dim X))).filter (fun u => u∈rightFin X c),(1:ℝ) by simp,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u∈rightFin X c <;> simp [data,hu]

theorem l2_data (X c : ℕ) : energy (data X c) = (rightStockCut X c).card := by
  rw [←l1_data X c]
  unfold energy
  apply sum_congr rfl
  intro u _
  by_cases hu : u∈rightFin X c <;> simp [data,hu]

def error (X c D Y : ℕ) (w : ℕ→ℂ) (m : ℕ) : ℂ :=
  sieveSum D w (data X c) m - contribution (small D Y) (grouped D w) (data X c) m

def exceptions (X c D Y : ℕ) (w : ℕ→ℂ) (H : ℝ) : Finset (Fin (dim X)) :=
  univ.filter (fun m : Fin (dim X) => H≤‖error X c D Y w m‖)

def originalExceptions (X c D Y : ℕ) (w : ℕ→ℂ) (H : ℝ) : Finset ℕ :=
  (hardTargets X).filter (fun n => target n%5=c ∧ H≤‖error X c D Y w (target n)‖)

theorem original_exception_card (X c D Y : ℕ) (w : ℕ→ℂ) (H : ℝ) :
    (originalExceptions X c D Y w H).card ≤ (exceptions X c D Y w H).card := by
  let E := originalExceptions X c D Y w H
  have hSub : E.image target ⊆ (exceptions X c D Y w H).image Fin.val := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hTar,_,hErr⟩ := mem_filter.mp hn
    let m : Fin (dim X) := ⟨target n,target_lt_dim hTar⟩
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,hErr⟩,rfl⟩
  have hInj : Set.InjOn target (E : Set ℕ) :=
    fun a ha b hb he => target_injective X (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
  rw [←card_image_of_injOn hInj]
  exact (card_le_card hSub).trans card_image_le

/-- On the fixed physical interval the Fourier inputs are independent of m.
There is no moving-prefix factor in this bound. -/
theorem physical_tail {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (X c D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (H : ℝ), 0≤H →
      (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D,w d≠0 → Squarefree d) →
      let M : ℝ := (rightStockCut X c).card
      ((originalExceptions X c D Y w H).card:ℝ)*H^2 ≤
        sieveBound (dim X) D*(harmonic D:ℝ)^4*
          ((harmonic D:ℝ)^2*M+(C*((5*dim X+2:ℕ):ℝ)^ε/(Y:ℝ))*M^2) := by
  obtain ⟨C,hC,hT⟩ := refined_mean_square hε
  refine ⟨C,hC,?_⟩
  intro X c D Y hD hY w H hH hw hsf
  have h := hT (dim X) (dim X) D Y hD hY w (data X c) hw hsf
  have hE := Chen39FareyTail.exceptional_card (fun m : Fin (dim X) =>
    error X c D Y w m) hH
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (original_exception_card X c D Y w H))
    (sq_nonneg _)).trans
  exact hE.trans (by simpa only [error,l1_data,l2_data] using h)

#print axioms original_exception_card
#print axioms physical_tail

end

end Chen39AffineFareyBHigh

