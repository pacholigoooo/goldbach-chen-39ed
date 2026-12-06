import Chen39LocalResidueMass
import Conjectures.Goldbach.ChenPrescribedProgressions

/-! Each omitted two-root density factor in the mass of a single residue
is paid by the corresponding omitted factor in the four-root main term. -/
namespace Chen39FourRootCompensation

open Finset ChenSquareSample ChenSquareSample.RoughModel
open scoped Classical
noncomputable section
open private Chen39NextPositive.twinRoots Chen39NextPositive.twin_roots_admissible from Chen39NextPositiveSieve
open private ChenPrescribedProgressions.affine_density ChenPrescribedProgressions.admissible
  from Conjectures.Goldbach.ChenPrescribedProgressions

theorem four_root_compensation {T : ℕ} (hT : T%6=4) (d a w : ℕ) :
    (∏ p∈w.primesLE.filter (fun p => p∣d), (1-localMass Chen39NextPositive.twinRoots p)⁻¹) *
      density (forbidden T) w ≤ density (affineForbidden (forbidden T) a d) w := by
  let two p := 1-localMass Chen39NextPositive.twinRoots p
  let four p := 1-localMass (forbidden T) p
  let S := w.primesLE.filter (fun p => p∣d)
  let A := w.primesLE.filter (fun p => ¬p∣d)
  have hf (p : ℕ) (hp : p.Prime) : 0≤four p :=
    by dsimp only [four]; linarith only [(ChenPrescribedProgressions.admissible hT p hp).2]
  have ht (p : ℕ) (hp : p.Prime) : 0<two p :=
    by dsimp only [two]; linarith only [(Chen39NextPositive.twin_roots_admissible p hp).2]
  have hcomp (p : ℕ) : four p ≤ two p := by
    have hsub : Chen39NextPositive.twinRoots p ⊆ forbidden T p := by
      intro x hx
      simp only [Chen39NextPositive.twinRoots,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [forbidden]
    dsimp only [four,two,localMass]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (Nat.cast_nonneg p)) 1
  have hratio : (∏ p∈S, ((two p)⁻¹ * four p)) ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      exact mul_nonneg (inv_nonneg.mpr (ht p hp').le) (hf p hp')
    · intro p hp
      have hp' := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      rw [←div_eq_inv_mul]
      exact (div_le_one (ht p hp')).mpr (hcomp p)
  have hall : (∏ p∈S,four p) * (∏ p∈A,four p) = density (forbidden T) w :=
    prod_filter_mul_prod_filter_not .. 
  have hpos : 0≤∏ p∈A,four p := prod_nonneg (fun p hp =>
    hf p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  rw [ChenPrescribedProgressions.affine_density,←hall]
  change (∏ p∈S,(two p)⁻¹) * ((∏ p∈S,four p)*(∏ p∈A,four p)) ≤ ∏ p∈A,four p
  rw [←mul_assoc,←prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_right hratio hpos).trans_eq (one_mul _)

#print axioms four_root_compensation

end
end Chen39FourRootCompensation
