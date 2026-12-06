import Chen39FareyDispersion
import Chen39FareyGrid

/-! Exact finite orthogonality inside one denominator grid. -/

namespace Chen39FareyRightPairs

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion
open scoped BigOperators Classical ComplexConjugate

noncomputable section

def phaseSum {ι : Type*} (S : Finset ι) (v : ι → ℕ) (B : ι → ℂ) (r : ℚ) : ℂ :=
  ∑ q∈S,B q*bvExp ((v q:ℝ)*(r:ℝ))

private theorem one_square {ι : Type*} (S : Finset ι) (v : ι → ℕ) (B : ι → ℂ) (r : ℚ) :
    (↑(‖phaseSum S v B r‖^2):ℂ) =
      ∑ q∈S,∑ t∈S,(B q*conj (B t))*bvExp (((v q:ℝ)-v t)*(r:ℝ)) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj']
  simp only [phaseSum,map_sum,map_mul,conj_bvExp,sum_mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro t _
  rw [show ((v q:ℝ)-v t)*(r:ℝ)=(v q:ℝ)*(r:ℝ)+ -((v t:ℝ)*(r:ℝ)) by ring,bvExp_add]
  ring

theorem exact_grid_square {ι : Type*} {d : ℕ} (hd : 0<d) (S : Finset ι)
    (v : ι → ℕ) (B : ι → ℂ) :
    (↑(∑ r∈grid d,‖phaseSum S v B r‖^2):ℂ) =
      (d:ℂ)*∑ q∈S,∑ t∈S,if v q≡v t [MOD d] then B q*conj (B t) else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [one_square]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [←mul_sum]
  have h := row_orthogonality hd (v q) 0 (v t)
  simp only [Nat.cast_zero,add_zero] at h
  rw [h]
  split_ifs <;> ring

/-- Pairing each residue with itself costs the square mass. Every remaining
pair explicitly carries a congruence in the actual right support. -/
theorem grid_square_upper {ι : Type*} {d : ℕ} (hd : 0<d) (S : Finset ι)
    (v : ι → ℕ) (B : ι → ℂ) :
    (∑ r∈grid d,‖phaseSum S v B r‖^2) ≤
      (d:ℝ)*∑ q∈S,∑ t∈S,if v q≡v t [MOD d] then ‖B q‖*‖B t‖ else 0 := by
  have h₀ : 0 ≤ ∑ r∈grid d,‖phaseSum S v B r‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have h := congrArg norm (exact_grid_square hd S v B)
  rw [Complex.norm_real,Real.norm_of_nonneg h₀,norm_mul,Complex.norm_natCast] at h
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  calc
    _ ≤ ∑ q∈S,‖∑ t∈S,if v q≡v t [MOD d] then B q*conj (B t) else 0‖ := norm_sum_le ..
    _ ≤ _ := by
      apply sum_le_sum
      intro q _
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro t _
      split_ifs <;> simp

theorem transform_grid_upper {M d : ℕ} (hd : 0<d) (B : Fin M → ℂ) :
    (∑ r∈grid d,‖transform B r‖^2) ≤
      (d:ℝ)*∑ q : Fin M,∑ t : Fin M,if (q:ℕ)≡(t:ℕ) [MOD d] then ‖B q‖*‖B t‖ else 0 :=
  grid_square_upper hd univ Fin.val B

#print axioms exact_grid_square
#print axioms transform_grid_upper

end

end Chen39FareyRightPairs

