import Chen39SwitchedPrimeGridSum

namespace Chen39SwitchedPrimeGridCertificate

open Finset Chen39SwitchedPrimeGridSum Chen39SwitchedPrimeTriangle
open scoped Classical

/-- The harmonic numerator for a column is rounded upward in units of 1/S. -/
def upperTerm (S j : ℕ) := S/j+1

def step (B S k : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  let h := state.1+upperTerm S (B-1+k)
  let i := B-k
  (h,state.2 + upperTerm (3*B*h) (i*(3*B-i-2)))

def run (B S : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 => step B S k (run B S k)

def rowNumerator (B S k : ℕ) :=
  upperTerm (3*B*(run B S (k+1)).1) ((B-k)*(3*B-(B-k)-2))

theorem harmonic_numerator (B S n : ℕ) :
    (run B S n).1 = ∑ l ∈ range n,upperTerm S (B-1+l) := by
  induction n with
  | zero => simp [run]
  | succ n ih => simp only [run,step,sum_range_succ,ih]

theorem total_numerator (B S n : ℕ) :
    (run B S n).2 = ∑ k ∈ range n,rowNumerator B S k := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

noncomputable section

private theorem round_up (m j : ℕ) (hj : 0 < j) : (m:ℝ)/j ≤ upperTerm m j := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hj)).mpr
  have h := Nat.div_add_mod m j
  have hl := Nat.mod_lt m hj
  rw [Nat.mul_comm j (m/j)] at h
  have hnat : m ≤ upperTerm m j * j := by
    unfold upperTerm
    rw [Nat.add_mul,one_mul]
    omega
  exact_mod_cast hnat

private theorem translate_columns {B k : ℕ} (hB : 3 ≤ B) (hk : k ≤ B) :
    (∑ j ∈ columns B (B-k),1/(j:ℝ)) =
      ∑ l ∈ range (k+1),1/((B-1+l:ℕ):ℝ) := by
  refine sum_bij' (fun j _ => j-(B-1)) (fun l _ => B-1+l) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    apply mem_range.mpr
    omega
  · intro l hl
    have h := mem_range.mp hl
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro j hj
    obtain ⟨h₁,_⟩ := mem_Icc.mp hj
    omega
  · intro l _
    omega
  · intro j hj
    obtain ⟨h₁,_⟩ := mem_Icc.mp hj
    rw [show B-1+(j-(B-1))=j by omega]

private theorem row_bound {B S k : ℕ} (hB : 3 ≤ B) (hk : k < B) :
    (S:ℝ)*(rowWeight (3*B) (B-k)*(∑ j ∈ columns B (B-k),1/(j:ℝ))) ≤ rowNumerator B S k := by
  let i := B-k
  let H := (run B S (k+1)).1
  let den := i*(3*B-i-2)
  have hi : 0 < i := by dsimp [i]; omega
  have hiB : i ≤ B := Nat.sub_le _ _
  have hden : 0 < den := Nat.mul_pos hi (by omega)
  have hH : (S:ℝ)*(∑ j ∈ columns B i,1/(j:ℝ)) ≤ H := by
    rw [show i=B-k from rfl,translate_columns hB hk.le,mul_sum]
    dsimp only [H]
    rw [harmonic_numerator,Nat.cast_sum]
    apply sum_le_sum
    intro l _
    rw [mul_one_div]
    exact round_up S _ (by omega)
  have hRw : rowWeight (3*B) i = ((3*B:ℕ):ℝ)/(den:ℝ) := by
    have h₁ : i ≤ 3*B := by omega
    have h₂ : 2 ≤ 3*B-i := by omega
    have ht : ((3*B-i-2:ℕ):ℝ) = ((3*B:ℕ):ℝ)-i-2 := by
      rw [Nat.cast_sub h₂,Nat.cast_sub h₁,Nat.cast_ofNat]
    dsimp only [rowWeight,den]
    rw [Nat.cast_mul i,ht]
  have hMul := mul_le_mul_of_nonneg_left hH (show 0 ≤ ((3*B:ℕ):ℝ)/(den:ℝ) by positivity)
  calc _ = ((3*B:ℕ):ℝ)/(den:ℝ)*((S:ℝ)*(∑ j ∈ columns B i,1/(j:ℝ))) := by
          change (S:ℝ)*(rowWeight (3*B) i*_)=_
          rw [hRw]; ring
    _ ≤ ((3*B:ℕ):ℝ)/(den:ℝ)*(H:ℝ) := hMul
    _ = ((3*B*H:ℕ):ℝ)/(den:ℝ) := by push_cast; ring
    _ ≤ _ := round_up (3*B*H) den hden

theorem grid_certificate {A B S : ℕ} (hA : 0 < A) (hAB : A ≤ B) (hB : 3 ≤ B) (hS : 0 < S) :
    12*(∑ ij ∈ cells A B,(bin (3*B) ij).coefficient) ≤ ((run B S (B-A+1)).2:ℝ)/S := by
  apply (coefficient_sum_le hA hB).trans
  apply (le_div_iff₀ (Nat.cast_pos.mpr hS)).mpr
  rw [mul_comm, mul_sum,total_numerator,Nat.cast_sum]
  let f (i : ℕ) := (S:ℝ)*(rowWeight (3*B) i*(∑ j ∈ columns B i,1/(j:ℝ)))
  have hrev : (∑ i ∈ Icc A B, f i) = ∑ k ∈ range (B-A+1), f (B-k) := by
    refine sum_bij' (fun i _ => B-i) (fun k _ => B-k) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
      exact mem_range.mpr (by omega)
    · intro k hk
      have hk' := mem_range.mp hk
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi
      obtain ⟨_,h₂⟩ := mem_Icc.mp hi
      omega
    · intro k hk
      have hk' := mem_range.mp hk
      omega
    · intro i hi
      have h₂ := (mem_Icc.mp hi).2
      rw [show B-(B-i)=i by omega]
  change (∑ i ∈ Icc A B, f i) ≤ _
  rw [hrev]
  apply sum_le_sum
  intro k hk
  have hk' := mem_range.mp hk
  exact row_bound hB (by omega)

#print axioms grid_certificate

end
end Chen39SwitchedPrimeGridCertificate
