import Chen39SwitchedPrimeTriangle

namespace Chen39SwitchedPrimeGridSum

open Finset Chen39SwitchedPrimeTriangle Chen39SwitchedPrimeCover
open scoped Classical
noncomputable section

def columns (B i : ℕ) := Icc (B-1) (2*B-i-1)
def cellWeight (D i j : ℕ) : ℝ := (D:ℝ)/(2*(i:ℝ)*j*((D:ℝ)-i-j-2))
def rowWeight (D i : ℕ) : ℝ := (D:ℝ)/((i:ℝ)*((D:ℝ)-i-2))

private theorem log_bin {D k : ℝ} (hD : 0 < D) (hk : 0 < k) :
    0 ≤ Real.log (((k+1)/D)/(k/D)) ∧ Real.log (((k+1)/D)/(k/D)) ≤ 1/k := by
  have he : ((k+1)/D)/(k/D) = 1+1/k := by field_simp [hD.ne',hk.ne']
  rw [he]
  constructor
  · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/k by positivity)
    linarith only [h]

theorem bin_coefficient {D i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i+j+2<D) :
    12*(bin D (i,j)).coefficient ≤ cellWeight D i j := by
  have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : (i:ℝ)+j+2 < D := by exact_mod_cast hij
  have hgap : 0 < (D:ℝ)-i-j-2 := by linarith
  have hscale : 1-((i:ℝ)+1)/D-((j:ℝ)+1)/D = ((D:ℝ)-i-j-2)/D := by field_simp; ring
  have h₁ := log_bin hd hi₀
  have h₂ := log_bin hd hj₀
  have hprod := mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)
  dsimp only [bin,Box.coefficient,cellWeight]
  rw [hscale]
  calc _ ≤ 12*((1/(i:ℝ))*(1/(j:ℝ))/(((D:ℝ)-i-j-2)/D)/24) := by
          gcongr
    _ = _ := by field_simp [hi₀.ne',hj₀.ne',hd.ne',hgap.ne']; ring

private theorem sum_reflect {B i : ℕ} (hB : 3 ≤ B) (hi : i ≤ B) :
    (∑ j ∈ columns B i,1/((3*B-i-2-j:ℕ):ℝ)) = ∑ j ∈ columns B i,1/(j:ℝ) := by
  have hmap (j : ℕ) (hj : j ∈ columns B i) : 3*B-i-2-j ∈ columns B i := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinv (j : ℕ) (hj : j ∈ columns B i) : 3*B-i-2-(3*B-i-2-j)=j := by
    obtain ⟨_,h₂⟩ := mem_Icc.mp hj
    omega
  exact sum_bij' (fun j _ => 3*B-i-2-j) (fun j _ => 3*B-i-2-j)
    hmap hmap hinv hinv (fun _ _ => rfl)

theorem row_identity {B i : ℕ} (hB : 3 ≤ B) (hi : 0 < i) (hiB : i ≤ B) :
    (∑ j ∈ columns B i,cellWeight (3*B) i j) =
      rowWeight (3*B) i*(∑ j ∈ columns B i,1/(j:ℝ)) := by
  let K := 3*B-i-2
  have hK : (K:ℝ)=((3*B:ℕ):ℝ)-i-2 := by
    dsimp [K]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat]
  have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr (by dsimp [K]; omega)
  have hpoint (j : ℕ) (hj : j ∈ columns B i) :
      cellWeight (3*B) i j = rowWeight (3*B) i/2*(1/(j:ℝ)+1/((K-j:ℕ):ℝ)) := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr (by omega)
    have hjK : j < K := by dsimp [K]; omega
    have hjK' : (j:ℝ)<K := Nat.cast_lt.mpr hjK
    have hk₀ : 0 < (K:ℝ)-j := sub_pos.mpr hjK'
    unfold cellWeight rowWeight
    rw [show ((3*B:ℕ):ℝ)-i-j-2=(K:ℝ)-j by rw [hK]; ring,← hK,Nat.cast_sub hjK.le]
    field_simp [hi₀.ne',hj₀.ne',hK₀.ne',hk₀.ne']
    ring
  rw [sum_congr rfl hpoint,← mul_sum,sum_add_distrib]
  change _/2*((∑ j ∈ columns B i,1/(j:ℝ))+∑ j ∈ columns B i,1/((3*B-i-2-j:ℕ):ℝ)) = _
  rw [sum_reflect hB hiB]
  ring

theorem grid_identity {A B : ℕ} (hA : 0<A) (hB : 3≤B) :
    (∑ ij ∈ cells A B,cellWeight (3*B) ij.1 ij.2) =
      ∑ i ∈ Icc A B,rowWeight (3*B) i*(∑ j ∈ columns B i,1/(j:ℝ)) := by
  classical
  unfold cells
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hiA,hiB⟩ := mem_Icc.mp hi
  change (∑ j ∈ Icc (B-1) (2*B),if i+j<2*B then cellWeight (3*B) i j else 0)=_
  rw [← sum_filter]
  have hcols : (Icc (B-1) (2*B)).filter (fun j => i+j<2*B) = columns B i := by
    ext j
    simp only [mem_filter,mem_Icc,columns]
    omega
  rw [hcols,row_identity hB (hA.trans_le hiA) hiB]

theorem coefficient_sum_le {A B : ℕ} (hA : 0<A) (hB : 3≤B) :
    12*(∑ ij ∈ cells A B,(bin (3*B) ij).coefficient) ≤
      ∑ i ∈ Icc A B,rowWeight (3*B) i*(∑ j ∈ columns B i,1/(j:ℝ)) := by
  rw [← grid_identity hA hB,mul_sum]
  apply sum_le_sum
  rintro ⟨i,j⟩ hij
  obtain ⟨hbox,hcut⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hbox
  obtain ⟨hiA,_⟩ := mem_Icc.mp hi
  obtain ⟨hjB,_⟩ := mem_Icc.mp hj
  change i+j<2*B at hcut
  exact bin_coefficient (hA.trans_le hiA) (by omega) (by omega)

#print axioms coefficient_sum_le

end
end Chen39SwitchedPrimeGridSum
