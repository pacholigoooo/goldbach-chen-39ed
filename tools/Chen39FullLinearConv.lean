import Chen39FareyRightPairs

/-! The unprojected linear convolution uses all endpoints and the finite
grid already suffices for Parseval. -/

namespace Chen39FullLinearConv

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion Chen39FareyRightPairs
open scoped BigOperators Classical ComplexConjugate

noncomputable section

def linear {P Q : ℕ} (A : Fin P→ℂ) (B : Fin Q→ℂ) (n : Fin (P+Q)) : ℂ :=
  ∑ p : Fin P, ∑ q : Fin Q, if (p:ℕ)+(q:ℕ)=(n:ℕ) then A p*B q else 0

theorem grid_parseval {K d : ℕ} (hd : 0<d) (hK : K≤d) (A : Fin K→ℂ) :
    (∑ r∈grid d,‖transform A r‖^2) = (d:ℝ)*∑ q : Fin K,‖A q‖^2 := by
  have HH := exact_grid_square hd (univ : Finset (Fin K)) Fin.val A
  have hEq (q t : Fin K) : (q:ℕ) ≡ (t:ℕ) [MOD d] ↔ q=t := by
    constructor
    · intro h
      exact Fin.ext (h.eq_of_lt_of_lt (q.isLt.trans_le hK) (t.isLt.trans_le hK))
    · rintro rfl
      exact Nat.ModEq.refl _
  simp_rw [hEq] at HH
  have hOne (q : Fin K) : (∑ t : Fin K, if q=t then A q*conj (A t) else 0)=
      (↑(‖A q‖^2):ℂ) := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    simp
  simp_rw [hOne] at HH
  simp only [←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul] at HH
  exact_mod_cast HH

private theorem transform_linear {P Q : ℕ} (A : Fin P→ℂ) (B : Fin Q→ℂ) (r : ℚ) :
    transform (linear A B) r=transform A r*transform B r := by
  let S := (univ : Finset (Fin P))×ˢ(univ : Finset (Fin Q))
  let g (x : Fin P×Fin Q) : Fin (P+Q) := ⟨(x.1:ℕ)+(x.2:ℕ),by
    have h₁ := x.1.isLt
    have h₂ := x.2.isLt
    omega⟩
  let f (x : Fin P×Fin Q) := (A x.1*B x.2)*bvExp ((((x.1:ℕ)+(x.2:ℕ):ℕ):ℝ)*(r:ℝ))
  have hR : transform A r*transform B r=∑ x∈S,f x := by
    simp only [transform,S,sum_mul_sum,sum_product]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    dsimp only [f]
    rw [Nat.cast_add,add_mul,bvExp_add]
    ring
  rw [hR,←sum_fiberwise_of_maps_to (t:=univ) (g:=g) (fun _ _=>mem_univ _)]
  unfold transform
  apply sum_congr rfl
  intro n _
  unfold linear
  simp only [S,sum_filter,sum_product,sum_mul]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  have h : g (p,q)=n ↔ (p:ℕ)+(q:ℕ)=(n:ℕ) := Fin.ext_iff
  by_cases h₀ : (p:ℕ)+(q:ℕ)=(n:ℕ)
  · rw [ite_eq_left h₀,ite_eq_left (h.mpr h₀)]
    dsimp only [f]
    rw [h₀]
  · rw [ite_eq_right h₀,ite_eq_right (fun h₁ => h₀ (h.mp h₁)),zero_mul]

/-- A uniform bound on the finite grid for the left coefficient controls
the full convolution with any genuine finite right sequence. -/
theorem unprojected_energy {P Q : ℕ} (hPQ : 0<P+Q) (A : Fin P→ℂ) (B : Fin Q→ℂ)
    {L : ℝ} (hL : ∀ r∈grid (P+Q), ‖transform A r‖≤L) :
    (∑ n : Fin (P+Q),‖linear A B n‖^2) ≤ L^2*∑ q : Fin Q,‖B q‖^2 := by
  have hF :
      (∑ r∈grid (P+Q),‖transform (linear A B) r‖^2) ≤
        L^2*∑ r∈grid (P+Q),‖transform B r‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    rw [transform_linear,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hL _ hr) 2) (sq_nonneg _)
  rw [grid_parseval hPQ le_rfl,grid_parseval hPQ (by omega : Q≤P+Q)] at hF
  apply le_of_mul_le_mul_left _ (show 0<((P+Q:ℕ):ℝ) from Nat.cast_pos.mpr hPQ)
  exact hF.trans_eq (by ring)

#print axioms grid_parseval
#print axioms transform_linear
#print axioms unprojected_energy

end

end Chen39FullLinearConv

