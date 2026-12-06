import Chen39FareyAliasEnergy
import Chen39FullRightTail
import Mathlib.Algebra.Order.Chebyshev

/-! A refined high-denominator estimate survives the exact moving endpoint. -/

namespace Chen39FullRightAlias

open Finset Chen39PrefixEnergy Chen39FareyAliasEnergy Chen39FullRightTail
open Chen39FareyDispersion Chen39FareyExceptional Chen39FareyTail
open private Chen39FareyDispersion.sieveBound_nonneg from Chen39FareyDispersion
open scoped BigOperators Classical
open private Chen39FullRightTail.error_zero Chen39FullRightTail.error_add from Chen39FullRightTail

noncomputable section

private def restrict {M : ℕ} (S : Finset (Fin M)) (B : Fin M → ℂ) : Fin M → ℂ :=
  fun q => if q∈S then B q else 0

private theorem l1_restrict {M : ℕ} (S : Finset (Fin M)) (B : Fin M→ℂ) :
    (∑ q : Fin M,‖restrict S B q‖)^2 ≤ (S.card:ℝ)*energy B := by
  have hSum : (∑ q : Fin M,‖restrict S B q‖) = ∑ q∈S,‖B q‖ := by
    rw [show S=univ.filter (fun q => q∈S) by simp,sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : q∈S <;> simp [restrict,hq]
  rw [hSum]
  exact (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun q=>‖B q‖)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ S) (fun _ _ _=>sq_nonneg _)) (Nat.cast_nonneg _))

private theorem energy_restrict {M : ℕ} (S : Finset (Fin M)) (B : Fin M→ℂ) :
    energy (restrict S B)≤energy B := by
  apply sum_le_sum
  intro q _
  by_cases hq : q∈S <;> simp [restrict,hq]

theorem refined_prefix {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (X D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (S : Finset (Fin (targetLength X))) (B : Fin (targetLength X)→ℂ)
        (H : ℝ), 0≤H →
        (∀ q, q∉S → B q=0) →
        (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
        ((restrictedExceptions X D Y w B H).card:ℝ)*H^2 ≤
          ((Nat.clog 2 (targetLength X):ℝ)+1)^2*
          (sieveBound (targetLength X) D*(harmonic D:ℝ)^4*
            (3*(harmonic D:ℝ)^2+
              (C*((targetLength X+2:ℕ):ℝ)^ε/(Y:ℝ))*(S.card:ℝ)))*energy B := by
  obtain ⟨C,hC,hTail⟩ := refined_mean_square hε
  refine ⟨C,hC,?_⟩
  intro X D Y hD hY w S B H hH hSupport hw hsf
  let M := targetLength X
  let G := sieveBound M D*(harmonic D:ℝ)^4
  let F := C*((M+2:ℕ):ℝ)^ε/(Y:ℝ)
  let K := G*(3*(harmonic D:ℝ)^2+F*(S.card:ℝ))
  let T (U : Fin M→ℂ) (n : Fin M) := error X D Y w (restrict S U) n
  have hG : 0≤G := mul_nonneg (Chen39FareyDispersion.sieveBound_nonneg M D) (by positivity)
  have hF : 0≤F := by dsimp only [F]; positivity
  have hK : 0≤K := mul_nonneg hG (by positivity)
  have hZero : T 0=0 := by
    have hR : restrict S (0:Fin M→ℂ)=0 := by funext q; simp [restrict]
    change (fun n : Fin M => error X D Y w (restrict S 0) n)=0
    rw [hR]
    exact Chen39FullRightTail.error_zero X D Y w
  have hAdd (U V : Fin M→ℂ) : T (U+V)=T U+T V := by
    have hR : restrict S (U+V)=restrict S U+restrict S V := by
      funext q
      by_cases hq : q∈S <;> simp [restrict,hq]
    funext n
    change error X D Y w (restrict S (U+V)) n=
      error X D Y w (restrict S U) n+error X D Y w (restrict S V) n
    rw [hR,Chen39FullRightTail.error_add]
  have hOp (U : Fin M→ℂ) : energy (T U)≤K*energy U := by
    have h := hTail M M D Y hD hY w (restrict S U) hw hsf
    calc
      _ ≤ G*(3*(harmonic D:ℝ)^2*energy (restrict S U)+F*(∑ q : Fin M,‖restrict S U q‖)^2) := h
      _ ≤ G*(3*(harmonic D:ℝ)^2*energy U+F*((S.card:ℝ)*energy U)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (energy_restrict S U) (by positivity))
          (mul_le_mul_of_nonneg_left (l1_restrict S U) hF)) hG
      _ = _ := by unfold K; ring
  have hCut (n : Fin M) : restrict S (cutBefore ((n:ℕ)+1) B) =
      cutBefore ((n:ℕ)+1) B := by
    funext q
    by_cases hq : q∈S
    · simp [restrict,hq]
    · simp [restrict,cutBefore,hq,hSupport q hq]
  have hPrefix := full_bound T hZero hAdd hK hOp (fun n => (n:ℕ)+1) B
  have heq (n : Fin M) : T (cutBefore ((n:ℕ)+1) B) n=restrictedError X D Y w B n := by
    dsimp only [T,restrictedError]
    rw [hCut n]
  simp_rw [heq] at hPrefix
  exact (exceptional_card (fun n : Fin M => restrictedError X D Y w B n) hH).trans hPrefix

theorem true_right_prefix {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (X D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (H : ℝ), 0≤H →
        (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D, w d≠0 → Squarefree d) →
        ((restrictedExceptions X D Y w (allRightData X) H).card:ℝ)*H^2 ≤
          ((Nat.clog 2 (targetLength X):ℝ)+1)^2*
          (sieveBound (targetLength X) D*(harmonic D:ℝ)^4*
            (3*(harmonic D:ℝ)^2+
              (C*((targetLength X+2:ℕ):ℝ)^ε/(Y:ℝ))*((allRight X).card:ℝ)))*
                ((allRight X).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := refined_prefix hε
  refine ⟨C,hC,?_⟩
  intro X D Y hD hY w H hH hw hsf
  have hB (q : Fin (targetLength X)) (hq : q∉allRight X) : allRightData X q=0 := by
    simp [allRightData,hq]
  simpa only [all_right_energy X] using h X D Y hD hY w (allRight X) (allRightData X) H hH hB hw hsf

#print axioms refined_prefix
#print axioms true_right_prefix

end

end Chen39FullRightAlias

