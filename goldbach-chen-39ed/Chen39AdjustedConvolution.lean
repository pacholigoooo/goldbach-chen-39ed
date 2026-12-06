import Chen39FiveAdjustedWeight
import Chen39CofactorModel

/-! On a genuinely failed target the corrected convolution vanishes exactly.
Only the left Fourier replacement can then contribute model error. -/

namespace Chen39AdjustedConvolution

open Filter Finset Sol39Chen ChenSquareSample Chen39FiveAdjustedWeight
open Chen39SeparatedCofactor Chen39CofactorModel Chen39SignedFourier
open scoped Classical Topology
noncomputable section
open private Chen39FiveAdjustedWeight.weight_nonneg Chen39FiveAdjustedWeight.weight_upper
  from Chen39FiveAdjustedWeight
open private ChenPrescribedProgressions.l2_conv_bound from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

def right (X z : ℕ) (β : ℝ) (q : ℕ) : ℝ := if rightSupport X z β q then weight q else 0

private theorem nonneg (X z : ℕ) (β : ℝ) (q : ℕ) : 0 ≤ right X z β q := by
  unfold right
  split_ifs
  · exact Chen39FiveAdjustedWeight.weight_nonneg _
  · exact le_refl _

private theorem failed_pair {X z n : ℕ} {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (Chen39CofactorModel.box X) β κ c J ν m u v) (hf : ¬ HasRepresentation n) :
    pairValue n (fun p => m p - v p) (right X z β) + pairValue n u (right X z β) ≤ 0 := by
  simp only [pairValue, ← sum_add_distrib]
  apply sum_nonpos
  intro p hp
  let q := n-p
  have hprod : ν p * right X z β q = 0 := by
    by_cases hν : ν p = 0
    · simp [hν]
    by_cases hr : rightSupport X z β q
    · have hs := hr.2.2.2
      have hz : weight q = 0 := by
        apply le_antisymm (le_of_not_gt ?_) (Chen39FiveAdjustedWeight.weight_nonneg _)
        intro hw
        exact hf ⟨p,hp,(h.support p hν).2.1,hr.1.2.1,support_shifts hs.1 hs.2.2 hw⟩
      simp [right, hr, hz]
    · simp [right, hr]
  calc
    _ = (m p + u p - v p) * right X z β q := by dsimp only [q]; ring
    _ ≤ ν p * right X z β q := mul_le_mul_of_nonneg_right (h.pointwise p) (nonneg ..)
    _ = 0 := hprod

def high (X z : ℕ) (β κ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n => ¬HasRepresentation n ∧
    limitError (Chen39CofactorModel.box X) κ ≤ pairValue n (fun p => m p - v p) (right X z β)

/-- On every calibrated block the failed targets with a positive model
surplus of at least the Fourier error have a power-saving cardinality. -/
theorem high_failed_card {X : ℕ} (hX : 120 ≤ X) (z : ℕ) {β κ c J : ℝ} (hk' : κ ≤ 1)
    {ν m u v : ℕ → ℝ} (h : Calibrated (Chen39CofactorModel.box X) β κ c J ν m u v) :
    ((high X z β κ m v).card:ℝ) ≤ (X:ℝ)^(1-κ) := by
  let N := Chen39CofactorModel.box X
  let g := right X z β
  let M := 4 * blockLog N ^ 4
  have hN : 8 ≤ N := by dsimp [N, Chen39CofactorModel.box]; omega
  have hx : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < blockLog N := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [N]; omega))
  have hM : 0 < M := by dsimp [M]; positivity
  have hg (q : ℕ) (ho : q ∉ Ioc N (2*N)) : g q = 0 :=
    ite_eq_right (fun hh : rightSupport X z β q => ho hh.1.1)
  have hsum : (∑ q ∈ Ioc N (2*N),g q^2) ≤ (N:ℝ)*M^2 := calc
    _ ≤ ∑ _q ∈ Ioc N (2*N),M^2 := by
      apply sum_le_sum
      intro q hq
      apply pow_le_pow_left₀ (nonneg ..) _ 2
      by_cases hh : rightSupport X z β q
      · have hu := (mem_Ioc.mp hq).2
        have hB : q+8 ≤ 3*N := by omega
        change (if rightSupport X z β q then weight q else 0) ≤ _
        rw [ite_eq_left hh]
        exact (Chen39FiveAdjustedWeight.weight_upper hB).trans (by
          dsimp [M,blockLog]; linarith only [pow_nonneg (Real.log_natCast_nonneg (3*N)) 4])
      · change (if rightSupport X z β q then weight q else 0) ≤ _
        rw [ite_eq_right hh]
        exact hM.le
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc]; congr 2; omega
  have hEnergy := (ChenPrescribedProgressions.l2_conv_bound N u g (Real.rpow_nonneg hx.le _)
    (fun q ho => (h.outside q ho).1) hg h.fourier).trans
      (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  let t := limitError N κ
  have ht : 0 < t := mul_pos hM (Real.rpow_pos_of_pos hx _)
  let E := (range (4*N+1)).filter (fun n => t ≤ |pairValue n u g|)
  have hsub : high X z β κ m v ⊆ E := by
    intro n hn
    obtain ⟨hw,hf,hi⟩ := mem_filter.mp hn
    have hu := (mem_Icc.mp (mem_filter.mp hw).1).2
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [N,Chen39CofactorModel.box]; omega), ?_⟩
    have hzero := failed_pair (z := z) h hf
    change t ≤ pairValue n (fun p => m p - v p) g at hi
    exact (by linarith only [hi,hzero] : t ≤ -pairValue n u g).trans (neg_le_abs _)
  have hE := Chen39SignedFourier.card_abs_le_of_l2 ht hEnergy
  have hp : ((N:ℝ)^(1-κ))^2*N = (N:ℝ)^(1-κ)*((N:ℝ)^(1-κ/2))^2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']
    congr 1
    push_cast
    ring
  have hRatio : (E.card:ℝ) ≤ (N:ℝ)^(1-κ) := by
    apply hE.trans
    apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
    change _ ≤ (N:ℝ)^(1-κ)*(M*(N:ℝ)^(1-κ/2))^2
    exact le_of_eq (calc
      _ = (((N:ℝ)^(1-κ))^2*N)*M^2 := by ring
      _ = _ := by rw [hp]; ring)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hRatio.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr
      (show N ≤ X by dsimp [N,Chen39CofactorModel.box]; omega)) (by linarith only [hk'])))

def low (X z : ℕ) (β κ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n =>
    pairValue n (fun p => m p - v p) (right X z β) < limitError (Chen39CofactorModel.box X) κ

/-- A lower tail for the corrected model at the Fourier error scale gives
the frozen statement. The model may be chosen anew at every scale. -/
theorem frozen_of_corrected_model {z : ℕ → ℕ} {β κ c J η C : ℝ}
    (hk : 0 < κ) (hk' : κ < 1) (hη : 0 < η) (hC : 0 < C)
    (hLow : ∀ᶠ X : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
      Calibrated (Chen39CofactorModel.box X) β κ c J ν m u v ∧
      ((low X (z X) β κ m v).card:ℝ) ≤ C*(X:ℝ)^(1-η)) : FrozenRightBound := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hLow
  let δ := min κ η
  have hδκ : δ ≤ κ := min_le_left ..
  refine ⟨δ,C+1,lt_min hk hη,hδκ.trans_lt hk',by positivity,max T 120,?_⟩
  intro X hX
  obtain ⟨ν,m,u,v,hcal,hl⟩ := hT X ((le_max_left ..).trans hX)
  have hs := high_failed_card ((le_max_right ..).trans hX) (z X) hk'.le hcal
  let A := low X (z X) β κ m v
  let B := high X (z X) β κ m v
  have hsub : (ChenPowerRows.window X).filter (fun n => ¬HasRepresentation n) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hw,hf⟩ := mem_filter.mp hn
    rcases lt_or_ge (pairValue n (fun p => m p - v p) (right X (z X) β))
        (limitError (Chen39CofactorModel.box X) κ) with hh | hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,hf,hh⟩)
  have hSame : ((Icc (X+X/2+1) (2*X)).filter (fun n => n%6 = 4 ∧ ¬HasRepresentation n)) =
      (ChenPowerRows.window X).filter (fun n => ¬HasRepresentation n) := by
    ext n
    simp only [ChenPowerRows.window, mem_filter, and_assoc]
  change (((Icc (X+X/2+1) (2*X)).filter (fun n => n%6 = 4 ∧ ¬HasRepresentation n)).card:ℝ) ≤ _
  rw [hSame]
  have hNat := (card_le_card hsub).trans (card_union_le _ _)
  have hCard : (((ChenPowerRows.window X).filter (fun n => ¬HasRepresentation n)).card:ℝ) ≤
      (A.card:ℝ) + (B.card:ℝ) := by exact_mod_cast hNat
  have hXr : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hXr (sub_le_sub_left (min_le_right κ η) 1)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hXr (sub_le_sub_left hδκ 1)
  exact hCard.trans ((add_le_add (hl.trans (mul_le_mul_of_nonneg_left h₁ hC.le))
    (hs.trans h₂)).trans_eq (by ring))

#print axioms high_failed_card
#print axioms frozen_of_corrected_model

end
end Chen39AdjustedConvolution
