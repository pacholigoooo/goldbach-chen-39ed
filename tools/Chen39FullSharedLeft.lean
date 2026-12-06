import ChenZeroTransfer
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.ModEq

/-! Exact difference-six intersection and a moduli-weighted diagonal formula. -/

namespace Chen39FullSharedLeft

open Finset ChenSquareSample ChenZeroTransfer
open scoped BigOperators Classical

noncomputable section

def lefts (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => IsChen p ∧ IsChen (n-p)

def secondLefts (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun p => IsChen p ∧ IsChen (n+6-p)

def common (n : ℕ) : Finset ℕ := lefts n ∩ secondLefts n

theorem mem_common {n p : ℕ} :
    p ∈ common n ↔ p≤n ∧ IsChen p ∧ IsChen (n-p) ∧ IsChen ((n-p)+6) := by
  by_cases hp : p≤n
  · simp only [common,lefts,secondLefts,mem_inter,mem_filter,mem_range,Nat.lt_succ_iff,
      hp,true_and,show n+6-p=n-p+6 by omega]
    tauto
  · simp [common,lefts,secondLefts,hp]

theorem shared_iff_common {n : ℕ} : Shared n ↔ (common n).Nonempty := by
  simp only [Shared,Finset.Nonempty,mem_common,mem_range,Nat.lt_succ_iff]

theorem common_eq_intersection (n : ℕ) : common n = lefts n ∩ lefts (n+6) := by
  ext p
  simp only [common,lefts,secondLefts,mem_inter,mem_filter,mem_range,Nat.lt_succ_iff]
  constructor <;> rintro ⟨⟨hp,hL,hR⟩,⟨_,hL',hR'⟩⟩
  · exact ⟨⟨hp,hL,hR⟩,⟨by omega,hL',hR'⟩⟩
  · exact ⟨⟨hp,hL,hR⟩,⟨hp,hL',hR'⟩⟩

theorem second_boundary {n : ℕ} (hn : 4≤n) (hSix : n%6=4) :
    ((lefts (n+6)) \ secondLefts n).card ≤ 2 := by
  have hSub : (lefts (n+6)) \ secondLefts n ⊆ ({n+1,n+3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpLeft,hpNot⟩ := mem_sdiff.mp hp
    obtain ⟨hpRange,hpChen,hqChen⟩ := mem_filter.mp hpLeft
    have hpTop : p≤n+6 := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hpBot : n<p := by
      by_contra! h
      exact hpNot (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr h),hpChen,hqChen⟩)
    have hq : n+6-p≤5 := by omega
    have hqp := hqChen.1
    interval_cases _ : n+6-p
    · norm_num at hqp
    · norm_num at hqp
    · have he : 2∣p := by use p/2; omega
      have hpEq := (Nat.dvd_prime hpChen.1).mp he
      omega
    · simp only [mem_insert,mem_singleton]
      exact Or.inr (by omega)
    · norm_num at hqp
    · simp only [mem_insert,mem_singleton]
      exact Or.inl (by omega)
  exact (card_le_card hSub).trans (by simp)

def separation (p r : ℕ) : ℕ := p-r+(r-p)

def modPairs (U V : Finset ℕ) (d : ℕ) :=
  (U ×ˢ V).filter fun z => z.1≡z.2 [MOD d]

def diagonal (U V : Finset ℕ) := (U ×ˢ V).filter fun z => z.1=z.2

def offDiagonal (U V : Finset ℕ) := (U ×ˢ V).filter fun z => z.1≠z.2

private theorem modEq_sep_iff (a b d : ℕ) :
    a≡b [MOD d] ↔ d∣separation a b := by
  rcases le_total a b with h | h
  · rw [Nat.modEq_iff_dvd' h]
    simp [separation,Nat.sub_eq_zero_of_le h]
  · rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' h]
    simp [separation,Nat.sub_eq_zero_of_le h]

private theorem one_divisor_le {D z : ℕ} (hz : z≠0) :
    (∑ d ∈ Icc 1 D, if d∣z then ArithmeticFunction.vonMangoldt d else 0) ≤ Real.log z := by
  rw [←sum_filter,←ArithmeticFunction.vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hz⟩)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem one_divisor_eq {D z : ℕ} (hz : z≠0) (hD : z≤D) :
    (∑ d ∈ Icc 1 D, if d∣z then ArithmeticFunction.vonMangoldt d else 0) = Real.log z := by
  rw [←sum_filter,←ArithmeticFunction.vonMangoldt_sum]
  congr 1
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2,hz⟩
  · intro H
    have hp := Nat.pos_of_ne_zero hz
    exact ⟨⟨Nat.pos_of_dvd_of_pos H.1 hp,(Nat.le_of_dvd hp H.1).trans hD⟩,H.1⟩

theorem diagonal_card (U V : Finset ℕ) : (diagonal U V).card=(U∩V).card := by
  let f : ℕ ↪ ℕ×ℕ := ⟨fun x => (x,x),fun _ _ h => congrArg Prod.fst h⟩
  have h : diagonal U V = (U∩V).map f := by
    ext z
    simp only [diagonal,mem_filter,mem_product,mem_map,mem_inter]
    constructor
    · rintro ⟨⟨hU,hV⟩,h⟩
      exact ⟨z.1,⟨hU,h ▸ hV⟩,Prod.ext rfl h⟩
    · rintro ⟨p,⟨hpU,hpV⟩,rfl⟩
      exact ⟨⟨hpU,hpV⟩,rfl⟩
  rw [h,card_map]

theorem off_card_add (U V : Finset ℕ) :
    (U∩V).card + (offDiagonal U V).card=U.card*V.card := by
  rw [←diagonal_card U V,←card_product]
  exact card_filter_add_card_filter_not ..

def logAgreement (D : ℕ) (U V : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * (modPairs U V d).card

private theorem psi_eq (D : ℕ) :
    (∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi D := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  congr 1

private theorem interchange (D : ℕ) (U V : Finset ℕ) :
    logAgreement D U V =
      ∑ z ∈ U×ˢV, ∑ d ∈ Icc 1 D, if d∣separation z.1 z.2 then
        ArithmeticFunction.vonMangoldt d else 0 := by
  unfold logAgreement
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  have hPred (z : ℕ×ℕ) : d∣separation z.1 z.2 ↔ z.1≡z.2 [MOD d] :=
    (modEq_sep_iff ..).symm
  simp_rw [hPred]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- Any collection of arithmetic progressions contributes a pointwise upper
bound on the weighted true off-diagonal, with the exact prime-power diagonal. -/
theorem log_agreement_le (D : ℕ) (U V : Finset ℕ) :
    logAgreement D U V ≤ Chebyshev.psi D*((U∩V).card:ℝ)+
      ∑ z ∈ offDiagonal U V, Real.log (separation z.1 z.2) := by
  rw [interchange]
  let F (z : ℕ×ℕ) := ∑ d ∈ Icc 1 D, if d∣separation z.1 z.2 then
    ArithmeticFunction.vonMangoldt d else 0
  have hPart : (∑ z ∈ U×ˢV,F z) =
      (∑ z ∈ diagonal U V,F z)+(∑ z ∈ offDiagonal U V,F z) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  change (∑ z ∈ U×ˢV,F z)≤_
  rw [hPart]
  have hD : (∑ z ∈ diagonal U V,F z)=Chebyshev.psi D*((U∩V).card:ℝ) := by
    calc
      _ = ∑ _ ∈ diagonal U V, Chebyshev.psi D := by
        apply sum_congr rfl
        intro z hz
        have h := (mem_filter.mp hz).2
        simp [F,separation,h,psi_eq]
      _ = _ := by rw [sum_const,nsmul_eq_mul,diagonal_card,mul_comm]
  rw [hD]
  apply add_le_add_right
  apply sum_le_sum
  intro z hz
  exact one_divisor_le (by
    have h := (mem_filter.mp hz).2
    unfold separation
    omega)

theorem log_agreement_eq {D : ℕ} {U V : Finset ℕ}
    (hBound : ∀ p∈U, ∀ r∈V, separation p r≤D) :
    logAgreement D U V = Chebyshev.psi D*((U∩V).card:ℝ)+
      ∑ z ∈ offDiagonal U V, Real.log (separation z.1 z.2) := by
  rw [interchange]
  let F (z : ℕ×ℕ) := ∑ d ∈ Icc 1 D, if d∣separation z.1 z.2 then
    ArithmeticFunction.vonMangoldt d else 0
  have hPart : (∑ z ∈ U×ˢV,F z) =
      (∑ z ∈ diagonal U V,F z)+(∑ z ∈ offDiagonal U V,F z) :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  change (∑ z ∈ U×ˢV,F z)=_
  rw [hPart]
  congr 1
  · calc
      _ = ∑ _ ∈ diagonal U V, Chebyshev.psi D := by
        apply sum_congr rfl
        intro z hz
        have h := (mem_filter.mp hz).2
        simp [F,separation,h,psi_eq]
      _ = _ := by rw [sum_const,nsmul_eq_mul,diagonal_card,mul_comm]
  · apply sum_congr rfl
    intro z hz
    obtain ⟨hPair,hNe⟩ := mem_filter.mp hz
    obtain ⟨hU,hV⟩ := mem_product.mp hPair
    exact one_divisor_eq (by unfold separation; omega) (hBound _ hU _ hV)

theorem log_agreement_le_explicit (n D : ℕ) :
    logAgreement D (lefts n) (secondLefts n) ≤
      Chebyshev.psi D*((common n).card:ℝ)+
      ((lefts n).card*(secondLefts n).card-(common n).card : ℕ)*Real.log n := by
  have h := log_agreement_le D (lefts n) (secondLefts n)
  apply h.trans
  apply add_le_add_right
  have hC : (offDiagonal (lefts n) (secondLefts n)).card =
      (lefts n).card*(secondLefts n).card-(common n).card := by
    have he := off_card_add (lefts n) (secondLefts n)
    unfold common
    omega
  rw [←hC,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨hP,hN⟩ := mem_filter.mp hz
  obtain ⟨hP₁,hP₂⟩ := mem_product.mp hP
  have h₁ := mem_range.mp (mem_filter.mp hP₁).1
  have h₂ := mem_range.mp (mem_filter.mp hP₂).1
  have hp : 0<separation z.1 z.2 := by unfold separation; omega
  have hL : separation z.1 z.2≤n := by unfold separation; omega
  exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hL)

theorem shared_of_log_agreement {n D : ℕ}
    (h : ((lefts n).card*(secondLefts n).card : ℕ)*Real.log n <
      logAgreement D (lefts n) (secondLefts n)) : Shared n := by
  by_contra hn
  have hZero : (common n).card=0 := by
    by_contra hNe
    exact hn (shared_iff_common.mpr (card_pos.mp (Nat.pos_of_ne_zero hNe)))
  have H := log_agreement_le_explicit n D
  simp only [hZero,Nat.cast_zero,mul_zero,zero_add,Nat.sub_zero] at H
  exact H.not_gt h

#print axioms shared_iff_common
#print axioms second_boundary
#print axioms log_agreement_eq
#print axioms log_agreement_le_explicit
#print axioms shared_of_log_agreement

end

end Chen39FullSharedLeft

