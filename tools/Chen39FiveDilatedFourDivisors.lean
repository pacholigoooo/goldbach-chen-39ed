import Chen39AsymptoticSieveSign
import Chen39FiveDilatedMotherDensity

/-! A fourfold middle-divisor detector and exact lag for the fixed-five left branch. -/

namespace Chen39FiveDilatedFourDivisors

open Finset ArithmeticFunction
open Chen39AsymptoticSieveSign (divisorBand incidenceCount signedIncidence)
open scoped Classical BigOperators ArithmeticFunction.Moebius

open private ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega from ChenSquarefreeOmegaBound

private theorem factor_product_inj {t : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ t.primeFactors) (hB : B ⊆ t.primeFactors)
    (h : (∏ r ∈ A,r) = ∏ r ∈ B,r) : A=B := by
  have hsub {U V : Finset ℕ} (hU : U ⊆ t.primeFactors) (hV : V ⊆ t.primeFactors)
      (hUV : (∏ r ∈ U,r) = ∏ r ∈ V,r) : U ⊆ V := by
    intro p hp
    have hPrime := Nat.prime_of_mem_primeFactors (hU hp)
    have hDiv : p ∣ ∏ r ∈ V,r := by
      rw [← hUV]
      exact dvd_prod_of_mem (f := id) hp
    obtain ⟨r,hr,hD⟩ := (Prime.dvd_finsetProd_iff hPrime.prime id).mp hDiv
    rwa [(Nat.prime_dvd_prime_iff_eq hPrime (Nat.prime_of_mem_primeFactors (hV hr))).mp hD]
  exact Subset.antisymm (hsub hA hB h) (hsub hB hA h.symm)

theorem four_subsets_give_incidence {X t : ℕ} (hS : Squarefree t) (F : Finset (Finset ℕ))
    (h4 : 4 ≤ F.card) (hF : ∀ A ∈ F, A ⊆ t.primeFactors ∧ divisorBand X (∏ r ∈ A,r)) :
    4 ≤ incidenceCount X t := by
  let f (A : Finset ℕ) := ∏ r ∈ A,r
  have hinj : Set.InjOn f (F : Set (Finset ℕ)) :=
    fun _ hA _ hB h => factor_product_inj (hF _ hA).1 (hF _ hB).1 h
  have hSub : F.image f ⊆ t.divisors.filter (divisorBand X) := by
    intro d hd
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hd
    obtain ⟨hA',hBand⟩ := hF A hA
    have hdiv : f A ∣ t :=
      (Finset.prod_dvd_prod_of_subset _ _ id hA').trans (Nat.prod_primeFactors_of_squarefree hS).dvd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv,hS.ne_zero⟩,hBand⟩
  have hle := card_le_card hSub
  rw [card_image_of_injOn hinj] at hle
  exact h4.trans hle

theorem fourfold_signed_incidence (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 4 ≤ incidenceCount X t) :
    (A.card : ℝ)+signedIncidence X A/4 ≤
      257*((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by
  unfold signedIncidence
  rw [show (A.card : ℝ) = ∑ _t ∈ A, (1 : ℝ) by simp, sum_div, ← sum_add_distrib]
  have hC : (∑ _t ∈ A.filter (fun t => t.primeFactorsList.length ≤ 10), (1 : ℝ)) =
      ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by simp
  rw [← hC,mul_sum,sum_filter]
  apply sum_le_sum
  intro t ht
  obtain ⟨hs,hK⟩ := hA t ht
  by_cases hGood : t.primeFactorsList.length ≤ 10
  · rw [ite_eq_left hGood]
    have hIncNat : incidenceCount X t ≤ 1024 := calc
      _ ≤ t.divisors.card := card_filter_le _ _
      _ = 2 ^ t.primeFactorsList.length := ChenSquarefreeOmegaBound.card_divisors_eq_pow_omega hs
      _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hGood
    have hInc : (incidenceCount X t : ℝ) ≤ 1024 := by exact_mod_cast hIncNat
    have hMu : (moebius t : ℝ) ≤ 1 := by
      have hh : |(moebius t : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := t)
      exact (le_abs_self _).trans hh
    have hUp := mul_le_mul_of_nonneg_right hMu (Nat.cast_nonneg (α := ℝ) (incidenceCount X t))
    linarith only [hUp,hInc]
  · rw [ite_eq_right hGood]
    have h11 : t.primeFactorsList.length = 11 := by omega
    have hMu : moebius t = -1 := by
      rw [moebius_apply_of_squarefree hs,cardFactors_apply,h11]
      norm_num
    have hInc : (4 : ℝ) ≤ incidenceCount X t := by exact_mod_cast hHit t ht h11
    rw [show (moebius t : ℝ) = -1 from by exact_mod_cast hMu]
    linarith only [hInc]

theorem p10_of_fourfold (X : ℕ) (A : Finset ℕ)
    (hA : ∀ t ∈ A, Squarefree t ∧ t.primeFactorsList.length ≤ 11)
    (hHit : ∀ t ∈ A, t.primeFactorsList.length = 11 → 4 ≤ incidenceCount X t)
    (hSign : -(2 : ℝ)*(A.card : ℝ) ≤ signedIncidence X A) :
    (A.card : ℝ)/514 ≤ ((A.filter (fun t => t.primeFactorsList.length ≤ 10)).card : ℝ) := by
  linarith only [fourfold_signed_incidence X A hA hHit,hSign]

open Chen39FiveDilatedMotherDensity (stockRow)

theorem left_stock_of_signed {N S a Z X : ℕ} (P : ℕ → Prop)
    (hSet : ∀ v ∈ stockRow N S a Z P, 0<v ∧ Squarefree (5*v-2) ∧ (5*v-2).primeFactorsList.length ≤ 11)
    (hHits : ∀ v ∈ stockRow N S a Z P, (5*v-2).primeFactorsList.length = 11 → 4 ≤ incidenceCount X (5*v-2))
    (hSign : -(2 : ℝ)*((stockRow N S a Z P).card : ℝ) ≤
      signedIncidence X ((stockRow N S a Z P).image (fun v => 5*v-2))) :
    ((stockRow N S a Z P).card : ℝ)/514 ≤
      ((stockRow N S a Z (fun v => P v ∧ (5*v-2).primeFactorsList.length ≤ 10)).card : ℝ) := by
  let V := stockRow N S a Z P
  let f (v : ℕ) := 5*v-2
  let A := V.image f
  let Good (t : ℕ) := t.primeFactorsList.length ≤ 10
  have hInj : Set.InjOn f (V : Set ℕ) := by
    intro v hv u hu h
    have hV := (hSet v hv).1
    have hU := (hSet u hu).1
    dsimp only [f] at h
    omega
  have hA (t : ℕ) (ht : t ∈ A) : Squarefree t ∧ t.primeFactorsList.length ≤ 11 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact (hSet v hv).2
  have hH (t : ℕ) (ht : t ∈ A) (he : t.primeFactorsList.length = 11) : 4 ≤ incidenceCount X t := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact hHits v hv he
  have hCard : A.card = V.card := card_image_of_injOn hInj
  have hSign' : -(2 : ℝ)*(A.card : ℝ) ≤ signedIncidence X A := by rwa [hCard]
  have hEq : A.filter Good = (stockRow N S a Z (fun v => P v ∧ Good (f v))).image f := by
    ext t
    simp only [A,V,stockRow,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨v,⟨hV,hChen,hP,hClean⟩,rfl⟩,hGood⟩
      exact ⟨v,⟨hV,hChen,⟨hP,hGood⟩,hClean⟩,rfl⟩
    · rintro ⟨v,⟨hV,hChen,⟨hP,hGood⟩,hClean⟩,rfl⟩
      exact ⟨⟨v,⟨hV,hChen,hP,hClean⟩,rfl⟩,hGood⟩
  have h := p10_of_fourfold X A hA hH hSign'
  rw [hCard] at h
  change (V.card : ℝ)/514 ≤ ((A.filter Good).card : ℝ) at h
  rw [hEq] at h
  exact h.trans (Nat.cast_le.mpr card_image_le)

theorem left_affine_labels_coprime {v d r : ℕ} (hv : 0 < v) (hClean : d.Coprime 12)
    (hd : d ∣ 5*v-2) (hr : r ∣ v+2) : d.Coprime r := by
  have hGd := Nat.gcd_dvd_left d r
  have hGr := Nat.gcd_dvd_right d r
  have hG₁ : d.gcd r ∣ 5*(v+2) := (hGr.trans hr).trans (dvd_mul_left (v+2) 5)
  have hG₂ : d.gcd r ∣ 5*v-2 := hGd.trans hd
  have h := Nat.dvd_sub hG₁ hG₂
  rw [show 5*(v+2)-(5*v-2) = 12 by omega] at h
  exact Nat.eq_one_of_dvd_coprimes hClean hGd h

theorem same_left_row_lag {W v v' d u u' r s s' : ℕ}
    (hv : 0<v) (hvv : v≤v') (hd : 0<d) (hr : 0<r)
    (hFive : d.Coprime 5) (hC : d.Coprime r) (hW : W.Coprime (d*r))
    (hClass : W∣v'-v) (hU : 5*v-2=d*u) (hU' : 5*v'-2=d*u')
    (hS : v+2=r*s) (hS' : v'+2=r*s') :
    ∃ h : ℕ, v'=v+(W*d*r)*h ∧ u'=u+(5*W*r)*h ∧ s'=s+(W*d)*h := by
  have hv' : 0<v' := hv.trans_le hvv
  have hd₅ : d ∣ 5*(v'-v) := by
    rw [show 5*(v'-v)=(5*v'-2)-(5*v-2) by omega,hU',hU,← Nat.mul_sub_left_distrib]
    exact dvd_mul_right d _
  have hd' := hFive.dvd_of_dvd_mul_left hd₅
  have hr' : r∣v'-v := by
    rw [show v'-v=(v'+2)-(v+2) by omega,hS',hS,← Nat.mul_sub_left_distrib]
    exact dvd_mul_right r _
  have hm := hW.mul_dvd_of_dvd_of_dvd hClass (hC.mul_dvd_of_dvd_of_dvd hd' hr')
  obtain ⟨h,hh⟩ := hm
  have hDiff : v'=v+(W*d*r)*h := by rw [mul_assoc W d r]; omega
  refine ⟨h,hDiff,Nat.eq_of_mul_eq_mul_left hd ?_,Nat.eq_of_mul_eq_mul_left hr ?_⟩
  · calc
      d*u'=5*v'-2 := hU'.symm
      _ = (5*v-2)+5*((W*d*r)*h) := by rw [hDiff]; omega
      _ = d*(u+(5*W*r)*h) := by rw [hU]; ring
  · calc
      r*s'=v'+2 := hS'.symm
      _ = (v+2)+(W*d*r)*h := by rw [hDiff]; ring
      _ = r*(s+(W*d)*h) := by rw [hS]; ring

#print axioms fourfold_signed_incidence
#print axioms p10_of_fourfold
#print axioms four_subsets_give_incidence
#print axioms left_stock_of_signed
#print axioms left_affine_labels_coprime
#print axioms same_left_row_lag

end Chen39FiveDilatedFourDivisors
