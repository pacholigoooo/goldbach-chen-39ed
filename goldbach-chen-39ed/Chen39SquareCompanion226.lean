import GapSixNecessary

namespace Chen39SquareCompanion226

open Finset Sol39Chen ArithmeticFunction

def rights : Finset ℕ := (range 227).filter (fun q =>
  ChenPrime (226-q) ∧ ChenPrime q ∧ ChenPrime (q+6))

private theorem bad175 : (175:ℕ).primeFactorsList.length=3 := by
  change cardFactors 175=3
  rw [show (175:ℕ)=5*(5*7) by decide,cardFactors_mul (by decide) (by decide),
    cardFactors_mul (by decide) (by decide),cardFactors_apply_prime (by decide : Nat.Prime 5),
    cardFactors_apply_prime (by decide : Nat.Prime 7)]

private theorem bad231 : (231:ℕ).primeFactorsList.length=3 := by
  change cardFactors 231=3
  rw [show (231:ℕ)=3*(7*11) by decide,cardFactors_mul (by decide) (by decide),
    cardFactors_mul (by decide) (by decide),cardFactors_apply_prime (by decide : Nat.Prime 3),
    cardFactors_apply_prime (by decide : Nat.Prime 7),cardFactors_apply_prime (by decide : Nat.Prime 11)]

set_option maxRecDepth 8192 in
private theorem at47 : ChenPrime 179 ∧ ChenPrime 47 ∧ ChenPrime 53 := by
  refine ⟨⟨by decide,?_⟩,⟨by decide,?_⟩,⟨by decide,?_⟩⟩
  · change (181:ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 181)]
    decide
  · exact ((by decide : Nat.Prime 7).mul_isAlmostPrime_two (by decide : Nat.Prime 7)).2.le
  · exact ((by decide : Nat.Prime 5).mul_isAlmostPrime_two (by decide : Nat.Prime 11)).2.le

set_option maxRecDepth 8192 in
theorem unique_right : rights={47} := by
  let P := (range 227).filter (fun q : ℕ => (226-q).Prime ∧ q.Prime ∧ (q+6).Prime)
  have hc : P={47,53,167,173,223} := by decide +kernel
  ext q
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨hR,hp,hQ,hT⟩ := mem_filter.mp h
    have hP : q∈P := mem_filter.mpr ⟨hR,hp.1,hQ.1,hT.1⟩
    rw [hc] at hP
    simp only [mem_insert,mem_singleton] at hP
    have h175 := bad175
    have h231 := bad231
    rcases hP with rfl|rfl|rfl|rfl|rfl
    · rfl
    · have b : (175:ℕ).primeFactorsList.length≤2 := hp.2
      omega
    · have b : (175:ℕ).primeFactorsList.length≤2 := hT.2
      omega
    · have b : (175:ℕ).primeFactorsList.length≤2 := hQ.2
      omega
    · have b : (231:ℕ).primeFactorsList.length≤2 := hT.2
      omega
  · rintro rfl
    exact mem_filter.mpr ⟨mem_range.mpr (by decide),at47⟩

theorem square_unavoidable :
    120+120/2 < (226:ℕ) ∧ 226≤2*120 ∧ 226%6=4 ∧
    HasRepresentation 226 ∧ ∀ q∈rights, 7^2∣q+2 := by
  refine ⟨by decide,by decide,by decide,⟨179,mem_range.mpr (by decide),at47⟩,?_⟩
  intro q hq
  rw [unique_right,mem_singleton] at hq
  subst q
  decide

#print axioms unique_right
#print axioms square_unavoidable

end Chen39SquareCompanion226
