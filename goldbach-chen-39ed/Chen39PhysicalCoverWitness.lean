import Chen39TwoFiniteTargets
import Mathlib.Tactic.Primality

namespace Chen39PhysicalCoverWitness

open Sol39Chen

/- Lucas witnesses for the primes above 1023 used in the three concrete
representations. The primality tactic checks each factorization of p−1
and each modular power in Lean. -/
local macro "cover_prime" : tactic => `(tactic| primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 797, 6535091] },
    .lucas { root := 2, primeFactors := [2, 11, 281, 13480343] },
    .lucas { root := 2, primeFactors := [2, 29, 718403177] },
    .lucas { root := 5, primeFactors := [2, 41667384263] },
    .lucas { root := 2, primeFactors := [2, 14717, 1132811] },
    .lucas { root := 2, primeFactors := [2, 15198240487] },
    .lucas { root := 5, primeFactors := [2, 7, 2976241733] },
    .lucas { root := 5, primeFactors := [2, 59, 1667, 84731] },
    .lucas { root := 2, primeFactors := [2, 13, 41, 167, 251, 373] },
    .lucas { root := 12, primeFactors := [2, 3, 11, 13, 19, 149, 6257] },
    .lucas { root := 2, primeFactors := [2, 23, 3823, 47389] },
    .lucas { root := 2, primeFactors := [2, 29, 2477329] },
    .lucas { root := 2, primeFactors := [2, 17, 349, 305639] },
    .lucas { root := 2, primeFactors := [2, 5, 103, 2942909] },
    .lucas { root := 2, primeFactors := [2, 43, 17303731] },
    .lucas { root := 5, primeFactors := [2, 13, 1232801] },
    .lucas { root := 5, primeFactors := [2, 3, 701, 5897] },
    .lucas { root := 3, primeFactors := [2, 31, 2896787] },
    .lucas { root := 3, primeFactors := [2, 3, 337, 7727] },
    .lucas { root := 2, primeFactors := [2, 151, 52903] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 576791] },
    .lucas { root := 5, primeFactors := [2, 6740171] },
    .lucas { root := 2, primeFactors := [2, 5, 674017] },
    .lucas { root := 2, primeFactors := [2, 5, 599, 1091] },
    .lucas { root := 2, primeFactors := [2, 67, 79, 139] },
    .lucas { root := 2, primeFactors := [2, 73, 19841] },
    .lucas { root := 11, primeFactors := [2, 3, 7, 73, 101] },
    .lucas { root := 5, primeFactors := [2, 43, 419] },
    .lucas { root := 3, primeFactors := [2, 5, 23, 67] },
    .lucas { root := 2, primeFactors := [2, 5, 7, 16183] },
    .lucas { root := 5, primeFactors := [2, 3, 113657] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 17, 59] },
    .lucas { root := 13, primeFactors := [2, 5, 57679] },
    .lucas { root := 11, primeFactors := [2, 152819] },
    .lucas { root := 2, primeFactors := [2, 109, 701] },
    .lucas { root := 2, primeFactors := [2, 3, 31, 73] },
    .lucas { root := 3, primeFactors := [2, 14207] },
    .lucas { root := 2, primeFactors := [2, 5, 37, 229] },
    .lucas { root := 3, primeFactors := [2, 3, 9613] },
    .lucas { root := 5, primeFactors := [2, 26891] },
    .lucas { root := 3, primeFactors := [2, 3, 2939] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 359] },
    .lucas { root := 6, primeFactors := [2, 5, 2689] },
    .lucas { root := 3, primeFactors := [2, 5, 31] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 31] },
    .lucas { root := 2, primeFactors := [2, 13, 283] },
    .lucas { root := 5, primeFactors := [2, 7103] },
    .lucas { root := 2, primeFactors := [2, 3, 89] },
    .lucas { root := 5, primeFactors := [2, 3863] },
    .lucas { root := 5, primeFactors := [2, 53, 67] },
    .lucas { root := 3, primeFactors := [2, 17, 23] },
    .lucas { root := 3, primeFactors := [2, 11, 67] },
    .lucas { root := 5, primeFactors := [2, 1931] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 13] },
    .lucas { root := 2, primeFactors := [2, 13, 113] },
    .lucas { root := 19, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 5, 193] },
    .lucas { root := 2, primeFactors := [2, 7, 17] },
    .lucas { root := 10, primeFactors := [2, 3] },
    .lucas { root := 2, primeFactors := [2, 5, 109] }
  ]))

private theorem from_factors {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (he : p+2=a*b) : ChenPrime p := by
  refine ⟨hp,?_⟩
  rw [he]
  exact (ha.mul_isAlmostPrime_two hb).2.le

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem ten_billion_witness :
    let p : ℕ := 7253424749
    let q : ℕ := 8333734757
    p+q=15587159506 ∧ 5*(10^10)/6 < q ∧ q ≤ 7*(10^10)/8 ∧
    ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧
    p+2=227*31953413 ∧ q+2=7*1190533537 ∧ q+8=5*1666746953 := by
  intro p q
  have hp : (7253424749:ℕ).Prime := by cover_prime
  have hq : (8333734757:ℕ).Prime := by cover_prime
  have ht : (8333734763:ℕ).Prime := by cover_prime
  refine ⟨by decide,by decide,by decide,from_factors hp (a:=227) (b:=31953413)
    (by cover_prime) (by cover_prime) (by decide),from_factors hq (a:=7) (b:=1190533537)
    (by cover_prime) (by cover_prime) (by decide),from_factors ht (a:=5) (b:=1666746953)
    (by cover_prime) (by cover_prime) (by decide),by decide,by decide,by decide⟩

#print axioms ten_billion_witness

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem ninety_six_billion_witness :
    let X : ℕ := 96000000000
    let n : ℕ := 144127730476
    let p : ℕ := 60792961949
    let q : ℕ := 83334768527
    X+X/2<n ∧ n≤2*X ∧ n%6=4 ∧ p+q=n ∧ 5*X/6<q ∧ q≤7*X/8 ∧
    ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧
    p+2=1297*46871983 ∧ q+2=53783*1549463 ∧ q+8=5*16666953707 := by
  intro X n p q
  have hp : (60792961949:ℕ).Prime := by cover_prime
  have hq : (83334768527:ℕ).Prime := by cover_prime
  have ht : (83334768533:ℕ).Prime := by cover_prime
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    from_factors hp (a:=1297) (b:=46871983) (by cover_prime) (by cover_prime) (by decide),
    from_factors hq (a:=53783) (b:=1549463) (by cover_prime) (by cover_prime) (by decide),
    from_factors ht (a:=5) (b:=16666953707) (by cover_prime) (by cover_prime) (by decide),
    by decide,by decide,by decide⟩

#print axioms ninety_six_billion_witness

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem hundred_billion_witness :
    let X : ℕ := 100000000000
    let n : ℕ := 150021798376
    let p : ℕ := 66686317949
    let q : ℕ := 83335480427
    X+X/2<n ∧ n≤2*X ∧ n%6=4 ∧ p+q=n ∧ 5*X/6<q ∧ q≤7*X/8 ∧
    ChenPrime p ∧ ChenPrime q ∧ ChenPrime (q+6) ∧
    p+2=11*6062392541 ∧ q+2=122203*681943 ∧ q+8=5*16667096087 := by
  intro X n p q
  have hp : (66686317949:ℕ).Prime := by cover_prime
  have hq : (83335480427:ℕ).Prime := by cover_prime
  have ht : (83335480433:ℕ).Prime := by cover_prime
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    from_factors hp (a:=11) (b:=6062392541) (by cover_prime) (by cover_prime) (by decide),
    from_factors hq (a:=122203) (b:=681943) (by cover_prime) (by cover_prime) (by decide),
    from_factors ht (a:=5) (b:=16667096087) (by cover_prime) (by cover_prime) (by decide),
    by decide,by decide,by decide⟩

#print axioms hundred_billion_witness

end Chen39PhysicalCoverWitness
