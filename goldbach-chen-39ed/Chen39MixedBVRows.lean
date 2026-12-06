import Chen39MixedBV
import Chen39MarkedModuli

namespace Chen39MixedBVRows

open Finset Filter Chen39CofactorBVRows Chen39CofactorBVWeight
open scoped Classical Topology
noncomputable section

private theorem modulus_squarefree {z D W d : ℕ} (hd : d ∈ bvModuli z D W) : Squarefree d := by
  have hP : Squarefree (z.primesLE.prod id) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr hpq)
    · exact fun p hp => (Nat.prime_of_mem_primesLE hp).squarefree
  exact hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)

private theorem modulus_divisor_count {d : ℕ} (hd : Squarefree d) : d.divisors.card = 2^d.primeFactors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  calc
    _ = ∏ _p ∈ d.primeFactors, (2 : ℕ) := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hd (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := prod_const _

/-- The labels may vary with the target and need not give distinct physical moduli. -/
theorem marked_rows {ι : Type*} {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2) (k c s A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      let G := bvModuli z ⌊(X:ℝ)^θ⌋₊ W
      ∀ (I : Finset ι) (d : ι → ℕ) (label : ι → Fin k → ℕ), Set.InjOn label (I : Set ι) →
      (∀ i ∈ I, d i ∈ G) → (∀ i ∈ I, ∀ j, label i j ∣ d i) →
      ∀ weight err : ι → ℝ,
      (∀ i ∈ I, |weight i| ≤ (c:ℝ)^(d i).primeFactors.card) →
      (∀ i ∈ I, |err i| ≤ (s:ℝ)^(d i).primeFactors.card * classError (X/6) (7*X/40) (W*d i)) →
      |∑ i ∈ I, weight i * err i| ≤ K*(X:ℝ)/Real.log X ^ A := by
  obtain ⟨K,hK,hBV⟩ := Chen39MixedBV.weighted_class_error hθ hhalf (2^k*c*s) A
  refine ⟨K,hK,?_⟩
  filter_upwards [hBV] with X hx z hz W hW G I d label hi hMap hD w err hw he
  let E := fun m => (s:ℝ)^m.primeFactors.card * classError (X/6) (7*X/40) (W*m)
  have hE (m : ℕ) : 0 ≤ E m := mul_nonneg (by positivity) (classError_nonneg ..)
  have h := Chen39MarkedModuli.abs_sum_marked_errors_le I G d label hi hMap
    (fun m hm => Nat.pos_of_mem_divisors (mem_filter.mp hm).1) hD w err
    (fun m => (c:ℝ)^m.primeFactors.card) E (fun _ _ => by positivity) (fun m _ => hE m) hw he
  apply h.trans
  apply le_trans _ (hx z hz W hW)
  apply sum_le_sum
  intro m hm
  have hd := modulus_divisor_count (modulus_squarefree hm)
  have hp : (m.divisors.card:ℝ)^k = ((2:ℝ)^k)^m.primeFactors.card := by
    rw [hd,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_mul,Nat.mul_comm]
  simp only [E,hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  exact le_of_eq (by ring)

#print axioms marked_rows

end
end Chen39MixedBVRows
