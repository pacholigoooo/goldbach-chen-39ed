import Chen39PrimeQReverseActual
import Chen39PrimeQReverseSelberg

/-! The optimal Selberg polynomial and principal term on the literal reverse stock. -/

namespace Chen39PrimeQReverseSelbergApplication

open Finset Filter
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleBVCompression Chen39TripleBVAssembly Chen39TripleBVStockChange
open Chen39ReverseBlockWeights Chen39PrimeQReverseRows Chen39PrimeQReverseActual
open Chen39PrimeQSelbergFinite
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal
open scoped Topology Classical
noncomputable section

open private Chen39PrimeQReverseActual.rows_eval from Chen39PrimeQReverseActual
open private Chen39TripleBVUpper.sum_upper_of_signed_remainder from Chen39TripleBVUpper
open private Chen39ReverseBlockWeights.block_divides
  Chen39ReverseBlockWeights.block_modulus_one_iff
  Chen39ReverseBlockWeights.interval_support_filter
  Chen39ReverseBlockWeights.interval_sum_eq_divisors from Chen39ReverseBlockWeights
open private Chen39TripleBVSecondMoment.block_totient_product from Chen39TripleBVSecondMoment

private theorem model_coprime_product (s : BoundingSieve) {P Q : Finset ℕ}
    (hS : s.prodPrimes = blockModulus P) (hQ : Q ⊆ P)
    (hP : ∀ p ∈ P, p.Prime)
    (hDensity : ∀ p ∈ P, s.nu p = 1/((p:ℝ)-1)) :
    s.nu (blockModulus Q) = 1/((blockModulus Q).totient:ℝ) := by
  have hdiv : blockModulus Q ∣ s.prodPrimes :=
    hS ▸ Chen39ReverseBlockWeights.block_divides hQ
  have hPrime : ∀ p ∈ Q, p.Prime := fun p hp => hP p (hQ hp)
  calc
    _ = ∏ p ∈ Q, s.nu p := by
      rw [← s.prod_primeFactors_nu hdiv,show (blockModulus Q).primeFactors = Q from
        Nat.primeFactors_prod hPrime]
    _ = ∏ p ∈ Q, 1/((p:ℝ)-1) :=
      prod_congr rfl (fun p hp => hDensity p (hQ hp))
    _ = _ := by
      rw [prod_div_distrib,prod_const_one,Chen39TripleBVSecondMoment.block_totient_product hPrime,
        Nat.cast_prod]
      congr 1
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (hPrime p hp).one_lt.le,Nat.cast_one]

/-- A full actual reverse upper sieve with the optimal Selberg polynomial.
The local density is for the high root (t=6), and the removed low gates are
the original shared Farey block. The host sieve supplies coefficients, so
the counting error is taken on the switched stock itself. -/
theorem actual_selberg_stock_upper {a κ ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let w := ⌊(X:ℝ)^κ⌋₊;
      let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
      ∀ Z n b S D : ℕ, (X:ℝ)^a ≤ Z → b<1050 → b.Coprime 1050 →
        w<S → S≤Y → (D:ℝ)≤(X:ℝ)^(1/1000:ℝ) →
      ∀ (A : BlockWeight (smallPrimes w) D), UpperBlock A →
      ∀ (s : BoundingSieve) (radius : ℕ), 1≤radius →
        ((radius^2:ℕ):ℝ)≤(X:ℝ)^(249/500:ℝ) →
        s.prodPrimes = blockModulus (largePrimes w S) →
        (∀ p ∈ largePrimes w S, s.nu p = 1/((p:ℝ)-1)) →
        (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n b w S t,
          switchStockWeight X Z Y t) ≤
          fullStock X Z Y / (1050:ℕ).totient * smallModel n A / normalizer s radius +
            ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  filter_upwards [Chen39PrimeQReverseSelberg.actual_selberg_remainder_small a κ ε ha hκ hε,
    eventually_ge_atTop (2:ℕ)] with X hX hX₂
  dsimp only
  intro Z n b S D hZ hb hbU hw hS hD A hA s radius hr hRadius hSieve hDensity
  let w := ⌊(X:ℝ)^κ⌋₊
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  let P := largePrimes w S
  let E := radius^2
  let C : ℝ := (3:ℝ)^⌈1/κ⌉₊
  let f := BoundingSieve.lambdaSquared (optimalWeight s radius)
  have hC : 0<C := by dsimp [C]; positivity
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_largePrimes.mp hp).1
  have hWeight (Q : Finset ℕ) (hQ : Q⊆P) (hE : blockModulus Q≤E) : |f (blockModulus Q)|≤C :=
    Chen39PrimeQReverseSelberg.lambdaSquared_high_block_le s hκ (by omega) hr Q
      (fun p hp => hP p (hQ hp)) (fun p hp => (mem_largePrimes.mp (hQ hp)).2.2.1)
      ((Nat.cast_le.mpr hE).trans hRadius)
      (hSieve ▸ Chen39ReverseBlockWeights.block_divides hQ)
  let T : BlockWeight P E :=
    { terms := P.powerset.filter (fun Q => blockModulus Q < E+1)
      coeff := fun Q => f (blockModulus Q)/C
      subsets := fun _ hQ => mem_powerset.mp (mem_filter.mp hQ).1
      level_bound := fun _ hQ => Nat.lt_succ_iff.mp (mem_filter.mp hQ).2
      abs_le_one := fun Q hQ => by
        rw [abs_div,abs_of_pos hC]
        exact (div_le_one hC).2 (hWeight Q (mem_powerset.mp (mem_filter.mp hQ).1)
          (Nat.lt_succ_iff.mp (mem_filter.mp hQ).2)) }
  let Rows := blockRows A T
  let Rcoef (R : SieveRow) := A.coeff R.1 * f (blockModulus R.2)
  have hScale (R : SieveRow) : C*blockCoeff A T R = Rcoef R := by
    dsimp only [blockCoeff,T,Rcoef]
    field_simp [hC.ne']
  have hRow := blockRows_supported A T
  have hRoots (R : SieveRow) (hR : R ∈ Rows) (p : ℕ) (hp : p∈R.2) :
      p<Y ∧ 6<p ∧ (6:ℕ)≠0 :=
    ⟨(blockRows_big_cut A T R hR p hp).trans_le hS,
      (by decide : 6<7).trans ((hRow R hR).2 p hp).2.1,by decide⟩
  have hErr := hX Z n b D E hZ hb hbU (hw.trans_le hS) hD hRadius
    (fun _ => 6) Rows hRow (blockRows_levels A T) hRoots s radius hr
    (fun R hR => hSieve ▸ Chen39ReverseBlockWeights.block_divides
      (T.subsets _ (mem_product.mp hR).2))
    A.coeff (fun R hR => A.abs_le_one _ (mem_product.mp hR).1)
  have hZero (d : ℕ) (_ : d∣blockModulus P) (hd : ¬d<E+1) : f d=0 :=
    lambdaSquared_eq_zero_of_level_lt s (by dsimp [E] at hd; omega)
  have hUpper (B : Finset ℕ) (hB : B⊆P) :
      (if B=∅ then (1:ℝ) else 0) ≤ C*blockEval T B := by
    have hU := BoundingSieve.upperMoebius_lambdaSquared (optimalWeight s radius)
      (optimalWeight_one s hr) (blockModulus B)
    have hEq : C*blockEval T B = ∑ Q ∈ B.powerset.filter (fun Q => blockModulus Q<E+1),
        f (blockModulus Q) := by
      unfold blockEval
      dsimp only [T]
      rw [Chen39ReverseBlockWeights.interval_support_filter hB,mul_sum]
      apply sum_congr rfl
      intro Q _
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hC.ne']
    rw [hEq,Chen39ReverseBlockWeights.interval_sum_eq_divisors hP hB f hZero]
    simpa only [Chen39ReverseBlockWeights.block_modulus_one_iff (fun p hp => hP p (hB hp))]
      using hU
  have hMajorant (t : ℕ) : (if keep n b w S t then (1:ℝ) else 0) ≤
      ∑ R ∈ Rows, if condition n b (fun _ => 6) R t then Rcoef R else 0 := by
    have hEq : (∑ R ∈ Rows, if condition n b (fun _ => 6) R t then Rcoef R else 0) =
        C * ∑ R ∈ Rows, if condition n b (fun _ => 6) R t then blockCoeff A T R else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      split_ifs <;> simp only [hScale,mul_zero]
    rw [hEq,Chen39PrimeQReverseActual.rows_eval A T]
    change (if keep n b w S t then (1:ℝ) else 0) ≤
      C*(if t%1050=b then blockEval A (badSmall n w t)*blockEval T (badPrime w S t) else 0)
    by_cases hwheel : t%1050=b
    · rw [ite_eq_left hwheel]
      have hlo := hA (badSmall n w t) (filter_subset _ _)
      have hhi := hUpper (badPrime w S t) (filter_subset _ _)
      have hlo₀ : 0 ≤ (if badSmall n w t=∅ then (1:ℝ) else 0) := by split <;> norm_num
      have hhi₀ : 0 ≤ (if badPrime w S t=∅ then (1:ℝ) else 0) := by split <;> norm_num
      have hh := mul_le_mul hlo hhi hhi₀ (hlo₀.trans hlo)
      rw [← mul_left_comm C] at hh
      by_cases hs : badSmall n w t=∅ <;> by_cases ht : badPrime w S t=∅ <;>
        simpa [keep,hwheel,hs,ht] using hh
    · simp [keep,hwheel]
  have hUpperStock := Chen39TripleBVUpper.sum_upper_of_signed_remainder
    (Ioc (lowerShift X) (upperShift X)) Rows (switchStockWeight X Z Y)
    (fun t _ => stock_nonneg X Z Y t) (condition n b (fun _ => 6)) Rcoef
    (fun R => (classes n b (fun _ => 6) R).card * (fullStock X Z Y/(rowModulus R).totient))
    (keep n b w S) (fun t _ => hMajorant t) hErr
  have hHighModel : C*largeModel T = 1/normalizer s radius := by
    calc
      _ = ∑ Q ∈ T.terms,f (blockModulus Q)*s.nu (blockModulus Q) := by
        unfold largeModel
        rw [mul_sum]
        apply sum_congr rfl
        intro Q hQ
        rw [model_coprime_product s hSieve (T.subsets Q hQ) hP hDensity]
        change C*(f (blockModulus Q)/C * (1/((blockModulus Q).totient:ℝ))) = _
        have hCancel : C*(f (blockModulus Q)/C)=f (blockModulus Q) := by
          rw [← mul_div_assoc,mul_div_cancel_left₀ _ hC.ne']
        rw [← mul_assoc,hCancel]
      _ = s.mainSum f := by
        unfold BoundingSieve.mainSum
        dsimp only [T]
        rw [Chen39ReverseBlockWeights.interval_sum_eq_divisors hP (Subset.rfl : P⊆P)
          (fun d => f d*s.nu d) (fun d hd hNot => by rw [hZero d hd hNot,zero_mul]), hSieve]
      _ = _ := mainSum_optimalWeight s hr
  refine hUpperStock.trans (add_le_add ?_ le_rfl)
  calc
    _ = C*∑ R ∈ Rows, blockCoeff A T R *
        ((rowResidues n R).card*(fullStock X Z Y/(rowModulus R).totient)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro R hR
      rw [classes_card (hRow R hR) hb (fun p hp => (hRoots R hR p hp).2.1),
        rowResidues_card (hRow R hR),← hScale,mul_assoc]
    _ = (fullStock X Z Y/(1050:ℕ).totient*smallModel n A) * (C*largeModel T) := by
      rw [full_main_term_eq_product A T n]
      ring
    _ = (fullStock X Z Y/(1050:ℕ).totient*smallModel n A) * (1/normalizer s radius) :=
      congrArg ((fullStock X Z Y/(1050:ℕ).totient*smallModel n A) * ·) hHighModel
    _ ≤ _ := le_of_eq (mul_one_div _ _)

open private Chen39ReverseBlockWeights.host_primes_eq from Chen39ReverseBlockWeights

def canonicalHost (w S : ℕ) : BoundingSieve :=
  Chen39LinearSieveAudit.bandSieve (max 7 w) S ∅ (fun _ => 0) 0 (by simp)

/-- The concrete one-root density is built in, leaving the level
restrictions and the small-prime upper certificate. -/
theorem actual_canonical_selberg_stock_upper {a κ ε : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let w := ⌊(X:ℝ)^κ⌋₊;
      let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
      ∀ Z n b S D : ℕ, (X:ℝ)^a ≤ Z → b<1050 → b.Coprime 1050 →
        w<S → S≤Y → (D:ℝ)≤(X:ℝ)^(1/1000:ℝ) →
      ∀ (A : BlockWeight (smallPrimes w) D), UpperBlock A →
      ∀ (radius : ℕ), 1≤radius → ((radius^2:ℕ):ℝ)≤(X:ℝ)^(249/500:ℝ) →
        (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n b w S t,
          switchStockWeight X Z Y t) ≤
          fullStock X Z Y / (1050:ℕ).totient * smallModel n A /
            normalizer (canonicalHost w S) radius + ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  filter_upwards [actual_selberg_stock_upper ha hκ hε] with X hX
  dsimp only
  intro Z n b S D hZ hb hbU hWS hSY hD A hA radius hr hR
  refine hX Z n b S D hZ hb hbU hWS hSY hD A hA _ radius hr hR
    (Chen39ReverseBlockWeights.host_primes_eq _ _) ?_
  intro p hp
  exact GoldbachRoughFifth.progressionDensity_prime (mem_largePrimes.mp hp).1

#print axioms actual_selberg_stock_upper
#print axioms actual_canonical_selberg_stock_upper

end
end Chen39PrimeQReverseSelbergApplication
