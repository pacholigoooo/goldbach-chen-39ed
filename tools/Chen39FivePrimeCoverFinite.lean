import Chen39FivePrimeCoverLight
import Chen39FivePrimeCoverWheel

set_option autoImplicit false

namespace Chen39FivePrimeCover

open Finset

private theorem checked : NumericalCertificate :=
  ⟨medium_prime_mem, outside_heavy_certificate, row_cert⟩

/-- One of the same 99 genuine right endpoints survives all five prime constraints. -/
theorem choose_avoiding_primes (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell∈L,ell.Prime ∧ 5≤ell) (hCard : L.card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ ∀ ell∈L,Avoids n ell q :=
  choose_avoiding_primes_of checked n L hPrimes hCard

/-- Bounded formulation of the simultaneous avoidance theorem. -/
theorem choose_avoiding_primes_bounded (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell∈L,ell.Prime ∧ 5≤ell) (hCard : L.card≤5) :
    ∃ q≤8087, 5≤q ∧ RightEndpoint q ∧ q%6=5 ∧ ∀ ell∈L,Avoids n ell q := by
  obtain ⟨q,hq,hRight,hSix,hAvoid⟩ := choose_avoiding_primes n L hPrimes hCard
  exact ⟨q,endpoints_bound hq,(endpoints_verified hq).1,hRight,hSix,hAvoid⟩

theorem choose_large_target_coprime {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hBig : 8087≤n) (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ q≤n ∧ ((n-q)*(n-q+2)).Coprime d :=
  choose_large_target_coprime_of checked hd hn hBig hCard

theorem choose_admissible_left {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a : ℕ, a%6=5 ∧ (a+q)%d=n%d ∧ (a*(a+2)).Coprime d :=
  choose_admissible_left_of checked hd hn hCard

theorem choose_target_residue {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a<d,(a+q)%d=n%d ∧ (a*(a+2)).Coprime d :=
  choose_target_residue_of checked hd hn hCard

#print axioms choose_avoiding_primes
#print axioms choose_avoiding_primes_bounded
#print axioms choose_target_residue

end Chen39FivePrimeCover
