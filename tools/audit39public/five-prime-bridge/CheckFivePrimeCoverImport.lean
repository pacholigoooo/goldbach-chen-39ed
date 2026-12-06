import Chen39FivePrimeCoverFinite

set_option autoImplicit false

open Chen39FivePrimeCover

example :
    ∃ q ≤ 8087, 5 ≤ q ∧ RightEndpoint q ∧ q % 6 = 5 ∧
      ∀ ell ∈ ({5, 7, 11, 13, 19} : Finset ℕ), Avoids 347896 ell q :=
  choose_avoiding_primes_bounded 347896 {5, 7, 11, 13, 19} (by decide) (by decide)

#print axioms endpoints_verified
#print axioms endpoints_card
#print axioms choose_avoiding_primes_bounded
#print axioms choose_target_residue
