import Chen39FivePrimeCoverFinite
import Chen39LocalResidueHits

set_option autoImplicit false

namespace Chen39FivePrimeCover
open Finset

open ChenSquareSample Chen39NextPositive ChenFixedRightEndpoint

/-- Genuine original-window hits in every covered class, with one endpoint for all scales. -/
theorem five_prime_classes :
    ∃ θ C : ℝ,0<θ ∧ 0<C ∧ ∃ X₀ : ℕ,∀ d n : ℕ,0<d → n%6=4 →
      (d.primeFactors.filter fun p => 5≤p).card≤5 →
      ∃ q∈endpoints, IsChen q ∧ IsChen (q+6) ∧ ∀ X≥X₀,
        (d:ℝ)≤(X:ℝ)^θ →
        C*(X:ℝ)/((d:ℝ)*scaleLog X^2) ≤ ((fixedRightHits X d (n%d) q).card:ℝ) :=
  Chen39LocalResidueHits.target_rows_of_cover endpoints 8087 5
    (fun _ => endpoints_bound) (fun _ _ => choose_target_residue)

#print axioms choose_avoiding_primes
#print axioms choose_target_residue
#print axioms five_prime_classes
#print axioms Chen39LocalResidueHits.genuine_covered_rows_all

end Chen39FivePrimeCover
