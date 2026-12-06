import Chen39LocalResidueHits
import Chen39HigherPrimeCover

namespace Chen39FourPrimeTargetRows

open Finset ChenSquareSample Chen39NextPositive ChenFixedRightEndpoint
open scoped Classical

/-- Real representations in every compatible residue class of every
power-size modulus with at most four prime divisors above three. -/
theorem four_prime_classes :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5≤p)).card ≤ 4 →
      ∃ q ∈ Chen39HigherPrimeCover.endpoints, IsChen q ∧ IsChen (q+6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ)^θ →
        C*(X:ℝ)/((d:ℝ)*scaleLog X^2) ≤ ((fixedRightHits X d (n%d) q).card:ℝ) :=
  Chen39LocalResidueHits.target_rows_of_cover Chen39HigherPrimeCover.endpoints 1187 4
    (fun _ => Chen39HigherPrimeCover.endpoints_bound) (fun _ _ => Chen39HigherPrimeCover.choose_target_residue)

#print axioms four_prime_classes
end Chen39FourPrimeTargetRows
